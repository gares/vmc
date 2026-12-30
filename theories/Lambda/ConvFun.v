(** * L1: an executable conversion test, sound w.r.t. [Conv.conv_val]

    [Conv.v] ports [vconv.ml] as inductive derivations ([conv_val] and the
    mutual relations), with [eval]/[apply] premises for the re-entries into
    the machine. This file makes the port executable, for the differential
    test against Rocq's [Vconv] (tools/difftest/, [scripts/convdiff.sh]):

    - [eval_fun], [eval_args_fun], [apply_fun]: the big-step evaluation of
      Eval.v ([eval], [eval_args], [apply]) as a function with fuel, in a
      table [G] of compiled bodies of constants (a parameter: the caller
      may compute [Ctable.ccode Σ] once);
    - [run_switch_fun]: [Conv.run_switch] ([Vm.apply_switch]);
    - [conv_val_fun], [conv_whd_fun], [conv_fun_fun], [conv_fix_fun],
      [conv_atom_fun], [conv_stack_fun], [conv_branches_fun],
      [conv_args_fun]: the decision procedure of [Vconv.conv_val],
      [conv_whd], [conv_fun], [conv_fix], [conv_atom],
      [conv_stack], the loop over [branch_of_switch] in [conv_stack], and
      [conv_arguments], case by case and in the order of [vconv.ml] (the
      first failing comparison decides, as [raise NotConvertible] does).

    The results are [Some true] (convertible), [Some false] (the VM raises
    [NotConvertible]) and [None]: out of fuel, or a case where the VM fails
    (an [assert false], e.g. [apply_whd] on a constructor or a product in
    the eta case, a closure of arity 0 in [decompose_vfun2], e.g. the body
    of a fixpoint without a leading lambda in [conv_fix]), or where the
    evaluation of the model is stuck (a match on a closure or a product, a
    fixpoint unfolding on a closure or a product).
    Fixpoints are evaluated as by [apply] ([GRABREC]); two fixpoints are
    compared by [conv_fix_fun] ([Vconv.conv_fix]: [check_fix_fun], the
    types, the bodies over fresh variables, then the arguments), also in a
    stack ([Zfix]); a fixpoint against a closure is compared by eta, as in
    [vconv.ml]; a fixpoint against a constructor, a product or an
    accumulator gives [Some false], as the VM's [NotConvertible].
    The fuel bounds the depth of the recursion (every call decrements it).

    The test takes the conversion problem [pb] of [vconv.ml] ([Conv] or
    [Cumul]), at the same places as [Conv.conv_val]. Sorts are compared
    by a boolean parameter [sort_cmpb pb] standing for
    [compare_sort Σ pb] (checked against the universe constraints: Rocq's
    own [Conversion.sort_cmp_universes pb], the kernel's universe check
    that [Vconv] calls, trusted separately); the instances of two
    polymorphic constants are compared level by level through it
    ([inst_cmpb]). The deviations of [Conv.v] from [vconv.ml] (no physical
    equality shortcut, order of the fresh variables of [decompose_vfun2],
    fragment) are inherited.

    Main results:
    - [eval_fun_sound]: [eval_fun G n ρ l = Some v -> eval G ρ l v] (and the
      same for [eval_args_fun], [apply_fun]);
    - [conv_val_fun_sound]: if [sort_cmpb pb] implies [compare_sort Σ pb]
      and [G] is [ccode Σ], then
      [conv_val_fun n pb k v1 v2 = Some true -> conv_val Σ pb k v1 v2]: the
      function tested against [Vconv] is a (sound, fuel-bounded) decision
      procedure for the relation of the soundness theorem
      [Conv.conv_val_sound];
    - [conv_closed_fun_sound], [conv_term_fun_sound]: the same for the test
      the differential test runs ([conv_closed_fun]: two closed codes
      evaluated and compared at depth 0), and with [Conv.conv_term_sound],
      its [Some true] on [vm_lambda_of_term] of two closed terms that the
      VM may compare ([vm_inv]) implies [pbη pb] ([=η] or [≤η]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality.
From Stdlib Require Uint63Axioms.
From VMC.Spec Require Import ConvEta CumulEta PrimOps ArrOps PrimRed RewRules RewPrim RewMeta RewMetaProved.
From VMC.Lambda  Require Import Syntax Eval Optimize Ctable Denote OtrInst OptimizeCorrect Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Evaluation with fuel *)

Section EvalFun.
Context (G : ctable).
Local Abbreviation eval := (eval G).
Local Abbreviation eval_args := (eval_args G).
Local Abbreviation apply := (apply G).

Fixpoint eval_fun (n : nat) (ρ : env) (l : lambda) {struct n} : option value :=
  match n with
  | 0 => None
  | S n =>
    match l with
    | Lrel i => nth_error ρ i
    | Llam ids b => Some (Vclos ρ #|ids| b)
    | Lapp f args =>
      match eval_args_fun n ρ args, eval_fun n ρ f with
      | Some vs, Some vf => apply_fun n vf vs
      | _, _ => None
      end
    | Lint tag => Some (Vint (tag_int tag))
    | Lmakeblock tag args =>
      match eval_args_fun n ρ args with
      | Some vs => Some (Vblock tag vs)
      | None => None
      end
    | Lcase ci pt sc brs =>
      match eval_fun n ρ sc with
      | Some (Vint i) =>
        match nth_error (constant_branches brs) (int_tag i) with
        | Some b => eval_fun n ρ b
        | None => None
        end
      | Some (Vblock tag vs) =>
        if 0 <? tag then
          match nth_error (nonconstant_branches brs) (tag - 1) with
          | Some (_, b) => eval_fun n (List.rev vs ++ ρ) b
          | None => None
          end
        else None
      | Some (Vaccu a args) => Some (Vaccu (Aswitch (Vaccu a args) ci ρ pt brs) [])
      | Some (Vcofix ρc defs i args) =>
        (* the cofixpoint is forced, then the match goes on *)
        match force_fun n (Vcofix ρc defs i args) with
        | Some (Vint i) =>
          match nth_error (constant_branches brs) (int_tag i) with
          | Some b => eval_fun n ρ b
          | None => None
          end
        | Some (Vblock tag vs) =>
          if 0 <? tag then
            match nth_error (nonconstant_branches brs) (tag - 1) with
            | Some (_, b) => eval_fun n (List.rev vs ++ ρ) b
            | None => None
            end
          else None
        | Some (Vaccu a args) => Some (Vaccu (Aswitch (Vaccu a args) ci ρ pt brs) [])
        | _ => None
        end
      | _ => None
      end
    | Lsort s =>
      match cur_inst ρ with
      | Some ι => Some (Vaccu (Asort s) (if closedu_sort 0 s then [] else [Vuinst ι]))
      | None => Some (Vaccu (Asort s) [])
      end
    | Lind ind [] => Some (Vaccu (Aind ind) [])
    | Lind ind ((_ :: _) as u) =>
      match inst_eval (cur_inst ρ) u with
      | Some u' => Some (Vaccu (Aind ind) [Vuinst u'])
      | None => None
      end
    | Lprod dom codom =>
      match eval_fun n ρ dom, eval_fun n ρ codom with
      | Some vd, Some vc => Some (Vblock 0 [vd; vc])
      | _, _ => None
      end
    | Llet _ d b =>
      match eval_fun n ρ d with
      | Some vd => eval_fun n (vd :: ρ) b
      | None => None
      end
    | Lval c => Some (value_of_sconst c)
    | Lfix init defs => Some (Vfix ρ defs init [])
    | Lproj p c =>
      match eval_fun n ρ c with
      | Some (Vblock _ vs) => nth_error vs (proj_arg p)
      | Some (Vaccu a args) => Some (Vaccu (Aproj (proj_arg p) (Vaccu a args)) [])
      | Some (Vcofix ρc defs i args) =>
        match force_fun n (Vcofix ρc defs i args) with
        | Some (Vblock _ vs) => nth_error vs (proj_arg p)
        | Some (Vaccu a args) => Some (Vaccu (Aproj (proj_arg p) (Vaccu a args)) [])
        | _ => None
        end
      | _ => None
      end
    | Lcofix init defs => Some (Vcofix ρ defs init [])
    | Lconst kn [] =>
      match G kn with
      | Some (BCdefined _ b) => eval_fun n [] b
      | Some BCconstant => Some (Vaccu (Aconst kn) [])
      | _ => None
      end
    | Lconst kn ((_ :: _) as u) =>
      match inst_eval (cur_inst ρ) u with
      | Some u' =>
        match G kn with
        | Some (BCdefined_poly nu _ b) =>
          if nu =? #|u| then
            match eval_fun n [] (mkLlam [anonR] b) with
            | Some vf => apply_fun n vf [Vuinst u']
            | None => None
            end
          else None
        | Some BCconstant => Some (Vaccu (Aconst kn) [Vuinst u'])
        | _ => None
        end
      | None => None
      end
    | Luint i => Some (Vint i)
    | Lprim kn op args =>
      match eval_args_fun n ρ args with
      | Some vs =>
        match uints_of vs with
        | Some xs =>
          match prim_op_eval op xs with
          | Some r => Some (value_of_prim_res r)
          | None => None
          end
        | None =>
          if forallb is_imm vs then None
          else match G kn with
               | Some BCconstant => Some (Vaccu (Aconst kn) vs)
               | _ => None
               end
        end
      | None => None
      end
    | Lparray args def =>
      match eval_args_fun n ρ args, eval_fun n ρ def with
      | Some vs, Some vd => Some (Varr vs vd)
      | _, _ => None
      end
    | Lcamlprim _ _ _ [] => None
    | Lcamlprim kn u op (p :: args) =>
      match eval_args_fun n ρ args with
      | Some vs =>
        if existsb is_closure_val (firstn (arr_ntested op) vs) then
          match u, G kn, inst_eval (cur_inst ρ) u, eval_fun n ρ p with
          | _ :: _, Some BCconstant, Some u', Some vp => Some (Vaccu (Aconst kn) (Vuinst u' :: vp :: vs))
          | _, _, _, _ => None
          end
        else option_map value_of_arr_res (arr_eval val_int val_arr op vs)
      | None => None
      end
    end
  end

with eval_args_fun (n : nat) (ρ : env) (ls : list lambda) {struct n} : option (list value) :=
  match n with
  | 0 => None
  | S n =>
    match ls with
    | [] => Some []
    | l :: ls =>
      match eval_fun n ρ l, eval_args_fun n ρ ls with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
    end
  end

with apply_fun (n : nat) (f : value) (vs : list value) {struct n} : option value :=
  match n with
  | 0 => None
  | S n =>
    if #|vs| =? 0 then None
    else
      match f with
      | Vclos ρ k b =>
        if #|vs| =? k then eval_fun n (List.rev vs ++ ρ) b
        else if #|vs| <? k then Some (Vclos (List.rev vs ++ ρ) (k - #|vs|) b)
        else if k =? 0 then None
        else
          match eval_fun n (List.rev (firstn k vs) ++ ρ) b with
          | Some v1 => apply_fun n v1 (skipn k vs)
          | None => None
          end
      | Vaccu a args => Some (Vaccu a (args ++ vs))
      | Vfix ρ defs i args =>
        (* [GRABREC]: too few arguments, stuck on an accumulator, or
           unfolding on a constructor, falling through to [GRAB] on the
           body ([apply_fix_partial], [apply_fix_accu], [apply_fix_exact],
           [apply_fix_grab], [apply_fix_over]) *)
        match nth_error defs i with
        | Some d =>
          if #|args ++ vs| <=? lf_rarg d then Some (Vfix ρ defs i (args ++ vs))
          else
            match nth_error (args ++ vs) (lf_rarg d) with
            | Some (Vaccu a aargs) =>
              Some (Vaccu (Afix (Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
                      (skipn (S (lf_rarg d)) (args ++ vs)))
            | Some vr =>
              if is_ctor_value vr then
                let '(ids, b) := decompose_Llam (lf_body d) in
                let all := args ++ vs in
                if #|all| =? #|ids| then eval_fun n (List.rev all ++ fix_env ρ defs) b
                else if #|all| <? #|ids| then
                  Some (Vclos (List.rev all ++ fix_env ρ defs) (#|ids| - #|all|) b)
                else
                  match eval_fun n (List.rev (firstn #|ids| all) ++ fix_env ρ defs) b with
                  | Some v1 => apply_fun n v1 (skipn #|ids| all)
                  | None => None
                  end
              else None
            | None => None
            end
        | None => None
        end
      | Vcofix ρ defs i args =>
        match nth_error defs i with
        | Some (_, bd) =>
          if #|args ++ vs| <=? #|(decompose_Llam bd).1| then
            Some (Vcofix ρ defs i (args ++ vs))
          else None
        | None => None
        end
      | _ => None
      end
  end

(** Forcing ([force]): a cofixpoint with as many arguments as its body
    abstracts is unfolded, and the result forced again. *)
with force_fun (n : nat) (v : value) {struct n} : option value :=
  match n with
  | 0 => None
  | S n =>
    match v with
    | Vcofix ρ defs i args =>
      match nth_error defs i with
      | Some (_, bd) =>
        let '(ids, b) := decompose_Llam bd in
        if #|args| =? #|ids| then
          match eval_fun n (List.rev args ++ cofix_env ρ defs) b with
          | Some v' => force_fun n v'
          | None => None
          end
        else None
      | None => None
      end
    | _ => Some v
    end
  end.

(** [Vm.apply_switch]: the dispatch of a match on a constructor value. *)
Definition run_switch_fun (n : nat) (ρ : env) (brs : lam_branches) (v : value) : option value :=
  match v with
  | Vint i =>
    match nth_error (constant_branches brs) (int_tag i) with
    | Some b => eval_fun n ρ b
    | None => None
    end
  | Vblock tag vs =>
    if 0 <? tag then
      match nth_error (nonconstant_branches brs) (tag - 1) with
      | Some (_, b) => eval_fun n (List.rev vs ++ ρ) b
      | None => None
      end
    else None
  | _ => None
  end.

Lemma eval_fun_sound_all n :
  (forall ρ l v, eval_fun n ρ l = Some v -> eval ρ l v) /\
  (forall ρ ls vs, eval_args_fun n ρ ls = Some vs -> eval_args ρ ls vs) /\
  (forall f vs v, apply_fun n f vs = Some v -> apply f vs v) /\
  (forall v w, force_fun n v = Some w -> force G v w).
Proof.
  elim: n => [|n [IHe [IHa [IHp IHf]]]]; first by (split; [|split; [|split]]) => ? ? ? /=.
  split; [|split; [|split]].
  - move=> ρ [i|ids b|f args|tag|tag args|ci pt sc brs|s|ind uI|dom codom|na d b|c|init defs|p c|init defs|kn uC|ui|kn op args|args def|kn uC op [|p args]] v /=.
    + by move=> H; constructor.
    + by case=> <-; constructor.
    + case Ea: (eval_args_fun n ρ args) => [vs|] //.
      case Ef: (eval_fun n ρ f) => [vf|] // Hp.
      by econstructor; eauto.
    + by case=> <-; constructor.
    + case Ea: (eval_args_fun n ρ args) => [vs|] // [<-].
      by constructor; auto.
    + case Es: (eval_fun n ρ sc) => [[ρ' k b'|tag|tag vs|a args|? ? ? ?|ρc cdefs ci' cargs|?|? ?]|] //.
      * case Eb: (nth_error _ (int_tag tag)) => [b|] // Hb.
        by econstructor; eauto.
      * case: (Nat.ltb_spec 0 tag) => // Ht.
        case Eb: (nth_error _ (tag - 1)) => [[ids b]|] // Hb.
        by eapply eval_case_block; eauto.
      * by case=> <-; constructor; auto.
      * case Ef: (force_fun n _) => [[ρ' k b'|tag|tag vs|a args|? ? ? ?|? ? ? ?|?|? ?]|] //.
        -- case Eb: (nth_error _ (int_tag tag)) => [b|] // Hb.
           by eapply eval_case_cofix_int; eauto.
        -- case: (Nat.ltb_spec 0 tag) => // Ht.
           case Eb: (nth_error _ (tag - 1)) => [[ids b]|] // Hb.
           by eapply eval_case_cofix_block; eauto.
        -- by case=> <-; eapply eval_case_cofix_accu; eauto.
    + case Ei: (cur_inst ρ) => [ι|] [<-]; last by apply: eval_sort; rw Ei.
      case Es: (closedu_sort 0 s); last exact: eval_sort_inst Ei Es.
      by apply: eval_sort; rw Ei /= Es.
    + case: uI => [|l u]; first by case=> <-; constructor.
      case Eu: (inst_eval _ _) => [u'|] // [<-]; by apply: (eval_inductive_inst _ _ _ _ _ Eu).
    + case Ed: (eval_fun n ρ dom) => [vd|] //.
      case Ec: (eval_fun n ρ codom) => [vc|] // [<-].
      by constructor; auto.
    + case Ed: (eval_fun n ρ d) => [vd|] // Hb.
      by econstructor; eauto.
    + by case=> <-; constructor.
    + by case=> <-; constructor.
    + case Ec: (eval_fun n ρ c) => [[? ? ?|?|tag vs|a args|? ? ? ?|ρc cdefs ci' cargs|?|? ?]|] //.
      * by move=> H; apply: eval_proj (IHe _ _ _ Ec) H.
      * by case=> <-; apply: eval_proj_accu; apply: IHe.
      * case Ef: (force_fun n _) => [[? ? ?|?|tag vs|a args|? ? ? ?|? ? ? ?|?|? ?]|] //.
        -- by move=> H; apply: eval_proj_cofix (IHe _ _ _ Ec) (IHf _ _ Ef) H.
        -- by case=> <-; apply: eval_proj_cofix_accu (IHe _ _ _ Ec) (IHf _ _ Ef).
    + by case=> <-; constructor.
    + case: uC => [|l u].
      * case Eg: (G kn) => [[m b|kn'||? ? ?]|] //.
        -- by move/IHe => H; apply: eval_const Eg H.
        -- by case=> <-; apply: eval_const_accu.
      * case Eu: (inst_eval _ _) => [u'|] //; case Eg: (G kn) => [[m b|kn'||nu m b]|] //.
        -- by case=> <-; apply: (eval_const_accu_inst _ _ _ _ _ Eg Eu).
        -- case: (Nat.eqb_spec nu #|l :: u|) => // Enu; subst nu.
           case Ev: (eval_fun n [] _) => [vf|] // /IHp Hp.
           by apply: (eval_const_inst _ _ _ _ _ _ _ _ _ Eg (IHe _ _ _ Ev) Eu Hp).
    + by case=> <-; constructor.
    + case Ea: (eval_args_fun n ρ args) => [vs|] //.
      case Eu: (uints_of vs) => [xs|].
      * rw (uints_of_spec _ _ Eu) in Ea.
        case Er: (prim_op_eval op xs) => [r|] // [<-].
        by apply: eval_prim Er; apply: IHa.
      * case: ifP => // Hi.
        case Eg: (G kn) => [[]|] // [<-].
        by apply: eval_prim_accu Eg; [apply: IHa | rw Hi].
    + case Ea: (eval_args_fun n ρ args) => [vs|] //; case Ed: (eval_fun n ρ def) => [vd|] // [<-].
      by constructor; [apply: IHa | apply: IHe].
    + by [].
    + case Ea: (eval_args_fun n ρ args) => [vs|] //.
      case: ifP => Hc.
      * case: uC => [|l u] //=; case Eg: (G kn) => [[]|] //; case Eu: (inst_eval _ _) => [u'|] //.
        case Ep: (eval_fun n ρ p) => [vp|] // [<-].
        by apply: eval_camlprim_accu (IHe _ _ _ Ep) (IHa _ _ _ Ea) Hc _ Eg Eu.
      * case Er: (arr_eval _ _ _ _) => [r|] //= [<-].
        by apply: eval_camlprim (IHa _ _ _ Ea) _ Er; rw Hc.
  - move=> ρ [|l ls] vs /=; first by case=> <-; constructor.
    case El: (eval_fun n ρ l) => [v|] //.
    case Els: (eval_args_fun n ρ ls) => [vs'|] // [<-].
    by constructor; auto.
  - move=> f vs v /=.
    case: (Nat.eqb_spec #|vs| 0) => //= Hl0.
    have Hne : vs <> [] by move=> E; apply: Hl0; rw E.
    case: f => [ρ k b|tag|tag args|a args|ρ defs i args|ρ defs i args|?|? ?] //.
    + case: (Nat.eqb_spec #|vs| k) => [Hk H|Hk].
        by apply: apply_exact; auto.
      case: (Nat.ltb_spec #|vs| k) => [Hlt [<-]|Hge].
        by apply: apply_partial.
      case: (Nat.eqb_spec k 0) => //= Hk0.
      case Eb: (eval_fun _ _ _) => [v1|] // Hp.
      have Hl1 : #|firstn k vs| = k by rw length_firstn; lia.
      have Hl2 : #|skipn k vs| <> 0 by rw length_skipn; lia.
      rw -(firstn_skipn k vs).
      apply: (apply_over _ _ _ _ _ v1).
      * by move=> E; rw E /= in Hl1; lia.
      * exact: Hl1.
      * by move=> E; apply: Hl2; rw E.
      * by apply: IHe.
      * by apply: IHp.
    + by case=> <-; constructor.
    + case Ed: (nth_error defs i) => [d|] //.
      case: (Nat.leb_spec #|args ++ vs| (lf_rarg d)) => [Hle [<-]|Hgt].
        exact: apply_fix_partial Hne Ed Hle.
      case En: (nth_error (args ++ vs) (lf_rarg d)) => [vr|] //.
      have Hfix ids b : is_ctor_value vr -> decompose_Llam (lf_body d) = (ids, b) ->
          (let all := args ++ vs in
           if #|all| =? #|ids| then eval_fun n (List.rev all ++ fix_env ρ defs) b
           else if #|all| <? #|ids| then
             Some (Vclos (List.rev all ++ fix_env ρ defs) (#|ids| - #|all|) b)
           else
             match eval_fun n (List.rev (firstn #|ids| all) ++ fix_env ρ defs) b with
             | Some v1 => apply_fun n v1 (skipn #|ids| all)
             | None => None
             end) = Some v ->
          apply (Vfix ρ defs i args) vs v.
        move=> Hc Hb /=.
        case: (Nat.eqb_spec #|args ++ vs| #|ids|) => [Hk /IHe H|Hk].
          exact: apply_fix_exact Hne Ed Hb En Hc Hk H.
        case: (Nat.ltb_spec #|args ++ vs| #|ids|) => [Hlt [<-]|Hge].
          exact: apply_fix_grab Hne Ed Hb En Hc Hlt.
        case Eb: (eval_fun _ _ _) => [v1|] // /IHp Hp.
        have E1 : args ++ vs = firstn #|ids| (args ++ vs) ++ skipn #|ids| (args ++ vs).
          by rw firstn_skipn.
        have E2 : #|firstn #|ids| (args ++ vs)| = #|ids| by rw length_firstn; lia.
        have E3 : skipn #|ids| (args ++ vs) <> [].
          by move=> E; have := length_skipn #|ids| (args ++ vs); rw E /=; lia.
        exact: apply_fix_over Hne Ed Hb En Hc E1 E2 E3 (IHe _ _ _ Eb) Hp.
      case: vr En Hfix => [? ? ?|tag|tag vs'|a aargs|? ? ? ?|? ? ? ?|?|? ?] En Hfix //=.
      * by case Eb: (decompose_Llam (lf_body d)) => [ids b]; apply: Hfix Eb.
      * case: (Nat.ltb_spec 0 tag) => //= Ht.
        case Eb: (decompose_Llam (lf_body d)) => [ids b]; apply: Hfix Eb => /=.
        exact/Nat.ltb_spec0.
      * by case=> <-; apply: apply_fix_accu Hne Ed En.
    + case Ed: (nth_error defs i) => [[ty bd]|] //.
      case Eb: (decompose_Llam bd) => [ids b] /=.
      case: (Nat.leb_spec #|args ++ vs| #|ids|) => // Hl [<-].
      exact: apply_cofix Hne Ed Eb Hl.
  - move=> v w /=.
    case: v => [ρ k b|tag|tag args|a args|ρ defs i args|ρ defs i args|?|? ?].
    1-5,7,8: by case=> <-; apply: force_done.
    case Ed: (nth_error defs i) => [[ty bd]|] //.
    case Eb: (decompose_Llam bd) => [ids b].
    case: (Nat.eqb_spec #|args| #|ids|) => // Hl.
    case Ee: (eval_fun n _ b) => [v'|] // /IHf Hf.
    exact: force_cofix Ed Eb Hl (IHe _ _ _ Ee) Hf.
Qed.

Lemma eval_fun_sound n ρ l v : eval_fun n ρ l = Some v -> eval ρ l v.
Proof. exact: (proj1 (eval_fun_sound_all n)). Qed.

Lemma apply_fun_sound n f vs v : apply_fun n f vs = Some v -> apply f vs v.
Proof. exact: (proj1 (proj2 (proj2 (eval_fun_sound_all n)))). Qed.

Lemma force_fun_sound n v w : force_fun n v = Some w -> force G v w.
Proof. exact: (proj2 (proj2 (proj2 (eval_fun_sound_all n)))). Qed.

Lemma run_switch_fun_sound n ρ brs v w :
  run_switch_fun n ρ brs v = Some w -> run_switch G ρ brs v w.
Proof.
  case: v => [ρ' k b'|tag|tag vs|a args|? ? ? ?|? ? ? ?|?|? ?] //=.
  - case Eb: (nth_error _ (int_tag tag)) => [b|] // Hb.
    by econstructor; eauto using eval_fun_sound.
  - case: (Nat.ltb_spec 0 tag) => // Ht.
    case Eb: (nth_error _ (tag - 1)) => [[ids b]|] // Hb.
    by econstructor; eauto using eval_fun_sound.
Qed.

(** The types of the functions of a block ([Vm.reduce_fix]: [interprete]
    of each type code in the environment of the block). *)
Fixpoint eval_types_fun (n : nat) (ρ : env) (defs : list lfixdef) : option (list value) :=
  match defs with
  | [] => Some []
  | d :: defs =>
    match eval_fun n ρ (lf_type d), eval_types_fun n ρ defs with
    | Some v, Some vs => Some (v :: vs)
    | _, _ => None
    end
  end.

Lemma eval_types_fun_sound n ρ defs vts :
  eval_types_fun n ρ defs = Some vts -> Forall2 (fun d vt => eval ρ (lf_type d) vt) defs vts.
Proof.
  elim: defs vts => [|d defs IH] vts /=; first by case=> <-.
  case E1: (eval_fun n ρ (lf_type d)) => [v|] //.
  case E2: (eval_types_fun n ρ defs) => [vs|] // [<-].
  by constructor; [exact: eval_fun_sound E1 | exact: IH].
Qed.

(** [Vm.reduce_cofix]: the types of the cofixpoints of a block, and their
    bodies as [Vmvalues.mk_cofix_body] gives them ([Conv.cofix_body_val]). *)
Fixpoint eval_list_fun {A} (f : A -> option value) (l : list A) : option (list value) :=
  match l with
  | [] => Some []
  | a :: l =>
    match f a, eval_list_fun f l with
    | Some v, Some vs => Some (v :: vs)
    | _, _ => None
    end
  end.

Lemma eval_list_fun_sound {A} (f : A -> option value) (P : A -> value -> Prop) l vs :
  (forall a v, f a = Some v -> P a v) -> eval_list_fun f l = Some vs -> Forall2 P l vs.
Proof.
  move=> Hf; elim: l vs => [|a l IH] vs /=; first by case=> <-.
  case E1: (f a) => [v|] //; case E2: (eval_list_fun f l) => [vs'|] // [<-].
  by constructor; [exact: Hf | exact: IH].
Qed.

Definition cofix_body_fun (n : nat) (ρ' : env) (d : lambda * lambda) : option value :=
  let '(ids, b) := decompose_Llam d.2 in
  match ids with
  | [] => eval_fun n ρ' b
  | _ :: _ => Some (Vclos ρ' #|ids| b)
  end.

Lemma cofix_body_fun_sound n ρ' d v :
  cofix_body_fun n ρ' d = Some v -> cofix_body_val G ρ' d v.
Proof.
  case: d => ty bd; rw /cofix_body_fun /=.
  case Eb: (decompose_Llam bd) => [[|id ids] b].
  - by move/eval_fun_sound; apply: cbv_val.
  - by case=> <-; apply: cbv_fun Eb _.
Qed.

End EvalFun.

(** [Vmvalues.check_fix]: the same function of blocks with the same
    number of functions and the same recursive arguments. *)
Definition check_fix_fun (i1 i2 : nat) (defs1 defs2 : list lfixdef) : bool :=
  (i1 =? i2) && (if list_eq_dec Nat.eq_dec (map lf_rarg defs1) (map lf_rarg defs2) then true else false).

(** ** The conversion test with fuel *)

(** Sequencing of comparisons: the first one that does not succeed
    decides, as [raise NotConvertible] in [vconv.ml]. *)
Local Notation "x &&& y" :=
  (match x with Some true => y | Some false => Some false | None => None end)
  (at level 40, left associativity).

Definition pair_eq_dec : forall x y : nat * nat, {x = y} + {x <> y}.
Proof. decide equality; exact: Nat.eq_dec. Defined.

Section Fun.
Context {cf : checker_flags} (Σ : global_env_ext) (G : ctable) (sort_cmpb : conv_pb -> sort -> sort -> bool).
Local Abbreviation eval_fun := (eval_fun G).
Local Abbreviation apply_fun := (apply_fun G).
Local Abbreviation eval_types_fun := (eval_types_fun G).
Local Abbreviation run_switch_fun := (run_switch_fun G).

(** Equality of two universe instances in the constraints
    ([Conversion.convert_instances ~flex:false]), level by level, through
    the comparison of sorts: [Type@{l1}] and [Type@{l2}] are equal exactly
    when [l1] and [l2] are. *)
Definition inst_cmpb (u1 u2 : list Level.t) : bool :=
  forallb2 (fun l1 l2 => sort_cmpb Conv (sType (Universe.of_level l1)) (sType (Universe.of_level l2))) u1 u2.

(** [Vmvalues.check_switch]: same reloc table. *)
Definition check_switch_fun (ci1 ci2 : case_info) : bool :=
  if list_eq_dec pair_eq_dec (rtbl Σ ci1) (rtbl Σ ci2) then true else false.

Fixpoint conv_val_fun (n : nat) (pb : conv_pb) (k : nat) (v1 v2 : value) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n => conv_whd_fun n pb k v1 v2
  end

(** [Vconv.conv_whd], cases in the order of [vconv.ml]; the block of tag 0
    is a product ([Vprod], [whd_val]), the other blocks are constructors. *)
with conv_whd_fun (n : nat) (pb : conv_pb) (k : nat) (v1 v2 : value) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    match v1, v2 with
    | Vblock t1 vs1, Vblock t2 vs2 =>
      if (t1 =? 0) && (t2 =? 0) then
        match vs1, vs2 with
        | [vd1; vc1], [vd2; vc2] => conv_val_fun n Conv k vd1 vd2 &&& conv_fun_fun n pb k vc1 vc2
        | _, _ => None
        end
      else if (t1 =? 0) || (t2 =? 0) then Some false
      else if (t1 =? t2) && (#|vs1| =? #|vs2|) then conv_args_fun n k vs1 vs2
      else Some false
    | Vclos _ _ _, Vclos _ _ _ => conv_fun_fun n Conv k v1 v2
    | Vint i1, Vint i2 => Some (PrimInt63.eqb i1 i2)
    | Varr es1 d1, Varr es2 d2 =>
      if #|es1| =? #|es2| then conv_args_fun n k es1 es2 &&& conv_val_fun n Conv k d1 d2
      else Some false
    | Vaccu a1 args1, Vaccu a2 args2 =>
      let '(h1, stk1) := whd_accu a1 args1 [] in
      let '(h2, stk2) := whd_accu a2 args2 [] in
      conv_atom_fun n pb k h1 stk1 h2 stk2
    | Vfix ρ1 d1 i1 a1, Vfix ρ2 d2 i2 a2 =>
      (* unapplied ([None]) or applied to the same number of arguments
         ([Some]): [conv_fix], then [conv_arguments] *)
      if #|a1| =? #|a2| then
        (if check_fix_fun i1 i2 d1 d2 then conv_fix_fun n k ρ1 d1 ρ2 d2 else Some false)
        &&& conv_args_fun n k a1 a2
      else Some false
    | Vcofix ρ1 d1 i1 a1, Vcofix ρ2 d2 i2 a2 =>
      (* unapplied or applied to the same number of arguments:
         [conv_cofix], then [conv_arguments] *)
      if #|a1| =? #|a2| then
        (if i1 =? i2 then conv_cofix_fun n k ρ1 d1 ρ2 d2 else Some false)
        &&& conv_args_fun n k a1 a2
      else Some false
    | _, _ =>
      if xorb (is_clos v1) (is_clos v2) then
        (* eta on the fly: [apply_whd k] on both sides *)
        match apply_fun n v1 [fresh_var k], apply_fun n v2 [fresh_var k] with
        | Some w1, Some w2 => conv_val_fun n Conv (S k) w1 w2
        | _, _ => None
        end
      else Some false
    end
  end

(** [Vconv.conv_fun] / [Vm.decompose_vfun2]. *)
with conv_fun_fun (n : nat) (pb : conv_pb) (k : nat) (v1 v2 : value) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    match v1, v2 with
    | Vclos _ n1 _, Vclos _ n2 _ =>
      let m := Nat.min n1 n2 in
      match apply_fun n v1 (fresh k m), apply_fun n v2 (fresh k m) with
      | Some w1, Some w2 => conv_val_fun n pb (k + m) w1 w2
      | _, _ => None
      end
    | _, _ => None
    end
  end

(** [Vconv.conv_fix] after [check_fix]: [reduce_fix] on both sides (the
    types are evaluated, the bodies closed over fresh variables), then the
    types and the bodies ([conv_vect]; two closures are compared by
    [conv_val] as by [conv_fun]). *)
with conv_fix_fun (n : nat) (k : nat) (ρ1 : env) (d1 : list lfixdef) (ρ2 : env) (d2 : list lfixdef)
    {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    match eval_types_fun n ρ1 d1, eval_types_fun n ρ2 d2 with
    | Some vts1, Some vts2 =>
      conv_args_fun n k vts1 vts2
      &&& conv_args_fun n (k + #|d1|) (fix_bodies k ρ1 d1) (fix_bodies k ρ2 d2)
    | _, _ => None
    end
  end

(** [Vconv.conv_cofix] after the test [i1 = i2] of [check_cofix]: the
    same number of cofixpoints, [reduce_cofix] on both sides, then the
    types and the bodies. *)
with conv_cofix_fun (n : nat) (k : nat) (ρ1 : env) (d1 : list (lambda * lambda))
    (ρ2 : env) (d2 : list (lambda * lambda)) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    if #|d1| =? #|d2| then
      match eval_list_fun (fun d => eval_fun n ρ1 d.1) d1,
            eval_list_fun (fun d => eval_fun n ρ2 d.1) d2,
            eval_list_fun (cofix_body_fun G n (List.rev (fresh k #|d1|) ++ ρ1)) d1,
            eval_list_fun (cofix_body_fun G n (List.rev (fresh k #|d2|) ++ ρ2)) d2 with
      | Some vts1, Some vts2, Some vbs1, Some vbs2 =>
        conv_args_fun n k vts1 vts2 &&& conv_args_fun n (k + #|d1|) vbs1 vbs2
      | _, _, _, _ => None
      end
    else Some false
  end

(** [Vconv.conv_atom], on the fragment's atoms. *)
with conv_atom_fun (n : nat) (pb : conv_pb) (k : nat) (a1 : atom) (stk1 : list zipper)
    (a2 : atom) (stk2 : list zipper) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    match a1, a2 with
    | Aind i1, Aind i2 =>
      if (i1 == i2) && compare_stack stk1 stk2 then
        match stk1, stk2 with
        | Zapp (Vuinst u1 :: args1) :: stk1', Zapp (Vuinst u2 :: args2) :: stk2' =>
          (* a polymorphic inductive type: [convert_inductives], then
             [conv_arguments ~from:1] after [conv_stack] *)
          if inst_cmpb u1 u2 then conv_stack_fun n k stk1' stk2' &&& conv_args_fun n k args1 args2
          else Some false
        | _, _ => conv_stack_fun n k stk1 stk2
        end
      else Some false
    | Arel l1, Arel l2 =>
      if (l1 =? l2) && compare_stack stk1 stk2 then conv_stack_fun n k stk1 stk2
      else Some false
    | Asort s1, Asort s2 => Some (sort_cmpb pb s1 s2)
    | Aconst c1, Aconst c2 =>
      if (c1 == c2) && compare_stack stk1 stk2 then
        match stk1, stk2 with
        | Zapp (Vuinst u1 :: args1) :: stk1', Zapp (Vuinst u2 :: args2) :: stk2' =>
          (* a polymorphic constant: [convert_instances], then
             [conv_arguments ~from:1] after [conv_stack] *)
          if inst_cmpb u1 u2 then conv_stack_fun n k stk1' stk2' &&& conv_args_fun n k args1 args2
          else Some false
        | _, _ => conv_stack_fun n k stk1 stk2
        end
      else Some false
    | Aswitch _ _ _ _ _, _ | _, Aswitch _ _ _ _ _ => None
    | Afix _ _ _ _ _, _ | _, Afix _ _ _ _ _ =>
      (* not a head: [whd_accu] decomposes a fixpoint stuck on an
         accumulator ([Zfix]) *)
      None
    | Aproj _ _, _ | _, Aproj _ _ =>
      (* not a head: [whd_accu] decomposes a projection stuck on an
         accumulator ([Zproj]) *)
      None
    | _, _ => Some false
    end
  end

(** [Vconv.conv_stack]. *)
with conv_stack_fun (n : nat) (k : nat) (stk1 stk2 : list zipper) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    match stk1, stk2 with
    | [], [] => Some true
    | Zapp args1 :: stk1, Zapp args2 :: stk2 =>
      conv_args_fun n k args1 args2 &&& conv_stack_fun n k stk1 stk2
    | Zfix ρ1 d1 i1 a1 :: stk1, Zfix ρ2 d2 i2 a2 :: stk2 =>
      (if check_fix_fun i1 i2 d1 d2 then conv_fix_fun n k ρ1 d1 ρ2 d2 else Some false)
      &&& conv_args_fun n k a1 a2 &&& conv_stack_fun n k stk1 stk2
    | Zswitch ci1 ρ1 pt1 brs1 :: stk1, Zswitch ci2 ρ2 pt2 brs2 :: stk2 =>
      if check_switch_fun ci1 ci2 then
        (* [type_of_switch] *)
        match eval_fun n ρ1 pt1, eval_fun n ρ2 pt2 with
        | Some vt1, Some vt2 =>
          conv_val_fun n Conv k vt1 vt2
          &&& conv_branches_fun n k ρ1 brs1 ρ2 brs2 (rtbl Σ ci1)
          &&& conv_stack_fun n k stk1 stk2
        | _, _ => None
        end
      else Some false
    | Zproj n1 :: stk1, Zproj n2 :: stk2 =>
      if n1 =? n2 then conv_stack_fun n k stk1 stk2 else Some false
    | _, _ => Some false
    end
  end

(** The loop over [branch_of_switch] in [Vconv.conv_stack]. *)
with conv_branches_fun (n : nat) (k : nat) (ρ1 : env) (brs1 : lam_branches)
    (ρ2 : env) (brs2 : lam_branches) (rt : list (nat * nat)) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    match rt with
    | [] => Some true
    | (tag, a) :: rt =>
      match run_switch_fun n ρ1 brs1 (branch_arg k tag a),
            run_switch_fun n ρ2 brs2 (branch_arg k tag a) with
      | Some w1, Some w2 =>
        conv_val_fun n Conv (k + a) w1 w2 &&& conv_branches_fun n k ρ1 brs1 ρ2 brs2 rt
      | _, _ => None
      end
    end
  end

(** [Vconv.conv_arguments] (lengths first). *)
with conv_args_fun (n : nat) (k : nat) (vs1 vs2 : list value) {struct n} : option bool :=
  match n with
  | 0 => None
  | S n =>
    if #|vs1| =? #|vs2| then
      match vs1, vs2 with
      | v1 :: vs1, v2 :: vs2 => conv_val_fun n Conv k v1 v2 &&& conv_args_fun n k vs1 vs2
      | _, _ => Some true
      end
    else Some false
  end.

(** ** Soundness *)

Hypothesis sort_cmpb_sound : forall pb s1 s2, sort_cmpb pb s1 s2 -> compare_sort Σ pb s1 s2.
(** The table is the one of [Σ] ([Ctable.ccode]). *)
Hypothesis HG : G = ccode Σ.

Lemma eval_fun_sound' n ρ l v : eval_fun n ρ l = Some v -> Eval.eval (ccode Σ) ρ l v.
Proof. by rw -HG; exact: eval_fun_sound. Qed.

Lemma apply_fun_sound' n f vs v : apply_fun n f vs = Some v -> Eval.apply (ccode Σ) f vs v.
Proof. by rw -HG; exact: apply_fun_sound. Qed.

Lemma run_switch_fun_sound' n ρ brs v w :
  run_switch_fun n ρ brs v = Some w -> run_switch (ccode Σ) ρ brs v w.
Proof. by rw -HG; exact: run_switch_fun_sound. Qed.

Lemma eval_types_fun_sound' n ρ defs vts :
  eval_types_fun n ρ defs = Some vts ->
  Forall2 (fun d vt => Eval.eval (ccode Σ) ρ (lf_type d) vt) defs vts.
Proof. by rw -HG; exact: eval_types_fun_sound. Qed.

Lemma inst_cmpb_sound u1 u2 :
  inst_cmpb u1 u2 ->
  cmp_universe_instance (compare_universe Σ Conv) (Instance.of_level_instance u1) (Instance.of_level_instance u2).
Proof.
  rw /inst_cmpb /cmp_universe_instance /Instance.of_level_instance.
  elim: u1 u2 => [|l1 u1 IH] [|l2 u2] //= /andP [/sort_cmpb_sound H /IH].
  by constructor => //; rw -compare_sort_type.
Qed.

Lemma seq_true (x y : option bool) : (x &&& y) = Some true -> x = Some true /\ y = Some true.
Proof. by case: x => [[]|]. Qed.

Lemma check_fix_funP i1 i2 d1 d2 :
  check_fix_fun i1 i2 d1 d2 -> i1 = i2 /\ map lf_rarg d1 = map lf_rarg d2.
Proof. by rw /check_fix_fun; case: Nat.eqb_spec => //= ->; case: list_eq_dec. Qed.

Lemma conv_fun_sound_all n :
  (forall pb k v1 v2, conv_val_fun n pb k v1 v2 = Some true -> conv_val Σ pb k v1 v2) /\
  (forall pb k v1 v2, conv_whd_fun n pb k v1 v2 = Some true -> conv_whd Σ pb k v1 v2) /\
  (forall pb k v1 v2, conv_fun_fun n pb k v1 v2 = Some true -> conv_fun Σ pb k v1 v2) /\
  (forall k ρ1 d1 ρ2 d2, map lf_rarg d1 = map lf_rarg d2 ->
     conv_fix_fun n k ρ1 d1 ρ2 d2 = Some true -> conv_fix Σ k ρ1 d1 ρ2 d2) /\
  (forall pb k a1 s1 a2 s2, conv_atom_fun n pb k a1 s1 a2 s2 = Some true -> conv_atom Σ pb k a1 s1 a2 s2) /\
  (forall k s1 s2, conv_stack_fun n k s1 s2 = Some true -> conv_stack Σ k s1 s2) /\
  (forall k ρ1 b1 ρ2 b2 rt, conv_branches_fun n k ρ1 b1 ρ2 b2 rt = Some true ->
                            conv_branches Σ k ρ1 b1 ρ2 b2 rt) /\
  (forall k vs1 vs2, conv_args_fun n k vs1 vs2 = Some true -> conv_args Σ k vs1 vs2) /\
  (forall k ρ1 d1 ρ2 d2, conv_cofix_fun n k ρ1 d1 ρ2 d2 = Some true ->
     conv_cofix Σ k ρ1 d1 ρ2 d2).
Proof.
  elim: n => [|n [IHv [IHw [IHf [IHx [IHa [IHs [IHb [IHargs IHc]]]]]]]]];
    first by (split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]) => /= *.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - (* conv_val *)
    by move=> pb k v1 v2 /= /IHw H; constructor.
  - (* conv_whd *)
    move=> pb k v1 v2 /=.
    have Heta : xorb (is_clos v1) (is_clos v2) ->
      match apply_fun n v1 [fresh_var k], apply_fun n v2 [fresh_var k] with
      | Some w1, Some w2 => conv_val_fun n Conv (S k) w1 w2
      | _, _ => None
      end = Some true -> conv_whd Σ pb k v1 v2.
    { move=> Hx.
      case E1: (apply_fun n v1 _) => [w1|] //.
      case E2: (apply_fun n v2 _) => [w2|] // H.
      by apply: (cw_eta _ _ _ _ _ w1 w2) => //; [exact: apply_fun_sound' E1|
                                              exact: apply_fun_sound' E2|exact: IHv]. }
    case: v1 Heta => [ρ1 n1 b1|t1|t1 vs1|a1 args1|ρ1 d1 i1 fa1|ρ1 d1 i1 fa1|?|es1 dd1];
      case: v2 => [ρ2 n2 b2|t2|t2 vs2|a2 args2|ρ2 d2 i2 fa2|ρ2 d2 i2 fa2|?|es2 dd2] //= Heta; try exact: (Heta isT).
    + by move/IHf => H; constructor.
    + (* [Int.equal] on the immediates, the primitive equality of the
         kernel on 63-bit integers *)
      by case=> /Uint63Axioms.eqb_correct <-; constructor.
    + clear Heta; case: (Nat.eqb_spec t1 0) => [->|Ht1]; case: (Nat.eqb_spec t2 0) => [->|Ht2] //=.
      * case: vs1 => [|vd1 [|vc1 []]] //; case: vs2 => [|vd2 [|vc2 []]] //.
        by case/seq_true => /IHv H1 /IHf H2; constructor.
      * case: (Nat.eqb_spec t1 t2) => //= <-; case: (Nat.eqb_spec #|vs1| #|vs2|) => //= _.
        by move/IHargs => H; constructor => //; lia.
    + case E1: (whd_accu a1 args1 []) => [h1 stk1].
      case E2: (whd_accu a2 args2 []) => [h2 stk2].
      by move/IHa => H; econstructor; eauto.
    + case: (Nat.eqb_spec #|fa1| #|fa2|) => // _.
      case Hc: (check_fix_fun i1 i2 d1 d2) => //.
      case/check_fix_funP: Hc => <- Hr.
      by case/seq_true => /(IHx _ _ _ _ _ Hr) H1 /IHargs H2; constructor.
    + case: (Nat.eqb_spec #|fa1| #|fa2|) => // _.
      case: (Nat.eqb_spec i1 i2) => // <-.
      by case/seq_true => /IHc H1 /IHargs H2; constructor.
    + case: (Nat.eqb_spec #|es1| #|es2|) => // _.
      by case/seq_true => /IHargs H1 /IHv H2; constructor.
  - (* conv_fun *)
    move=> pb k [ρ1 n1 b1|||||||] // [ρ2 n2 b2|||||||] //=.
    case E1: (apply_fun n _ _) => [w1|] //.
    case E2: (apply_fun n _ _) => [w2|] // H.
    by apply: (cf_fun _ _ _ _ _ _ _ _ _ w1 w2);
      [exact: apply_fun_sound' E1|exact: apply_fun_sound' E2|exact: IHv].
  - (* conv_fix *)
    move=> k ρ1 d1 ρ2 d2 Hr /=.
    case E1: (eval_types_fun n ρ1 d1) => [vts1|] //.
    case E2: (eval_types_fun n ρ2 d2) => [vts2|] //.
    case/seq_true => /IHargs H1 /IHargs H2.
    exact: (cfix _ _ _ _ _ _ vts1 vts2 Hr (eval_types_fun_sound' _ _ _ _ E1)
              (eval_types_fun_sound' _ _ _ _ E2) H1 H2).
  - (* conv_atom *)
    move=> pb k a1 s1 a2 s2 /=.
    case: a1 => [l1|acc1 ci1 ρ1 pt1 brs1|so1|i1|? ? ? ? ?|? ?|c1];
      case: a2 => [l2|acc2 ci2 ρ2 pt2 brs2|so2|i2|? ? ? ? ?|? ?|c2] //=.
    + case: (Nat.eqb_spec l1 l2) => //= <-.
      case Hc: (compare_stack s1 s2) => //= /IHs H.
      by constructor; rw ?Hc.
    + by move=> [] /sort_cmpb_sound H; constructor.
    + case: (eqb_spec i1 i2) => //= <-.
      case Hc: (compare_stack s1 s2) => //=.
      have Hd : forall s1 s2, compare_stack s1 s2 ->
          conv_stack_fun n k s1 s2 = Some true -> conv_atom Σ pb k (Aind i1) s1 (Aind i1) s2.
        by move=> ? ? Hc' /IHs H; constructor; rw ?Hc'.
      move: Hc; case: s1 => [|z1 s1]; first exact: Hd.
      case: z1 => [args1|? ? ? ?|? ? ? ?|?]; try exact: Hd.
      case: args1 => [|v1 args1]; first exact: Hd.
      case: v1 => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u1|? ?]; try exact: Hd.
      case: s2 => [|z2 s2]; first exact: Hd.
      case: z2 => [args2|? ? ? ?|? ? ? ?|?]; try exact: Hd.
      case: args2 => [|v2 args2]; first exact: Hd.
      case: v2 => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u2|? ?]; try exact: Hd.
      move=> Hc; case Hu: (inst_cmpb _ _) => //; case/seq_true => /IHs H1 /IHargs H2.
      exact: ca_ind_inst Hc (inst_cmpb_sound _ _ Hu) H1 H2.
    + case: (eqb_spec c1 c2) => //= <-.
      case Hc: (compare_stack s1 s2) => //=.
      have Hd : forall s1 s2, compare_stack s1 s2 ->
          conv_stack_fun n k s1 s2 = Some true -> conv_atom Σ pb k (Aconst c1) s1 (Aconst c1) s2.
        by move=> ? ? Hc' /IHs H; constructor; rw ?Hc'.
      move: Hc; case: s1 => [|z1 s1]; first exact: Hd.
      case: z1 => [args1|? ? ? ?|? ? ? ?|?]; try exact: Hd.
      case: args1 => [|v1 args1]; first exact: Hd.
      case: v1 => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u1|? ?]; try exact: Hd.
      case: s2 => [|z2 s2]; first exact: Hd.
      case: z2 => [args2|? ? ? ?|? ? ? ?|?]; try exact: Hd.
      case: args2 => [|v2 args2]; first exact: Hd.
      case: v2 => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u2|? ?]; try exact: Hd.
      move=> Hc; case Hu: (inst_cmpb _ _) => //; case/seq_true => /IHs H1 /IHargs H2.
      exact: ca_const_inst Hc (inst_cmpb_sound _ _ Hu) H1 H2.
  - (* conv_stack *)
    move=> k [|[args1|ρ1 d1 i1 a1|ci1 ρ1 pt1 brs1|n1] s1]
             [|[args2|ρ2 d2 i2 a2|ci2 ρ2 pt2 brs2|n2] s2] //=.
    + by move=> _; constructor.
    + by case/seq_true => /IHargs H1 /IHs H2; constructor.
    + case Hc: (check_fix_fun i1 i2 d1 d2) => //.
      case/check_fix_funP: Hc => <- Hr.
      by case/seq_true => /seq_true [/(IHx _ _ _ _ _ Hr) H1 /IHargs H2] /IHs H3; constructor.
    + case Hsw: (check_switch_fun ci1 ci2) => //=.
      have Hrt : rtbl Σ ci1 = rtbl Σ ci2.
      { by move: Hsw; rw /check_switch_fun; case: list_eq_dec. }
      case E1: (eval_fun n ρ1 pt1) => [vt1|] //.
      case E2: (eval_fun n ρ2 pt2) => [vt2|] //.
      case/seq_true => /seq_true [/IHv Ht /IHb Hb] /IHs Hs.
      have Hv1 := eval_fun_sound' _ _ _ _ E1.
      have Hv2 := eval_fun_sound' _ _ _ _ E2.
      by econstructor; eauto.
    + by case: (Nat.eqb_spec n1 n2) => // <- /IHs H; constructor.
  - (* conv_branches *)
    move=> k ρ1 b1 ρ2 b2 [|[tag a] rt] /=; first by move=> _; constructor.
    case E1: (run_switch_fun n ρ1 b1 _) => [w1|] //.
    case E2: (run_switch_fun n ρ2 b2 _) => [w2|] //.
    case/seq_true => /IHv H1 /IHb H2.
    have Hr1 := run_switch_fun_sound' _ _ _ _ _ E1.
    have Hr2 := run_switch_fun_sound' _ _ _ _ _ E2.
    by econstructor; eauto.
  - (* conv_args *)
    move=> k vs1 vs2 /=.
    case: (Nat.eqb_spec #|vs1| #|vs2|) => // Hl.
    case: vs1 Hl => [|v1 vs1]; case: vs2 => [|v2 vs2] //= Hl.
    + by move=> _; constructor.
    + by case/seq_true => /IHv H1 /IHargs H2; constructor.
  - (* conv_cofix *)
    move=> k ρ1 d1 ρ2 d2 /=.
    case: (Nat.eqb_spec #|d1| #|d2|) => // Hl.
    case E1: (eval_list_fun _ d1) => [vts1|] //.
    case E2: (eval_list_fun _ d2) => [vts2|] //.
    case E3: (eval_list_fun _ d1) => [vbs1|] //.
    case E4: (eval_list_fun _ d2) => [vbs2|] //.
    case/seq_true => /IHargs H1 /IHargs H2.
    apply: (ccofix _ _ _ _ _ _ vts1 vts2 vbs1 vbs2 Hl _ _ H1 _ _ H2).
    + by apply: eval_list_fun_sound E1 => d v; exact: eval_fun_sound'.
    + by apply: eval_list_fun_sound E2 => d v; exact: eval_fun_sound'.
    + by apply: eval_list_fun_sound E3 => d v; rw -HG; exact: cofix_body_fun_sound.
    + by apply: eval_list_fun_sound E4 => d v; rw -HG; exact: cofix_body_fun_sound.
Qed.

Theorem conv_val_fun_sound n pb k v1 v2 :
  conv_val_fun n pb k v1 v2 = Some true -> conv_val Σ pb k v1 v2.
Proof. exact: (proj1 (conv_fun_sound_all n)). Qed.

End Fun.

(** The test the differential test runs: the code of two closed terms
    ([vm_lambda_of_term], computed by the caller) evaluated in the empty
    environment and compared at depth 0, as [Vconv.vm_conv_gen] does with
    [nb_rel env = 0]. [None]: the model gives no verdict (out of fuel or
    stuck). *)
Definition conv_closed_fun {cf : checker_flags} (Σ : global_env_ext) (G : ctable)
    (sort_cmpb : conv_pb -> sort -> sort -> bool) (pb : conv_pb) (fuel : nat) (l1 l2 : lambda) : option bool :=
  match eval_fun G fuel [] l1, eval_fun G fuel [] l2 with
  | Some v1, Some v2 => conv_val_fun Σ G sort_cmpb fuel pb 0 v1 v2
  | _, _ => None
  end.

Corollary conv_closed_fun_sound {cf : checker_flags} (Σ : global_env_ext)
    (sort_cmpb : conv_pb -> sort -> sort -> bool) pb fuel l1 l2 :
  (forall pb s1 s2, sort_cmpb pb s1 s2 -> compare_sort Σ pb s1 s2) ->
  conv_closed_fun Σ (ccode Σ) sort_cmpb pb fuel l1 l2 = Some true ->
  exists v1 v2, eval (ccode Σ) (rel_env 0) l1 v1 /\ eval (ccode Σ) (rel_env 0) l2 v2 /\
    conv_val Σ pb 0 v1 v2.
Proof.
  move=> Hs; rw /conv_closed_fun.
  case E1: (eval_fun _ fuel [] l1) => [v1|] //.
  case E2: (eval_fun _ fuel [] l2) => [v2|] // H.
  exists v1, v2; split; [|split].
  - exact: eval_fun_sound E1.
  - exact: eval_fun_sound E2.
  - exact: conv_val_fun_sound Σ (ccode Σ) sort_cmpb Hs erefl _ _ _ _ _ H.
Qed.

(** Hence, with [Conv.conv_term_sound]: a [Some true] of the executable
    test on the code of two closed terms that the VM may compare
    ([vm_inv]) implies [pbηp pb]: [=ηp] for [Conv], [≤ηp] for [Cumul]
    (conversion extended with the primitive operations, Spec/PrimRed.v). *)
Corollary conv_term_fun_sound {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
    (R : context -> term -> term -> Prop) (HR : vm_inv Σ R)
    (Hcc : ccode_sound Σ) (Halias : alias_ok Σ (ccode Σ)) (Hmk : masks_ok Σ)
    (HPT : prim_table_wf Σ) {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}
    {CB : ctors_bounded Σ}
    (sort_cmpb : conv_pb -> sort -> sort -> bool) pb fuel t1 t2 l1 l2 :
  (forall pb s1 s2, sort_cmpb pb s1 s2 -> compare_sort Σ pb s1 s2) ->
  vm_lambda_of_term Σ (ccode Σ) t1 = Some l1 -> vm_lambda_of_term Σ (ccode Σ) t2 = Some l2 ->
  R [] t1 t2 -> conv_closed_fun Σ (ccode Σ) sort_cmpb pb fuel l1 l2 = Some true ->
  ∥ pbηp pb Σ [] t1 t2 ∥.
Proof.
  move=> Hs E1 E2 HR12 /(conv_closed_fun_sound _ _ _ _ _ _ Hs) [v1 [v2 [H1 [H2 H]]]].
  exact: (conv_term_sound Σ wfΣ R HR Hcc Halias Hmk HPT pb [] t1 t2 l1 l2 v1 v2).
Qed.

End PrimTable.
