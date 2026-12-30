(** * [eval_ok] as a function with fuel

    The simulation (Sim.v) takes its evaluations in [eval_ok]: the rules
    of Lambda/Eval.v with the three conditions that the VM leaves to typing
    (a branch binds as many variables as the matched block has fields; the
    tag of a projected block is below 245; no tested argument of the
    fallback of an operation on arrays is the bare function [S i] of a
    block of fixpoints). [eval_ok_fun] computes such evaluations, testing
    these conditions, and [eval_ok_fun_sound] says
    that its results are in [eval_ok]. It is [ConvFun.eval_fun] with these
    tests and without cofixpoints: it builds them but returns [None] where
    one is applied, matched or projected. The linker (Link.v) uses it to
    check that the body of a constant evaluates. *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Spec Require Import PrimOps ArrOps.
From VMC.Lambda Require Import Syntax Eval.
From VMC.Compile Require Import Bytegen Sim.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

(** [false] on the bare function [S i] of a block of fixpoints:
    [ok_camlprim_accu] requires that no tested argument is one. *)
Definition not_rec_fix (v : value) : bool :=
  match v with Vfix _ _ (S _) [] => false | _ => true end.

Lemma not_rec_fix_spec v : not_rec_fix v -> forall ρ' defs i, v <> Vfix ρ' defs (S i) [].
Proof. by case: v => // ρ defs [|i] [|? ?] // _ ρ' defs' j [_ _ <-]. Qed.

Section EvalOkFun.
Context (G : ctable).

Fixpoint eval_ok_fun (n : nat) (ρ : env) (l : lambda) {struct n} : option value :=
  match n with
  | 0 => None
  | S n =>
    match l with
    | Lrel i => nth_error ρ i
    | Llam ids b => Some (Vclos ρ #|ids| b)
    | Lapp f args =>
      match eval_ok_args_fun n ρ args, eval_ok_fun n ρ f with
      | Some vs, Some vf => apply_ok_fun n vf vs
      | _, _ => None
      end
    | Lint tag => Some (Vint (tag_int tag))
    | Lmakeblock tag args => option_map (Vblock tag) (eval_ok_args_fun n ρ args)
    | Lcase ci pt sc brs =>
      match eval_ok_fun n ρ sc with
      | Some (Vint i) =>
        match nth_error (constant_branches brs) (int_tag i) with
        | Some b => eval_ok_fun n ρ b
        | None => None
        end
      | Some (Vblock tag vs) =>
        if 0 <? tag then
          match nth_error (nonconstant_branches brs) (tag - 1) with
          | Some (ids, b) =>
            if #|ids| =? #|vs| then eval_ok_fun n (List.rev vs ++ ρ) b else None
          | None => None
          end
        else None
      | Some (Vaccu a args) => Some (Vaccu (Aswitch (Vaccu a args) ci ρ pt brs) [])
      | _ => None
      end
    | Lsort s =>
      match cur_inst ρ with
      | Some ι => Some (Vaccu (Asort s) (if Universes.closedu_sort 0 s then [] else [Vuinst ι]))
      | None => Some (Vaccu (Asort s) [])
      end
    | Lind ind [] => Some (Vaccu (Aind ind) [])
    | Lind ind ((_ :: _) as u) =>
      match inst_eval (cur_inst ρ) u with
      | Some u' => Some (Vaccu (Aind ind) [Vuinst u'])
      | None => None
      end
    | Lprod dom codom =>
      match eval_ok_fun n ρ dom, eval_ok_fun n ρ codom with
      | Some vd, Some vc => Some (Vblock 0 [vd; vc])
      | _, _ => None
      end
    | Llet _ d b =>
      match eval_ok_fun n ρ d with
      | Some vd => eval_ok_fun n (vd :: ρ) b
      | None => None
      end
    | Lval c => Some (value_of_sconst c)
    | Lfix init defs => Some (Vfix ρ defs init [])
    | Lproj p c =>
      match eval_ok_fun n ρ c with
      | Some (Vblock tag vs) =>
        if tag <? last_non_constant_constructor_tag then nth_error vs (proj_arg p) else None
      | Some (Vaccu a args) => Some (Vaccu (Aproj (proj_arg p) (Vaccu a args)) [])
      | _ => None
      end
    | Lcofix init defs => Some (Vcofix ρ defs init [])
    | Lconst kn [] =>
      match G kn with
      | Some (BCdefined _ b) => eval_ok_fun n [] b
      | Some BCconstant => Some (Vaccu (Aconst kn) [])
      | _ => None
      end
    | Lconst kn ((_ :: _) as u) =>
      match inst_eval (cur_inst ρ) u with
      | Some u' =>
        match G kn with
        | Some (BCdefined_poly nu _ b) =>
          if nu =? #|u| then
            match eval_ok_fun n [] (mkLlam [anonR] b) with
            | Some vf => apply_ok_fun n vf [Vuinst u']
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
      match eval_ok_args_fun n ρ args with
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
      match eval_ok_args_fun n ρ args, eval_ok_fun n ρ def with
      | Some vs, Some vd => Some (Varr vs vd)
      | _, _ => None
      end
    | Lcamlprim _ _ _ [] => None
    | Lcamlprim kn u op (p :: args) =>
      match eval_ok_args_fun n ρ args with
      | Some vs =>
        let tested := firstn (arr_ntested op) vs in
        if existsb is_closure_val tested then
          if forallb not_rec_fix tested then
            match u, G kn, inst_eval (cur_inst ρ) u, eval_ok_fun n ρ p with
            | _ :: _, Some BCconstant, Some u', Some vp => Some (Vaccu (Aconst kn) (Vuinst u' :: vp :: vs))
            | _, _, _, _ => None
            end
          else None
        else option_map value_of_arr_res (ArrOps.arr_eval val_int val_arr op vs)
      | None => None
      end
    end
  end

with eval_ok_args_fun (n : nat) (ρ : env) (ls : list lambda) {struct n} : option (list value) :=
  match n with
  | 0 => None
  | S n =>
    match ls with
    | [] => Some []
    | l :: ls =>
      match eval_ok_fun n ρ l, eval_ok_args_fun n ρ ls with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
    end
  end

with apply_ok_fun (n : nat) (f : value) (vs : list value) {struct n} : option value :=
  match n with
  | 0 => None
  | S n =>
    if #|vs| =? 0 then None
    else
      match f with
      | Vclos ρ k b =>
        if #|vs| =? k then eval_ok_fun n (List.rev vs ++ ρ) b
        else if #|vs| <? k then Some (Vclos (List.rev vs ++ ρ) (k - #|vs|) b)
        else if k =? 0 then None
        else
          match eval_ok_fun n (List.rev (firstn k vs) ++ ρ) b with
          | Some v1 => apply_ok_fun n v1 (skipn k vs)
          | None => None
          end
      | Vaccu a args => Some (Vaccu a (args ++ vs))
      | Vfix ρ defs i args =>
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
                if #|all| =? #|ids| then eval_ok_fun n (List.rev all ++ fix_env ρ defs) b
                else if #|all| <? #|ids| then
                  Some (Vclos (List.rev all ++ fix_env ρ defs) (#|ids| - #|all|) b)
                else
                  match eval_ok_fun n (List.rev (firstn #|ids| all) ++ fix_env ρ defs) b with
                  | Some v1 => apply_ok_fun n v1 (skipn #|ids| all)
                  | None => None
                  end
              else None
            | None => None
            end
        | None => None
        end
      | _ => None
      end
  end.

Lemma eval_ok_fun_sound_all n :
  (forall ρ l v, eval_ok_fun n ρ l = Some v -> eval_ok G ρ l v) /\
  (forall ρ ls vs, eval_ok_args_fun n ρ ls = Some vs -> eval_args_ok G ρ ls vs) /\
  (forall f vs v, apply_ok_fun n f vs = Some v -> apply_ok G f vs v).
Proof.
elim: n => [|n [IHe [IHa IHp]]]; first by split; [|split].
split; [|split].
- move=> ρ [i|ids b|f args|tag|tag args|ci pt sc brs|s|ind uI|dom codom|na d b|c|init defs|p c|init defs|kn uC|i|kn op args|args def|kn uP op args] v /=.
  + by move=> H; constructor.
  + by case=> <-; constructor.
  + case Ea: eval_ok_args_fun => [vs|] //; case Ef: eval_ok_fun => [vf|] // Hp.
    exact: ok_app (IHa _ _ _ Ea) (IHe _ _ _ Ef) (IHp _ _ _ Hp).
  + by case=> <-; constructor.
  + by case Ea: eval_ok_args_fun => [vs|] //= [<-]; constructor; apply: IHa.
  + case Es: (eval_ok_fun n ρ sc) => [[ρ' k b'|tag|tag vs|a args|? ? ? ?|? ? ? ?|?|? ?]|] //.
    * case Eb: nth_error => [b|] // Hb.
      exact: ok_case_int (IHe _ _ _ Es) Eb (IHe _ _ _ Hb).
    * case: (Nat.ltb_spec 0 tag) => // Ht.
      case Eb: nth_error => [[ids b]|] //; case: Nat.eqb_spec => // Hl Hb.
      exact: ok_case_block (IHe _ _ _ Es) Ht Eb Hl (IHe _ _ _ Hb).
    * by case=> <-; constructor; apply: IHe.
  + case Ei: (cur_inst ρ) => [ι|] [<-]; last by apply: ok_sort; rw Ei.
    case Es: (Universes.closedu_sort 0 s); last exact: (ok_sort_inst _ _ _ Ei Es).
    by apply: ok_sort; rw Ei /= Es.
  + case: uI => [|l u]; first by case=> <-; constructor.
    case Eu: (inst_eval _ _) => [u'|] // [<-].
    by apply: (ok_inductive_inst _ _ _ _ _ Eu).
  + case Ed: (eval_ok_fun n ρ dom) => [vd|] //; case Ec: eval_ok_fun => [vc|] // [<-].
    by constructor; apply: IHe.
  + case Ed: (eval_ok_fun n ρ d) => [vd|] // Hb.
    exact: ok_let (IHe _ _ _ Ed) (IHe _ _ _ Hb).
  + by case=> <-; constructor.
  + by case=> <-; constructor.
  + case Ec: eval_ok_fun => [[? ? ?|?|tag vs|a args|? ? ? ?|? ? ? ?|?|? ?]|] //.
    * case: ifP => // /Nat.ltb_spec0 Ht H; exact: ok_proj (IHe _ _ _ Ec) Ht H.
    * by case=> <-; apply: ok_proj_accu; apply: IHe.
  + by case=> <-; constructor.
  + case: uC => [|l u].
    * case Eg: (G kn) => [[m b|kn'||? ? ?]|] //.
      -- by move/IHe => H; apply: ok_const Eg H.
      -- by case=> <-; apply: ok_const_accu.
    * case Eu: (inst_eval _ _) => [u'|] //; case Eg: (G kn) => [[m b|kn'||nu m b]|] //.
      -- by case=> <-; apply: (ok_const_accu_inst _ _ _ _ _ Eg Eu).
      -- case: (Nat.eqb_spec nu #|l :: u|) => // Enu; subst nu.
         case Ev: (eval_ok_fun n [] _) => [vf|] // /IHp Hp.
         by apply: (ok_const_inst _ _ _ _ _ _ _ _ _ Eg (IHe _ _ _ Ev) Eu Hp).
  + by case=> <-; constructor.
  + case Ea: (eval_ok_args_fun n ρ args) => [vs|] //.
    case Eu: (uints_of vs) => [xs|].
    * rw (uints_of_spec _ _ Eu) in Ea.
      case Er: (prim_op_eval op xs) => [r|] // [<-].
      by apply: ok_prim Er; apply: IHa.
    * case: ifP => // Hi.
      case Eg: (G kn) => [[]|] // [<-].
      by apply: ok_prim_accu Eg; [apply: IHa | rw Hi].
  + case Ea: eval_ok_args_fun => [vs|] //; case Ed: eval_ok_fun => [vd|] // [<-].
    exact: ok_parray (IHa _ _ _ Ea) (IHe _ _ _ Ed).
  + case: args => [|p args] //.
    case Ea: (eval_ok_args_fun n ρ args) => [vs|] //=.
    case: ifP => Hc.
    * case: ifP => // Hf.
      case: uP => [|l u] //; case Eg: (G kn) => [[]|] //.
      case Eu: (inst_eval _ _) => [u'|] //; case Ep: eval_ok_fun => [vp|] // [<-].
      apply: ok_camlprim_accu Eg Eu => //; [exact: IHe Ep|exact: IHa Ea|].
      by apply/Forall_forall => x Hx; apply: not_rec_fix_spec; move/forallb_forall: Hf; apply.
    * case Er: ArrOps.arr_eval => [r|] //= [<-].
      by apply: ok_camlprim Er; [exact: IHa Ea|rw Hc].
- move=> ρ [|l ls] vs /=; first by case=> <-; constructor.
  case El: eval_ok_fun => [v|] //; case Els: eval_ok_args_fun => [vs'|] // [<-].
  by constructor; auto.
- move=> f vs v /=.
  case: (Nat.eqb_spec #|vs| 0) => //= Hl0.
  have Hne : vs <> [] by move=> E; apply: Hl0; rw E.
  case: f => [ρ k b|tag|tag args|a args|ρ defs i args|ρ defs i args|?|? ?] //.
  + case: (Nat.eqb_spec #|vs| k) => [Hk H|Hk]; first by apply: ok_apply_exact; auto.
    case: (Nat.ltb_spec #|vs| k) => [Hlt [<-]|Hge]; first exact: ok_apply_partial.
    case: (Nat.eqb_spec k 0) => //= Hk0.
    case Eb: eval_ok_fun => [v1|] // Hp.
    have Hl1 : #|firstn k vs| = k by rw length_firstn; lia.
    have Hl2 : #|skipn k vs| <> 0 by rw length_skipn; lia.
    rw -(firstn_skipn k vs).
    apply: (ok_apply_over _ _ _ _ _ v1 _ _ Hl1 _ (IHe _ _ _ Eb) (IHp _ _ _ Hp)).
    * by move=> E; rw E /= in Hl1; lia.
    * by move=> E; apply: Hl2; rw E.
  + by case=> <-; constructor.
  + case Ed: (nth_error defs i) => [d|] //.
    case: (Nat.leb_spec #|args ++ vs| (lf_rarg d)) => [Hle [<-]|Hgt].
      exact: ok_apply_fix_partial Hne Ed Hle.
    case En: (nth_error (args ++ vs) (lf_rarg d)) => [vr|] //.
    have Hfix ids b : is_ctor_value vr -> decompose_Llam (lf_body d) = (ids, b) ->
        (let all := args ++ vs in
         if #|all| =? #|ids| then eval_ok_fun n (List.rev all ++ fix_env ρ defs) b
         else if #|all| <? #|ids| then
           Some (Vclos (List.rev all ++ fix_env ρ defs) (#|ids| - #|all|) b)
         else
           match eval_ok_fun n (List.rev (firstn #|ids| all) ++ fix_env ρ defs) b with
           | Some v1 => apply_ok_fun n v1 (skipn #|ids| all)
           | None => None
           end) = Some v ->
        apply_ok G (Vfix ρ defs i args) vs v.
    { move=> Hc Hb /=.
      case: (Nat.eqb_spec #|args ++ vs| #|ids|) => [Hk /IHe H|Hk].
        exact: ok_apply_fix_exact Hne Ed Hb En Hc Hk H.
      case: (Nat.ltb_spec #|args ++ vs| #|ids|) => [Hlt [<-]|Hge].
        exact: ok_apply_fix_grab Hne Ed Hb En Hc Hlt.
      case Eb: eval_ok_fun => [v1|] // /IHp Hp.
      have E1 : args ++ vs = firstn #|ids| (args ++ vs) ++ skipn #|ids| (args ++ vs).
        by rw firstn_skipn.
      have E2 : #|firstn #|ids| (args ++ vs)| = #|ids| by rw length_firstn; lia.
      have E3 : skipn #|ids| (args ++ vs) <> [].
        by move=> E; have := length_skipn #|ids| (args ++ vs); rw E /=; lia.
      exact: ok_apply_fix_over Hne Ed Hb En Hc E1 E2 E3 (IHe _ _ _ Eb) Hp. }
    case: vr En Hfix => [? ? ?|tag|tag vs'|a aargs|? ? ? ?|? ? ? ?|?|? ?] En Hfix //=.
    * by case Eb: (decompose_Llam (lf_body d)) => [ids b]; apply: Hfix Eb.
    * case: (Nat.ltb_spec 0 tag) => //= Ht.
      case Eb: (decompose_Llam (lf_body d)) => [ids b]; apply: Hfix Eb => /=.
      exact/Nat.ltb_spec0.
    * by case=> <-; apply: ok_apply_fix_accu Hne Ed En.
Qed.

Theorem eval_ok_fun_sound n ρ l v : eval_ok_fun n ρ l = Some v -> eval_ok G ρ l v.
Proof. exact: (proj1 (eval_ok_fun_sound_all n)). Qed.

End EvalOkFun.

(** [eval_ok] is monotone in the table of constants. *)
Lemma eval_ok_table_mono (G G' : ctable) ρ l v :
  (forall kn bc, G kn = Some bc -> G' kn = Some bc) -> eval_ok G ρ l v -> eval_ok G' ρ l v.
Proof.
move=> HG.
have [H _] : (forall ρ l v, eval_ok G ρ l v -> eval_ok G' ρ l v) /\
    (forall ρ ls vs, eval_args_ok G ρ ls vs -> eval_args_ok G' ρ ls vs) /\
    (forall f vs v, apply_ok G f vs v -> apply_ok G' f vs v) /\
    (forall v w, force_ok G v w -> force_ok G' v w).
  apply: (eval_ok_all_mut G (fun ρ l v _ => eval_ok G' ρ l v) (fun ρ ls vs _ => eval_args_ok G' ρ ls vs)
    (fun f vs v _ => apply_ok G' f vs v) (fun v w _ => force_ok G' v w)).
  all: intros.
  1: exact: ok_rel.
  all: try (solve [econstructor; eassumption]).
  all: try (solve [econstructor; eauto 3]).
exact: H.
Qed.
