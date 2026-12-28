(** * L1 progress from typing

    [SimBack.wrong ρ l] says that the evaluation of [l] in [ρ] gets stuck
    (a match on a closure, a fixpoint, a product or a constructor without
    branch; the application of a constructor or a product; a fixpoint
    unfolded on a recursive argument that is neither a constructor nor an
    accumulator). The [_halting] theorems of Main/Halting.v assume
    [~ wrong ρ lam]. This file derives it from typing: code for a
    well-typed term ([otr], in particular [vm_lambda_of_term]) does not go
    wrong ([not_wrong_typed], [vm_not_wrong], [vm_not_wrong_nil]).

    The proof is a mutual induction on [wrong], [wrong_args] and
    [wrong_apply], following [Denote.eval_sound_gen] case by case, for
    code run in any universe instance ([not_wrong_gen]): the
    sub-evaluations that succeeded ([eval_ok]) are sound
    ([eval_sound_inst_all]: the term reduces to a term their value denotes), so
    the reducts stay well typed (subject reduction), and the stuck cases
    contradict typing:
    - a variable out of the environment: the code is scoped ([closedL];
      the code inside values is scoped, [ConvLift.codeok]);
    - a constructor or a product applied to more arguments
      ([Canonical.ctor_over_typed_false], [prod_app_typed_false]);
    - a matched constructor without branch, or with a branch of another
      arity: the constructor belongs to the matched inductive type
      ([welltyped_case_ctor], [branches_const], [branches_block]);
    - a match on, or a recursive argument that is, a closure, a product or
      a partially applied fixpoint: the scrutinee (resp. the recursive
      argument, [Canonical.fix_rarg_ind]) has an applied inductive type
      [mkApps (tInd ind u) args], which reduces only to applied inductive
      types ([invert_red_mkApps_tInd]); but a closure denotes a function,
      whose type reduces to a product ([VmEta.clos_prod_of_wf]), a product
      has a sort as type, and a fixpoint applied to at most its recursive
      argument has a type reducing to a product
      ([Canonical.fix_partial_type_prod]);
    - a function missing from its block of fixpoints: the typing of
      [tFix mfix i] ([inversion_Fix]);
    - a cofixpoint missing from its block ([inversion_CoFix]), applied to
      more arguments than the code of its body abstracts
      ([wap_cofix_arity]), or forced by a match or a projection
      ([wrong_force]) with another number of arguments: the type of a
      cofixpoint of the fragment is [n] products ending in an applied
      inductive type ([Translate.prod_ind]) and the code of its body
      abstracts these [n] products ([Otr.cofix_body_code]); it is applied
      to at most [n] arguments ([Conv.cofix_args_le]); matched or projected, it
      has an applied inductive type, hence exactly [n] arguments
      ([cofix_ind_arity]), and its body applied to the [n] variables is
      not a function, so its code abstracts exactly [n]
      ([lam_like_saturated_ind], [cofix_value_facts]);
    - a recursive argument that is a cofixpoint: its applied inductive
      types are coinductive ([cofix_ind_arity]), the type of a recursive
      argument is inductive ([Canonical.fix_rarg_ind]);
    - an immediate ([Vint]) also denotes an integer literal: matched,
      projected or applied, the literal would have an applied inductive
      type ([Denote.welltyped_case_not_int], [welltyped_proj_not_int]) or
      a product type ([int_app_typed_false]), but its type is the axiom
      [int], which no rule rewrites;
    - a primitive operation whose fallback finds no accumulator: the code
      names only primitive constants that are accumulators ([closedK],
      [Ctable.prim_const_ok]).

    The terms are typed in PCUIC extended with the rules of the primitive
    operations ([RewTyping.typing_x]); its metatheory is
    [RewMeta.rew_meta] (the facts of RewMetaProved.v, from the rule
    conditions and the hypotheses still assumed) and [RewMeta.rew_sr],
    and reductions
    are [⇝p*] ([Denote.eval_sound_inst_all]).

    The case of the partially applied fixpoints needs the fixpoint values
    ([Vfix ρ defs i args]) to have at most as many arguments as their
    recursive argument: [denote] does not record it, the invariant [fixok]
    does; evaluation preserves it ([eval_ok_fixok]), as the VM never builds
    such a partial application with more arguments (GRABREC,
    [apply_fix_partial]). [fixok] also says that a cofixpoint value
    ([Vcofix ρ defs i args]) has at most as many arguments as the code of
    its body abstracts ([cofix_ar]): L1 accumulates no more
    ([Eval.apply_cofix]); the progress proof does not need it (typing
    gives it where it matters).

    The environment of the main theorem is renamed: the values of [ρ],
    renamed by [ren_val g], denote [σ]. With [g] the identity this is
    [Forall2 denote ρ σ]; with [g = reindex #|Γ|] it covers the
    environment [Conv.rel_env #|Γ|] of the free variables of [Γ], whose
    atoms are levels ([vm_not_wrong]). Evaluation commutes with renaming
    ([ConvLift.eval_ren]) and the stuck conditions only look at the shape
    of values, which renaming keeps.

    Global constants: evaluation reads the table [ccode Σ] of the compiled
    bodies of the constants (Ctable.v). [Lconst kn] goes wrong when [kn] is
    an alias or missing from the table ([SimBack.w_const]); typing does not
    exclude it (an alias is a well-typed constant), the code does: the
    translation names only constants that evaluate ([get_alias]). This is
    the invariant [consts_ok] of the code, threaded with its scoping
    ([closedK] = [closedL] and [consts_ok]) and kept in the values by
    [fixok] (the code of closures and fixpoints); the compiled bodies of
    the constants must satisfy it too ([Hccons]), and so must the code of
    the main theorems (a hypothesis: a property of the translation and of
    the optimisation passes, not proved here). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICSigmaCalculus PCUICReduction PCUICTyping PCUICInversion PCUICSR PCUICConversion
  PCUICWellScopedCumulativity PCUICClosedTyp PCUICOnFreeVars
  PCUICValidity PCUICSpine PCUICInductiveInversion PCUICArities PCUICWeakeningTyp PCUICPosition PCUICGlobalEnv.
From VMC.Compile Require Import SimCompile Sim SimBack SimTyped.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Ctable Denote Optimize OtrInst OptimizeCorrect
  ConvLift Conv Canonical VmEta VmInv ClosProd.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require ArrOps.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From VMC.Lambda Require CtableSound.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.



(** ** Constants of the code

    L1 evaluates [Lconst kn] only when [kn] is defined ([BCdefined]) or an
    accumulator ([BCconstant]) in the table [G] ([SimBack.w_const]: an alias
    or a missing constant goes wrong). The translation only produces such
    names ([get_alias]); [consts_ok G l] says that the code [l] names
    only such constants, [closedK G k l] is [closedL k l] and
    [consts_ok G l] in one pass (the shape of [closedL]). *)
(** Boolean equations in [&&], by cases on the atoms. *)
Ltac bcase :=
  repeat (match goal with
    | |- context [andb ?a ?b] =>
        (lazymatch a with true => fail | false => fail | andb _ _ => fail | _ => case: a end) ||
        (lazymatch b with true => fail | false => fail | andb _ _ => fail | _ => case: b end)
    end; simpl); done.

Section Consts.
Context (G : ctable).

#[local] Abbreviation const_ok := (const_ok G).
#[local] Abbreviation consts_ok := (consts_ok G).
#[local] Abbreviation consts_defs := (consts_defs G).

Fixpoint closedK (k : nat) (l : lambda) : bool :=
  match l with
  | Lrel i => i <? k
  | Llam ids b => closedK (k + #|ids|) b
  | Lapp f args => closedK k f && forallb (closedK k) args
  | Lint _ => true
  | Lmakeblock _ args => forallb (closedK k) args
  | Lcase ci pt sc brs =>
    closedK k pt && closedK k sc && forallb (closedK k) (constant_branches brs) &&
    forallb (fun '(ids, b) => closedK (k + #|ids|) b) (nonconstant_branches brs)
  | Lsort _ | Lind _ _ => true
  | Lprod d c => closedK k d && closedK k c
  | Llet _ d b => closedK k d && closedK (S k) b
  | Lval _ => true
  | Lfix _ defs =>
    forallb (fun '(mk_lfixdef _ ty bd) => closedK k ty && closedK (k + #|defs|) bd) defs
  | Lproj _ c => closedK k c
  | Lcofix _ defs =>
    forallb (fun '(ty, bd) => closedK k ty && closedK (k + #|defs|) bd) defs
  | Lconst kn _ => const_ok kn
  | Luint _ => true
  | Lprim kn _ args => prim_const_ok G kn && forallb (closedK k) args
  | Lparray args def => forallb (closedK k) args && closedK k def
  | Lcamlprim kn _ _ args => prim_const_ok G kn && forallb (closedK k) args
  end.

Lemma closedK_spec l : forall k, closedK k l = closedL k l && consts_ok l.
Proof.
elim/lambda_ind_all: l => /=.
- by move=> n k; rw andbT.
- by move=> ids b IH k; rw IH.
- move=> f args IHf IHa k; rw IHf.
  rw (forallb_ext_Forall _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHa (fun x H => H k))).
  rw forallb_and_split; bcase.
- by [].
- move=> tag args IHa k.
  rw (forallb_ext_Forall _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHa (fun x H => H k))).
  by rw forallb_and_split.
- move=> ci pt sc [cs bs] IHpt IHsc IHcs IHbs k; move: IHcs IHbs => /= IHcs IHbs.
  rw IHpt IHsc.
  rw (forallb_ext_Forall _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHcs (fun x H => H k))).
  have -> : forallb (fun '(ids, b) => closedK (k + #|ids|) b) bs =
            forallb (fun '(ids, b) => closedL (k + #|ids|) b) bs &&
            forallb (fun '(_, b) => consts_ok b) bs.
    by elim: IHbs => //= -[ids b] l Hb _ IH; rw (Hb (k + #|ids|)) IH; bcase.
  rw forallb_and_split; bcase.
- by [].
- by [].
- by move=> d c IHd IHc k; rw IHd IHc; bcase.
- by move=> na d b IHd IHb k; rw IHd IHb; bcase.
- by [].
- move=> init defs IH k.
  have -> : forallb (fun '(mk_lfixdef _ ty bd) => closedK k ty && closedK (k + #|defs|) bd) defs =
            forallb (fun '(mk_lfixdef _ ty bd) => (closedL k ty && consts_ok ty) &&
                       (closedL (k + #|defs|) bd && consts_ok bd)) defs.
    apply: forallb_ext_Forall; apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb].
    by rw Ht Hb.
  move: (k + #|defs|) => m.
  by elim: defs {IH} => //= -[r ty bd] l -> /=; bcase.
- by move=> p c IH k; rw IH.
- move=> init defs IH k.
  have -> : forallb (fun '(ty, bd) => closedK k ty && closedK (k + #|defs|) bd) defs =
            forallb (fun '(ty, bd) => (closedL k ty && consts_ok ty) &&
                       (closedL (k + #|defs|) bd && consts_ok bd)) defs.
    apply: forallb_ext_Forall; apply: (Forall_impl IH) => -[ty bd] /= [Ht Hb].
    by rw Ht Hb.
  move: (k + #|defs|) => m.
  by elim: defs {IH} => //= -[ty bd] l -> /=; bcase.
- by [].
- by [].
- move=> kn op args IHa k.
  rw (forallb_ext_Forall _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHa (fun x H => H k))).
  rw forallb_and_split; bcase.
- move=> args def IHa IHd k; rw IHd.
  rw (forallb_ext_Forall _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHa (fun x H => H k))).
  rw forallb_and_split; bcase.
- move=> kn u op args IHa k.
  rw (forallb_ext_Forall _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHa (fun x H => H k))).
  rw forallb_and_split; bcase.
Qed.

Lemma closedK_closedL k l : closedK k l -> closedL k l.
Proof. by rw closedK_spec => /andP []. Qed.

Lemma closedK_consts k l : closedK k l -> consts_ok l.
Proof. by rw closedK_spec => /andP []. Qed.

Lemma closedK_intro k l : closedL k l -> consts_ok l -> closedK k l.
Proof. by rw closedK_spec => -> ->. Qed.


(** ** Partial applications of fixpoints *)

(** The number of arguments the body [bd] of a cofixpoint abstracts
    ([decompose_Llam]): the number a cofixpoint accumulates at most
    ([Eval.apply_cofix]) and is forced with ([Eval.force_cofix]). *)
Definition cofix_ar (bd : lambda) : nat := #|(decompose_Llam bd).1|.

Lemma cofix_ar_decompose bd ids b : decompose_Llam bd = (ids, b) -> cofix_ar bd = #|ids|.
Proof. by rw /cofix_ar => ->. Qed.

(** Every partial application of a fixpoint inside a value has at most as
    many arguments as its recursive argument, and every cofixpoint at most
    as many as its body abstracts ([cofix_ar]). Accumulators are never
    taken apart by L1 evaluation: their content is not constrained. The
    code of closures, fixpoints and cofixpoints names only constants of
    [G] that evaluate ([consts_ok]). *)
Fixpoint fixok (v : value) : bool :=
  match v with
  | Vclos ρ _ b => forallb fixok ρ && consts_ok b
  | Vint _ => true
  | Vblock _ vs => forallb fixok vs
  | Vaccu _ _ => true
  | Vfix ρ defs i args =>
      forallb fixok ρ && forallb fixok args &&
      (if nth_error defs i is Some d then #|args| <=? lf_rarg d else true) && consts_defs defs
  | Vcofix ρ defs i args =>
      forallb fixok ρ && forallb fixok args &&
      (if nth_error defs i is Some d then #|args| <=? cofix_ar d.2 else true) &&
      forallb (fun '(ty, bd) => consts_ok ty && consts_ok bd) defs
  | Vuinst _ => true
  | Varr es d => forallb fixok es && fixok d
  end.

Lemma fixok_ren g v : fixok (ren_val g v) = fixok v.
Proof.
move: v; apply: (proj1 (value_atom_ind (fun v => fixok (ren_val g v) = fixok v)
  (fun _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) => //=.
- by move=> ρ n b H; rw forallb_map_eq.
- by move=> tag vs H; rw forallb_map_eq.
- by move=> ρ defs i args H1 H2; rw !forallb_map_eq // length_map.
- by move=> ρ defs i args H1 H2; rw !forallb_map_eq // length_map.
- by move=> es d H ->; rw forallb_map_eq.
Qed.

Lemma forallb_fixok_ren g vs : forallb fixok (map (ren_val g) vs) = forallb fixok vs.
Proof. by rw forallb_map_eq //; apply/Forall_forall => v _; apply: fixok_ren. Qed.

Lemma fixok_sconst c : fixok (value_of_sconst c).
Proof.
elim/sconst_ind_all: c => //= tag args IH.
by rw forallb_map; apply: (Forall_and_forallb _ _ _ _ IH IH) => x H _.
Qed.

Lemma fixok_fix_env ρ defs : forallb fixok ρ -> consts_defs defs -> forallb fixok (fix_env ρ defs).
Proof.
move=> H Hd; rw /fix_env forallb_app H andbT; apply: forallb_fix_vals => j /=.
by rw H Hd andbT /=; case: nth_error.
Qed.

Lemma fixok_cofix_env ρ defs :
  forallb fixok ρ -> forallb (fun '(ty, bd) => consts_ok ty && consts_ok bd) defs ->
  forallb fixok (cofix_env ρ defs).
Proof.
move=> H Hd; rw /cofix_env forallb_app H andbT; apply: forallb_cofix_vals => j /=.
by rw H Hd andbT /=; case: nth_error.
Qed.

Lemma consts_decompose l ids b : consts_ok l -> decompose_Llam l = (ids, b) -> consts_ok b.
Proof. by case: l => //= *; match goal with E : (_, _) = (_, _) |- _ => case: E => _ <- end. Qed.

Lemma consts_body defs i d ids b :
  consts_defs defs -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  consts_ok b.
Proof.
move=> H Hn; have := nth_error_forallb Hn H.
by case: d {Hn} => r ty bd /= /andP [_ Hbd] /(consts_decompose _ _ _ Hbd).
Qed.

(* lot E *)
Lemma fixok_arr_eval op vs r :
  forallb fixok vs -> ArrOps.arr_eval val_int val_arr op vs = Some r -> fixok (value_of_arr_res r).
Proof using Type.
move=> H; case: op; case: vs H => [|v1 [|v2 [|v3 [|? ?]]]] //=.
- case: v1 => // i; rw /= andbT => Hv [<-] /=; rw Hv andbT /ArrOps.arr_make.
  by elim: (ArrOps.trunc_size i) => //= n ->; rw Hv.
- case: v1 => // es d; case: v2 => // i; rw /= !andbT => /andP [Hes Hd] [<-] /=; rw /ArrOps.arr_get.
  by elim: es (ArrOps.int_nat i) Hes => [|e es IH] [|n] //= /andP [He Hes]; [|exact: IH].
- by case: v1 => // es d; rw /= !andbT => /andP [_ Hd] [<-].
- case: v1 => // es d; case: v2 => // i; rw /= !andbT => /andP [/andP [Hes Hd] Hv] [<-] /=.
  rw Hd andbT /ArrOps.arr_set.
  by elim: es (ArrOps.int_nat i) Hes => [|e es IH] [|n] //= /andP [He Hes]; rw ?Hv ?He ?Hes //= IH.
- by case: v1 => // es d; rw /= !andbT => H [<-].
- by case: v1 => // es d _ [<-].
Qed.

(** Evaluation keeps [fixok], given that the compiled bodies of the
    constants name only constants that evaluate. *)
Lemma eval_ok_fixok_all (HG : consts_bodies G) :
  (forall ρ l v, eval_ok G ρ l v -> forallb fixok ρ -> consts_ok l -> fixok v) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs -> forallb fixok ρ -> forallb consts_ok ls ->
     forallb fixok vs) /\
  (forall f vs v, apply_ok G f vs v -> fixok f -> forallb fixok vs -> fixok v) /\
  (forall v w, force_ok G v w -> fixok v -> fixok w).
Proof.
apply: eval_ok_all_mut.
- by move=> ρ n v E H _; exact: nth_error_forallb E H.
- by move=> ρ ids b H /= Hb; rw H Hb.
- move=> ρ f args vf vs v _ IHa _ IHf _ IHp H /= /andP [Hf Ha].
  exact: IHp (IHf H Hf) (IHa H Ha).
- by move=> *.
- by move=> ρ tag args vs _ IHa H /= Ha; exact: IHa H Ha.
- move=> ρ ci pt sc brs tag b v _ IHsc Hnth _ IHb H /= /andP [/andP [/andP [_ Hsc] Hcs] _].
  exact: IHb H (nth_error_forallb Hnth Hcs).
- move=> ρ ci pt sc brs tag vs ids b v _ IHsc _ Hnth _ _ IHb H
    /= /andP [/andP [/andP [_ Hsc] _] Hbs].
  have /= Hvs := IHsc H Hsc.
  apply: IHb; first by rw forallb_rev_app H Hvs.
  exact: (nth_error_forallb Hnth Hbs).
- by move=> *.
- by move=> *.
- by move=> *.
- move=> ρ dom codom vd vc _ IHd _ IHc H /= /andP [Hd Hc].
  by rw (IHd H Hd) (IHc H Hc).
- move=> ρ na d b vd v _ IHd _ IHb H /= /andP [Hd Hb].
  have Hvd := IHd H Hd.
  by apply: IHb Hb; rw /= Hvd H.
- by move=> ρ c _ _; apply: fixok_sconst.
- move=> ρ init defs H Hd /=; apply/andP; split; last exact: Hd.
  by rw H; case: nth_error.
- by move=> ρ p c tag vs v _ IHc _ Hn H /= Hc; exact: nth_error_forallb Hn (IHc H Hc).
- by move=> *.
- by move=> ρ kn m b v Hg _ IHb _ _; exact: IHb isT (HG.1 _ _ _ Hg).
- by move=> *.
- by move=> *.
- by move=> ρ kn op args xs [i|[]|[]|[]|[]].
- by move=> *.
- move=> ρ init defs H Hd /=; apply/andP; split; last exact: Hd.
  by rw H; case: nth_error.
- move=> ρ ci pt sc brs ρc defs i args tag b v _ IHsc _ IHf Hnth _ IHb H
    /= /andP [/andP [/andP [_ Hsc] Hcs] _].
  exact: IHb H (nth_error_forallb Hnth Hcs).
- move=> ρ ci pt sc brs ρc defs i args tag vs ids b v _ IHsc _ IHf _ Hnth _ _ IHb H
    /= /andP [/andP [/andP [_ Hsc] _] Hbs].
  have /= Hvs := IHf (IHsc H Hsc).
  apply: IHb; first by rw forallb_rev_app H Hvs.
  exact: (nth_error_forallb Hnth Hbs).
- by move=> *.
- move=> ρ p c ρc defs i args tag vs v _ IHc _ IHf _ Hn H /= Hc.
  exact: nth_error_forallb Hn (IHf (IHc H Hc)).
- by move=> *.
- by move=> *.
- by move=> *.
- move=> ρ kn u m b vf u' v _ Hg _ IHf _ _ IHp _ _.
  by apply: IHp => //; apply: IHf => //; rw consts_ok_mkLlam; exact: HG.2 _ _ _ _ Hg.
- by move=> *.
- by move=> ρ args def vs vd _ IHa _ IHd H /= /andP [Ha Hd]; rw (IHa H Ha) (IHd H Hd).
- move=> ρ kn u op p args vs r _ IHa _ He H /= /andP [_ /andP [_ Ha]].
  exact: fixok_arr_eval (IHa H Ha) He.
- by move=> *.
- by move=> *.
- move=> ρ l ls v vs _ IHl _ IHls H /= /andP [Hl Hls].
  by rw (IHl H Hl) (IHls H Hls).
- move=> ρ n b vs v _ _ _ IHb /= /andP [H1 Hb] H2.
  by apply: IHb Hb; rw forallb_rev_app H1 H2.
- by move=> ρ n b vs _ _ /= /andP [H1 Hb] H2; rw forallb_rev_app H1 H2 Hb.
- move=> ρ n b vs1 vs2 v1 v _ _ _ _ IHb _ IHp /= /andP [H1 Hb]; rw forallb_app => /andP [H2 H3].
  apply: IHp H3; apply: IHb Hb.
  by rw forallb_rev_app H1 H2.
- by move=> *.
- move=> ρ defs i args vs d _ Hd Hle /= /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  by rw H1 forallb_app H2 H3 Hd Hcd andbT /=; apply/Nat.leb_le.
- by move=> *.
- move=> ρ defs i args vs d ids b vr v _ Hd Hb _ _ _ _ IHb
    /= /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  apply: IHb; last exact: consts_body _ _ _ _ _ Hcd Hd Hb.
  by rw forallb_rev_app forallb_app H2 H3 (fixok_fix_env _ _ H1 Hcd).
- move=> ρ defs i args vs d ids b vr _ Hd Hb _ _ _ /= /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  rw forallb_rev_app forallb_app H2 H3 (fixok_fix_env _ _ H1 Hcd).
  by rw (consts_body _ _ _ _ _ Hcd Hd Hb).
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v _ Hd Hb _ _ E _ _ _ IHb _ IHp
    /= /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  have : forallb fixok (vs1 ++ vs2) by rw -E forallb_app H2 H3.
  rw forallb_app => /andP [H4 H5]; apply: IHp H5.
  apply: IHb; last exact: consts_body _ _ _ _ _ Hcd Hd Hb.
  by rw forallb_rev_app H4 (fixok_fix_env _ _ H1 Hcd).
- move=> ρ defs i args vs ty bd ids b Hne Hd Hb Hle /= /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  rw H1 forallb_app H2 H3 Hd Hcd andbT /= (cofix_ar_decompose _ _ _ Hb).
  exact/Nat.leb_le.
- by [].
- move=> ρ defs i args ty bd ids b v w Hd Hb Hlen _ IHb _ IHf
    /= /andP [/andP [/andP [H1 H2] _] Hcd].
  apply: IHf; apply: IHb; first by rw forallb_rev_app H2 (fixok_cofix_env _ _ H1 Hcd).
  have /andP [_ Hbd] := nth_error_forallb Hd Hcd.
  exact: consts_decompose Hbd Hb.
Qed.

Lemma eval_ok_fixok (HG : consts_bodies G) :
  (forall ρ l v, eval_ok G ρ l v -> forallb fixok ρ -> consts_ok l -> fixok v) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs -> forallb fixok ρ -> forallb consts_ok ls ->
     forallb fixok vs) /\
  (forall f vs v, apply_ok G f vs v -> fixok f -> forallb fixok vs -> fixok v).
Proof. by have [? [? [? _]]] := eval_ok_fixok_all HG. Qed.

Lemma force_ok_fixok (HG : consts_bodies G) v w :
  force_ok G v w -> fixok v -> fixok w.
Proof. exact: (eval_ok_fixok_all HG).2.2.2. Qed.

End Consts.

(** ** [eval_ok] is [ConvLift.eval_ar] *)

Lemma eval_ok_ar_all4 G :
  (forall ρ l v, eval_ok G ρ l v -> eval_ar G ρ l v) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs -> eval_args_ar G ρ ls vs) /\
  (forall f vs v, apply_ok G f vs v -> apply_ar G f vs v) /\
  (forall v w, force_ok G v w -> force_ar G v w).
Proof.
apply: eval_ok_all_mut; intros;
  solve [econstructor; eauto | eapply ear_case_int; eauto
        | eapply ear_case_block; eauto | eapply ear_case_accu; eauto
        | eapply ear_proj; eauto
        | eapply aar_partial; eauto | eapply aar_over; eauto
        | eapply aar_fix_partial; eauto | eapply aar_fix_accu; eauto
        | eapply aar_fix_exact; eauto | eapply aar_fix_grab; eauto
        | eapply aar_fix_over; eauto
        | eapply ear_case_cofix_int; eauto | eapply ear_case_cofix_block; eauto
        | eapply ear_case_cofix_accu; eauto | eapply ear_proj_cofix; eauto
        | eapply ear_proj_cofix_accu; eauto | eapply far_cofix; eauto].
Qed.

Lemma eval_ok_ar_all G :
  (forall ρ l v, eval_ok G ρ l v -> eval_ar G ρ l v) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs -> eval_args_ar G ρ ls vs) /\
  (forall f vs v, apply_ok G f vs v -> apply_ar G f vs v).
Proof. by have [? [? [? _]]] := eval_ok_ar_all4 G. Qed.

Lemma force_ok_ar G v w : force_ok G v w -> force_ar G v w.
Proof. exact: (eval_ok_ar_all4 G).2.2.2. Qed.

(** ** Renaming keeps the shape of values *)

Lemma no_unfold_ren g v : no_unfold (ren_val g v) -> no_unfold v.
Proof. by case: v. Qed.

(** ** Typing of cofixpoints

    The type of a cofixpoint of the fragment is a sequence of products
    ending in an applied inductive type ([Translate.prod_ind], kept by
    [Otr.otr_cofix_defs]). Applied to arguments, such a cofixpoint has an
    applied inductive type only with exactly as many arguments as these
    products, and that type is coinductive; and its body, of that type, is
    a function of at most as many arguments ([lam_like]): the code of the
    body abstracts at most as many arguments ([cofix_ar]). *)
Section CofixTyping.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (HPT : prim_table_wf Σ).
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v):
    the typing below is the extended one ([typing_x]). *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

Lemma ind_cred_prod Γ ind u iargs na A B :
  Σ ;;; Γ ⊢ mkApps (tInd ind u) iargs ⇝ tProd na A B -> False.
Proof.
move=> Hcr; have [args' [E _ _]] := invert_red_mkApps_tInd (wfΣ := wfΣ) _ _ Hcr.
by destruct args' as [|x l _] using rev_ind => //; rw mkApps_app in E.
Qed.

(** A term whose type is [n] products ending in an applied inductive
    type, applied to the [n] variables of these products, is not a
    function. *)
Lemma lam_like_saturated_ind T : forall Δ k t,
  Σ ;;; Δ |-x t : T -> prod_ind T ->
  lam_like Σ k (mkApps (lift0 (prod_arity T) t) (rels (prod_arity T))) -> k = 0.
Proof.
have Hbase T0 Δ k t : lam_like Σ k t -> Σ ;;; Δ |-x t : T0 -> is_ind_app T0 -> k = 0.
{ case: k => [//|k] Hl Ht /is_ind_app_mkApps [i [u [args E]]]; subst T0.
  have [na [A [B [/redp_redx Hr]]]] := lam_like_type_prod Σ wfΣ HPT _ _ _ _ Hl Ht.
  have [args' [E _]] := rmb_invert_redx_mkApps_tInd MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hr.
  by destruct args' as [|x l _] using rev_ind => //; rw mkApps_app in E. }
elim: T => //=.
- move=> na A _ B IH Δ k t Ht Hp Hl.
  have [_ [s [Hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
  have [s1 [s2 [_ HB _]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hs.
  have Hwf := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT HB.
  have Hw : Σ ;;; Δ ,, vass na A |-x lift0 1 t : tProd na (lift0 1 A) (lift 1 1 B).
    exact: (rmb_weakening MB Σ (wfΣ := wfΣ) Δ [vass na A] t _ HPT Hwf Ht).
  have Hr : Σ ;;; Δ ,, vass na A |-x tRel 0 : lift0 1 A.
    exact: (@typeg_Rel _ cumulx Σ (Δ ,, vass na A) 0 (vass na A) Hwf erefl).
  have := type_App'_x (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ _ _ _ Hw Hr.
  rw /subst1 subst_rel0_lift_id => Ha.
  have E := mkApps_lift_rels_add t 1 (S (prod_arity B)) ltac:(lia).
  rw (_ : S (prod_arity B) - 1 = prod_arity B) in E; first lia.
  apply: (IH _ _ _ Ha Hp).
  suff -> : mkApps (lift0 (prod_arity B) (tApp (lift0 1 t) (tRel 0))) (rels (prod_arity B)) =
            mkApps (lift0 (S (prod_arity B)) t) (rels (S (prod_arity B))) by exact: Hl.
  exact: E.
- move=> f _ a _ Δ k t Ht Hp; rw lift0_id => Hl.
  exact: (Hbase (tApp f a) _ _ _ Hl Ht Hp).
- move=> ind u Δ k t Ht _; rw lift0_id => Hl.
  exact: (Hbase (tInd ind u) _ _ _ Hl Ht erefl).
Qed.

Lemma cofix_ar_mkLlam ns x : cofix_ar (mkLlam ns x) = #|ns| + cofix_ar x.
Proof. by case: ns => [|a ns] //; case: x => *; rw /cofix_ar /= ?length_app; lia. Qed.

(** Cofixpoints: the typing spine of the declared type, and the typing of
    the body. *)
Lemma cofix_spine Γ mfix i d ts T :
  nth_error mfix i = Some d ->
  Σ ;;; Γ |-x mkApps (tCoFix mfix i) ts : T ->
  [× wf_cofixpoint Σ mfix, isType_x Σ Γ (dtype d), typing_spine_x Σ Γ (dtype d) ts T &
     Σ ;;; Γ ,,, fix_context mfix |-x dbody d : lift0 #|fix_context mfix| (dtype d)].
Proof.
move=> Hn Ht.
have [A [HF hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [decl [Hg Hn' Hty Hbo Hwf Hc]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF.
move: Hn'; rw Hn => -[E]; subst decl.
have HF' : Σ ;;; Γ |-x tCoFix mfix i : dtype d.
{ apply: (@typeg_CoFix _ cumulx) => //; exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT HF). }
have HT := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT HF'.
split => //; first exact: (rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT hsp HT Hc).
exact: (All_nth_error _ _ _ _ _ Hbo Hn).1.
Qed.

Lemma cofix_wt_nth Γ mfix i ts :
  welltyped_x Σ Γ (mkApps (tCoFix mfix i) ts) -> nth_error mfix i <> None.
Proof.
move=> /(welltyped_mkApps_inv _ wfΣ _ HPT) [[T /(rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT)
  [decl [_ Hn _ _ _ _]]] _].
by rw Hn.
Qed.

(** A cofixpoint is applied to at most as many arguments as its type has
    products ([Conv.cofix_args_le]); it has an applied inductive type only
    with exactly as many, and that type is coinductive. *)
Lemma cofix_ind_arity Γ mfix i d ts ind u iargs :
  nth_error mfix i = Some d -> prod_ind (dtype d) ->
  Σ ;;; Γ |-x mkApps (tCoFix mfix i) ts : mkApps (tInd ind u) iargs ->
  #|ts| = prod_arity (dtype d) /\
  check_recursivity_kind (lookup_env Σ) (inductive_mind ind) CoFinite.
Proof.
move=> Hn Hp Ht; have [Hwf HT hsp _] := cofix_spine _ _ _ _ _ _ Hn Ht.
have [Δ [ind0 [u0 [args0 [E Hca]]]]] := prod_ind_split _ Hp.
have Hle := cofix_args_le Σ wfΣ HPT (MB := MB) _ _ _ _ _ _ Hn Hp Ht.
have Hlen : #|ts| = prod_arity (dtype d).
{ case: (le_lt_dec (prod_arity (dtype d)) #|ts|) => [|Hlt]; first lia.
  move: hsp; rw E => hsp.
  have [na [A [B Hr]]] := typing_spine_partial_prod Σ wfΣ (prim_env HPT) _ _ _ _ _ hsp ltac:(lia).
  have [args' [E' _]] := rmb_invert_redx_mkApps_tInd MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hr.
  by destruct args' as [|x l _] using rev_ind => //; rw mkApps_app in E'. }
split => //.
exact: (rmb_wf_cofixpoint_spine MB Σ (wfΣ := wfΣ) Γ ind u mfix i d ts iargs HPT Hwf Hn HT hsp).
Qed.

Lemma finite_cofinite ind :
  check_recursivity_kind (lookup_env Σ) ind Finite ->
  check_recursivity_kind (lookup_env Σ) ind CoFinite -> False.
Proof.
by rw /check_recursivity_kind; case: lookup_env => [[?|mib]|] //; case: (ind_finite mib).
Qed.

(** Code that abstracts [cofix_ar] arguments is code for a function of at
    least as many. *)
Lemma otr_cofix_ar t bd : otr Σ t bd -> lam_like Σ (cofix_ar bd) t.
Proof. by case: bd => *; first [apply: otr_Llam_like; eassumption | exact: ll_zero]. Qed.

(** A cofixpoint value applied to arguments, when the application is well
    typed: the cofixpoint is in its block, and the code of its body
    abstracts at least as many arguments as the value and the application
    have (the code abstracts the products of the type,
    [Otr.cofix_body_code]; typing excludes more arguments). When the
    application has an applied inductive type, the code abstracts exactly
    as many (its body, applied to the variables of these products, is not
    a function), and the type is coinductive. *)
Lemma cofix_value_facts Γ ρ defs i args t ts :
  denote Σ (Vcofix ρ defs i args) t -> welltyped_x Σ Γ (mkApps t ts) ->
  exists ty bd, nth_error defs i = Some (ty, bd) /\ #|args| + #|ts| <= cofix_ar bd /\
    forall ind u iargs, Σ ;;; Γ |-x mkApps t ts : mkApps (tInd ind u) iargs ->
      cofix_ar bd = #|args| + #|ts| /\
      check_recursivity_kind (lookup_env Σ) (inductive_mind ind) CoFinite.
Proof.
move=> /denote_cofix_inv [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [_ ->]]]]]]]].
rw -mkApps_app inst_term_cofix /=.
set M := inst_mfix ι mfix.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|M| + 0))) M => Hwt.
have [dd Hdd] : exists dd, nth_error mfix i = Some dd.
{ have := cofix_wt_nth _ _ _ _ Hwt; rw /mfix' nth_error_map.
  case E: (nth_error mfix i) => [dd|]; first by exists dd.
  by have -> : nth_error M i = None by apply/nth_error_None; rw length_inst_mfix; apply/nth_error_None. }
have [dd' [HdM [_ [Ety Ebo]]]] := nth_error_inst_mfix ι _ _ _ Hdd.
have [[ty bd] [Hnd [Hty [Hbd /andP [Hpi _]]]]] := Forall2_nth_error_Some _ _ Hdefs Hdd.
have [ns [x [Ebd [Hns Hx]]]] := Hbd.
have Ear : cofix_ar bd = #|ns| + cofix_ar x by move: Ebd => /= ->; exact: cofix_ar_mkLlam.
have Hn' : nth_error mfix' i = Some (map_def (subst σ0 0) (subst σ0 (#|M| + 0)) dd').
  by rw nth_error_map HdM.
have Hpi' : prod_ind (dtype (map_def (subst σ0 0) (subst σ0 (#|M| + 0)) dd')).
  by rw /= Ety; apply: prod_ind_subst; rw prod_ind_inst_term.
have Har : prod_arity (dtype (map_def (subst σ0 0) (subst σ0 (#|M| + 0)) dd')) = #|ns|.
  by rw /= Ety Hns prod_arity_subst ?prod_ind_inst_term // prod_arity_inst_term.
exists ty, bd; split => //; split.
- case: Hwt => T HT; have := cofix_args_le Σ wfΣ HPT (MB := MB) _ _ _ _ _ _ Hn' Hpi' HT.
  by rw Har length_app -(Forall2_length Hargs) Ear; lia.
- move=> ind u iargs HT.
  have [Hlen Hco] := cofix_ind_arity _ _ _ _ _ _ _ _ Hn' Hpi' HT.
  split => //.
  have [_ _ _ Hbody] := cofix_spine _ _ _ _ _ _ Hn' HT.
  have Hl := lam_like_subst _ σ0 (#|M| + 0 + #|ns|) _ _
    (lam_like_inst_term _ ι _ _ (otr_cofix_ar _ _ Hx)).
  have H0 : cofix_ar x = 0.
  { apply: (lam_like_saturated_ind _ _ _ _ Hbody); first by rw prod_ind_lift.
    rw prod_arity_lift Har /=.
    move: Hl; rw inst_term_mkApps inst_term_lift inst_term_rels -Ebo.
    rw subst_mkApps subst_rels_ge; first lia.
    by rw -commut_lift_subst_rec; first lia. }
  by move: Hlen; rw Har length_app -(Forall2_length Hargs) Ear H0; lia.
Qed.

End CofixTyping.

(** ** An integer literal is not a function

    The type of [tInt i] is the primitive type [int], an axiom
    ([primitive_invariants]: a constant without body) that no rule
    rewrites (the rules rewrite applications of the operations to
    literals, [PrimRed.prim_step]): it reduces to nothing else, in
    particular not to a product. So an integer literal applied to
    arguments is not well typed (the case of an immediate that denotes a
    literal in [wap_notfun]). *)

Section IntApp.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (HPT : prim_table_wf Σ).
Context {MB : rew_meta prim_rules}.

Lemma int_app_typed_false Γ i a ts T :
  Σ ;;; Γ |-x mkApps (tInt i) (a :: ts) : T -> False.
Proof.
move=> Ht.
have [A [HP hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [na [B [C Hc]]] := spine_cons_inv Σ _ _ _ _ _ hsp.
have [prim_ty [cdecl [_ _ Hdecl Hinv _ Hcum]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT HP.
have Hc2 := rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HP Hcum Hc.
have [na' [A' [B' [Hr _ _ _]]]] := rmb_Prod_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hc2.
move: Hr; rw prim_type_equation_1 => Hr.
have [_ Hb _] := Hinv.
by have := VmInv.redx_axiom Σ wfΣ _ _ _ _ Hdecl Hb Hr.
Qed.

End IntApp.

(** ** Going wrong, by induction *)

Scheme wrong_mut := Induction for wrong Sort Prop
  with wrong_args_mut := Induction for wrong_args Sort Prop
  with wrong_apply_mut := Induction for wrong_apply Sort Prop
  with wrong_force_mut := Induction for wrong_force Sort Prop.
Combined Scheme wrong_all_mut from wrong_mut, wrong_args_mut, wrong_apply_mut, wrong_force_mut.

Section NotWrong.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (HPT : prim_table_wf Σ) (Γ : context)
  (g : nat -> nat).
(** The table of compiled bodies of [Σ]: its bodies are code for the
    bodies of the constants ([ccode_sound]) and name only constants that
    evaluate ([Hccons]). *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Context (Hcc : ccode_sound Σ) (Hmk : masks_ok Σ)
  (Hccons : consts_bodies (ccode Σ)).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation eval_args_ok := (eval_args_ok (ccode Σ)).
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation force_ok := (force_ok (ccode Σ)).
Local Abbreviation wrong := (wrong (ccode Σ)).
Local Abbreviation wrong_args := (wrong_args (ccode Σ)).
Local Abbreviation wrong_apply := (wrong_apply (ccode Σ)).
Local Abbreviation wrong_force := (wrong_force (ccode Σ)).
Local Abbreviation fixok := (fixok (ccode Σ)).
Local Abbreviation consts_ok := (consts_ok (ccode Σ)).
Local Abbreviation closedK := (closedK (ccode Σ)).
Local Abbreviation denote := (denote Σ).
Local Abbreviation otr := (otr Σ).
Local Abbreviation wt := (welltyped_x Σ Γ).
Local Abbreviation Rv := (ren_val g).
(** Short names for the facts on [⇝p*] and typing. *)
Local Abbreviation sredp := (@Denote.sred_wtp _ _ Σ wfΣ Γ HPT SR).
Local Abbreviation wtr := (@Denote.wt_redp_sq _ _ Σ wfΣ Γ HPT SR _ _).
Local Abbreviation r1p := (@sq_red1p _ Σ Γ _ _).
Local Abbreviation rrefl := (sq_redp_refl Σ Γ _).
Local Abbreviation rrefls := (Forall2_sq_redp_refl Σ Γ _).
Local Abbreviation rcase := (redp_case_c_sq Σ Γ _ _ _ _ _).
Local Abbreviation rproj := (redp_proj_c_sq Σ Γ _ _ _).
Local Abbreviation rapps := (redp_mkApps_sq Σ Γ _ _ _ _).
Local Abbreviation rappf l := (@redp_mkApps_f_sq _ Σ Γ l _ _).

Lemma forallb_closedK k ls :
  forallb (closedK k) ls = forallb (closedL k) ls && forallb consts_ok ls.
Proof. by elim: ls => //= l ls ->; rw closedK_spec; bcase. Qed.

(** What a successful sub-evaluation gives, in any instance
    ([inst_env], [Denote.eval_sound_inst_all]): soundness, and the
    invariants of its value; and the same for the arguments of a masked
    application (Denote.v). *)
Lemma ok_facts_gen ρ l v ι t σ :
  eval_ok ρ l v -> otr t l -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) -> forallb codeok ρ -> closedK #|ρ| l -> forallb fixok ρ ->
  (exists t', ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t) ⇝p* t' ∥ /\ denote (Rv v) t') /\
  codeok v /\ fixok v.
Proof.
move=> He Ht Hρ Hcl Hwt Hc Hk Hf.
split; first exact: (eval_sound_inst_all Σ wfΣ Γ Hcc Hmk HPT).1 _ _ _
  (eval_ren g _ _ _ ((eval_ok_eval (ccode Σ)).1 _ _ _ He)) _ _ _ Ht Hρ Hcl Hwt.
split; first exact: eval_codeok _ _ _ (ccode_closed Σ wfΣ Hcc) ((eval_ok_ar_all _).1 _ _ _ He) Hc
  (closedK_closedL _ _ _ Hk).
exact: (eval_ok_fixok _ Hccons).1 _ _ _ He Hf (closedK_consts _ _ _ Hk).
Qed.

Lemma ok_margs_facts_gen ρ ls vs ι ts σ m :
  eval_args_ok ρ ls vs -> margs Σ m ts ls -> inst_env Σ (map Rv ρ) σ ι ->
  (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
  forallb codeok ρ -> forallb (closedK #|ρ|) ls -> forallb fixok ρ ->
  (exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0 ∘ inst_term ι) ts) ts' /\
     dargs Σ D (map Rv vs) ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  forallb codeok vs /\ forallb fixok vs.
Proof.
move=> He Ht Hρ Hcl Hwt Hc; rw forallb_closedK => /andP [Hk Hks] Hf.
split; first exact: (eval_sound_inst_all Σ wfΣ Γ Hcc Hmk HPT).2.1 _ _ _
  ((eval_ren_all g).2.1 _ _ _ ((eval_ok_eval (ccode Σ)).2.1 _ _ _ He)) _ _ _ _ Ht Hρ Hcl Hwt.
split; first exact: (eval_codeok_all (ccode_closed Σ wfΣ Hcc)).2.1 _ _ _
  ((eval_ok_ar_all _).2.1 _ _ _ He) Hc Hk.
exact: (eval_ok_fixok _ Hccons).2.1 _ _ _ He Hf Hks.
Qed.

(** From the arguments of an application, with no dummy. *)
Lemma dargs_nodead_ren (D : nat -> bool) f vs ts :
  dargs Σ D (map Rv vs) ts -> (forall i, D i -> vdead f i) ->
  (forall ρ n b, f <> Vclos ρ n b) -> Forall2 denote (map Rv vs) ts.
Proof.
move=> Hd HD Hf; apply: dargs_nodead Hd _ => i _; case ED: (D i) => //.
by move: (HD _ ED); case: (f) Hf => // ρ n b /(_ ρ n b).
Qed.

(** An applied inductive type only reduces to applied inductive types. *)
Lemma ind_red_prod a ind u iargs na A B :
  Σ ;;; Γ |-x a : mkApps (tInd ind u) iargs ->
  ∥ Σ ;;; Γ |- mkApps (tInd ind u) iargs ⇝p* tProd na A B ∥ -> False.
Proof.
move=> _ [/redp_redx Hr].
have [args' [E _]] := rmb_invert_redx_mkApps_tInd MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hr.
by destruct args' as [|x l _] using rev_ind => //; rw mkApps_app in E.
Qed.

Lemma fix_wt_nth mfix i ts : wt (mkApps (tFix mfix i) ts) -> nth_error mfix i <> None.
Proof.
move=> /(welltyped_mkApps_inv _ wfΣ _ HPT) [[T /(rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT)
  [decl [_ Hn _ _ _ _]]] _].
by rw Hn.
Qed.

(** A closure, a product or a partial application of a fixpoint does not
    have an applied inductive type. (A cofixpoint applied to all its
    arguments has one, a coinductive type: [not_ind_rarg].) *)
(** An array is not a function. *)
(* lot E *)
Lemma array_app_typed_false es d t ts T :
  denote (Varr es d) t -> Σ ;;; Γ |-x mkApps t ts : T -> 0 < #|ts| -> False.
Proof using wfΣ HPT MB.
move=> /denote_Varr_inv [u [ty [td [tl [-> _]]]]]; case: ts => [|a ts] Ht /= Hlt; first lia.
have [A [HP hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [na [B [C Hc]]] := spine_cons_inv Σ _ _ _ _ _ hsp.
have [karr [cdecl [_ Hpc Hd Hinv _ Hcum]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT HP.
have Hc2 := rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HP Hcum Hc.
have [na' [A' [B' [Hr _ _ _]]]] := rmb_Prod_r_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hc2.
have Hnb : RewCommute.no_body Σ karr.
  by move=> cb hcb; rw -(declared_constant_uniq _ _ _ _ _ Hd hcb); case: Hinv.
have r1 : Σ ;;; Γ |- mkApps (tConst karr [u]) [ty] ⇝x* tProd na' A' B' by exact: Hr.
have [args' [Ev _]] := RewMetaRed.invert_redx_axiom prim_rules_ok Σ Γ karr [u] [ty] _ HPT Hnb
    (fun ui' args' u' h => prim_type_no_rule Σ HPT karr cdecl primArray ui' args' u' Hd Hinv h) r1.
by case: args' Ev => [|x l] //= /(f_equal isApp); rw isApp_mkApps.
Qed.

(** An array has no inductive type. *)
(* lot E *)
Lemma not_ind_array es d a ind u iargs :
  denote (Varr es d) a -> Σ ;;; Γ |-x a : mkApps (tInd ind u) iargs -> False.
Proof using wfΣ HPT MB.
move=> /denote_Varr_inv [u0 [ty [td [tl [-> _]]]]] HP.
have [karr [cdecl [_ Hpc Hd Hinv _ Hcum]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT HP.
have Hnb : RewCommute.no_body Σ karr.
  by move=> cb hcb; rw -(declared_constant_uniq _ _ _ _ _ Hd hcb); case: Hinv.
have [v [v' [r r' Hcmp]]] := rmb_ws_red MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hcum.
have r1 : Σ ;;; Γ |- mkApps (tConst karr [u0]) [ty] ⇝x* v by exact: r.
have [args' [Ev _]] := RewMetaRed.invert_redx_axiom prim_rules_ok Σ Γ karr [u0] [ty] _ HPT Hnb
    (fun ui' args' u' h => prim_type_no_rule Σ HPT karr cdecl primArray ui' args' u' Hd Hinv h) r1.
have [args'' [Ev' _]] := rmb_invert_redx_mkApps_tInd MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT r'.
subst v v'.
have [u1 [l1 [[h1 _] Ev'']]] := PCUICEquality.eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ Hcmp.
inversion h1; subst.
by have := f_equal decompose_app Ev''; rw !decompose_app_mkApps.
Qed.

Lemma not_ind_value_gen v a ind u iargs :
  denote v a -> fixok v -> no_unfold v -> is_cofix v = false ->
  Σ ;;; Γ |-x a : mkApps (tInd ind u) iargs -> False.
Proof.
case: v => [ρ n b|tag|tag vs|at0 vs|ρ defs i args|ρ defs i args|?|? ?] Hd Hf Hn Hco Ha //.
- have Hc : clos_term Σ a by exists ρ, n, b.
  have [na [A [B Hr]]] := clos_prod_of_wf Σ wfΣ HPT Γ a _ Hc Ha.
  exact: (ind_red_prod _ _ _ _ _ _ _ Ha Hr).
- move: Hn; rw /no_unfold /= => /Nat.ltb_ge Htag.
  inversion Hd as [| | ind' c u' pars vs' ts mib oib cdecl tag' Hi Hp Ha' Hpos Hvs | | | | | | | | | | | | |];
    subst; try by have := ctor_tag_pos Σ _ _ _ _ _ _ Hi ltac:(lia); lia.
  all: have [s1 [s2 [_ _ Hs]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Ha.
  all: exact: (rmb_sort_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hs).
- have [ι [σ [mfix [ts [Hρ [Hdefs [Hargs [_ E]]]]]]]] := denote_fix_inv _ _ _ _ _ _ Hd; subst a.
  move: Ha; rw inst_term_fix /= => Ha.
  set M := inst_mfix ι mfix in Ha.
  case Hnth: (nth_error defs i) Hf => [d|]; rw /= Hnth.
  + move=> /andP [/andP [_ /Nat.leb_le Hle] _].
    have [dd [Hdd [Hrarg _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hnth Hdefs.
    have [dd' [HdM [Hr' _]]] := nth_error_inst_mfix ι _ _ _ Hdd.
    have Hn' : nth_error (map (map_def (subst σ 0) (subst σ (#|M| + 0))) M) i =
               Some (map_def (subst σ 0) (subst σ (#|M| + 0)) dd') by rw nth_error_map HdM.
    have Hle' : #|ts| <= rarg (map_def (subst σ 0) (subst σ (#|M| + 0)) dd').
      by rw /= Hr' Hrarg -(Forall2_length Hargs).
    have [na [A [B [Hr]]]] := fix_partial_type_prod Σ wfΣ (prim_env HPT) Γ _ _ _ _ _ Hn' Hle' Ha.
    exact: (ind_red_prod _ _ _ _ _ _ _ Ha (sq (redx_redp _ _ _ _ Hr))).
  + move=> _; apply: (fix_wt_nth _ _ _ (iswelltyped_x Ha)); rw nth_error_map.
    have -> : nth_error M i = None.
      by apply/nth_error_None; rw length_inst_mfix (Forall2_length Hdefs); apply/nth_error_None.
    done.
- by inversion Hd.
- exact: not_ind_array Hd Ha.
Qed.

Lemma not_ind_value v a ind u iargs :
  denote v a -> fixok v -> no_unfold v -> is_cofix v = false ->
  Σ ;;; Γ |-x a : mkApps (tInd ind u) iargs -> False.
Proof. exact: not_ind_value_gen. Qed.

(** The same for the recursive argument of a fixpoint, whose type is
    inductive ([Finite]): not a cofixpoint either, whose applied inductive
    types are coinductive. *)
Lemma not_ind_rarg v a ind u iargs :
  denote v a -> fixok v -> no_unfold v -> Σ ;;; Γ |-x a : mkApps (tInd ind u) iargs ->
  check_recursivity_kind (lookup_env Σ) (inductive_mind ind) Finite -> False.
Proof.
move=> Hd Hf Hn Ha Hfin; case E: (is_cofix v); last exact: not_ind_value Hd Hf Hn E Ha.
case: v E Hd {Hf Hn} => // ρ defs i args _ Hd.
have [ty [bd [_ [_ H]]]] := cofix_value_facts Σ wfΣ HPT Γ _ _ _ _ _ [] Hd (iswelltyped_x Ha).
have [_ Hco] := H _ _ _ Ha.
exact: finite_cofinite Hfin Hco.
Qed.

(** A cofixpoint value with an applied inductive type (a matched or a
    projected one) has exactly the arguments the code of its body
    abstracts. *)
Lemma cofix_forced_arity ρ defs i args t ind u iargs ty bd ids b :
  denote (Rv (Vcofix ρ defs i args)) t ->
  Σ ;;; Γ |-x t : mkApps (tInd ind u) iargs ->
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|args| = #|ids|.
Proof.
move=> Hd HT Hn Hb.
have [ty' [bd' [Hn' [_ H]]]] := cofix_value_facts Σ wfΣ HPT Γ _ _ _ _ _ [] Hd (iswelltyped_x HT).
have [E _] := H _ _ _ HT.
move: Hn' E; rw Hn => -[_ <-]; rw length_map (cofix_ar_decompose _ _ _ Hb) /=; lia.
Qed.

(** The application of a cofixpoint value to arguments, when it denotes a
    well-typed application, is not stuck ([Eval.apply_cofix]): the
    cofixpoint is in its block, and the code of its body abstracts at
    least as many arguments. *)
Lemma cofix_apply_ok ρ defs i args vs t ts :
  denote (Rv (Vcofix ρ defs i args)) t -> #|vs| = #|ts| -> wt (mkApps t ts) ->
  exists ty bd ids b, nth_error defs i = Some (ty, bd) /\ decompose_Llam bd = (ids, b) /\
    #|args ++ vs| <= #|ids|.
Proof.
move=> Hd Hl Hwt.
have [ty [bd [Hn [Hle _]]]] := cofix_value_facts Σ wfΣ HPT Γ _ _ _ _ _ _ Hd Hwt.
exists ty, bd, (decompose_Llam bd).1, (decompose_Llam bd).2; split => //.
split; first by case: decompose_Llam.
by move: Hle; rw length_map length_app Hl.
Qed.

(** The scrutinee of a well-typed match has an applied inductive type. *)
Lemma case_scrut_ind ci p c brs :
  wt (tCase ci p c brs) -> exists u iargs, ∥ Σ ;;; Γ |-x c : mkApps (tInd (ci_ind ci) u) iargs ∥.
Proof.
move=> [T /(rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT) [mdecl [idecl [isdecl [indices [d _]]]]]].
case: d => *.
match goal with H : _ ;;; _ |-x c : mkApps (tInd _ ?u) ?l |- _ => by exists u, l; constructor end.
Qed.

(** A well-typed match on a value has a branch for it. *)
Lemma case_nomatch_false ci p tc brs0 tbrs mib oib cs bs lbs v :
  lookup_inductive Σ (ci_ind ci) = Some (mib, oib) ->
  lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs) ->
  wt (tCase ci p tc brs0) -> denote (Rv v) tc -> fixok v ->
  no_branch (mk_lam_branches cs bs) v -> False.
Proof.
move=> Ei Ebr Hwc Hdc Hf Hnb.
have [u [iargs [Hsc]]] := case_scrut_ind _ _ _ _ Hwc.
have Hscrut w : w = v -> no_unfold w -> is_cofix w = false -> False.
{ move=> -> Hu Hco; refine (not_ind_value (Rv v) tc _ _ _ Hdc _ _ _ Hsc).
  - by rw fixok_ren.
  - by case: (v) Hu.
  - by rw is_cofix_ren. }
case: v Hdc Hf Hnb Hscrut => [ρ n b|tag|tag vs|a vs|ρ defs i args|ρ defs i args|?|? ?] /= Hdc Hf Hnb Hscrut //;
  try by apply: (Hscrut _ erefl).
- inversion Hdc as [| ind c u' pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | | |]; subst; last first.
    by case: (welltyped_case_not_int _ wfΣ _ HPT _ _ _ _ Hwc).
  pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
  have Eit := ctor_info_int_tag Σ _ _ _ _ _ _ Hi.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [_ [_ [Hcs _]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
  by move: Hnb; rw /= Eit Htag Hcs.
- case: (Nat.eqb_spec tag 0) => [E|Htag0]; first by apply: (Hscrut _ erefl) => //; rw /no_unfold /= E.
  inversion Hdc as [| | ind c u' pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
    try by lia.
  pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [_ [_ [Hbs [_ Hlen]]]]]] :=
    branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
  move: Hnb; rw /= Htag Hbs => -[|]; first lia.
  by rw List.length_rev length_map Hlen Ha length_map.
Qed.

(** The environment of the bodies of a block of fixpoints. *)
Lemma fix_env_facts ρ defs i args d ids b :
  codeok (Vfix ρ defs i args) -> forallb fixok ρ -> consts_defs (ccode Σ) defs ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  forallb codeok (fix_env ρ defs) /\ forallb fixok (fix_env ρ defs) /\
  closedK (#|ids| + #|fix_env ρ defs|) b.
Proof.
move=> Hc Hf Hcd Hnth Hb; have /andP [H1 H2] := codeok_fix_clos _ _ _ _ _ _ _ Hc Hnth Hb.
split => //; split; first exact: fixok_fix_env.
exact: closedK_intro _ _ _ H2 (consts_body _ _ _ _ _ _ Hcd Hnth Hb).
Qed.

(** Unfolding a fixpoint ([Denote.fix_unfold_red]) on renamed values. *)
Lemma fix_unfold_facts_gen ρ defs i args vs d ids b vr t ts :
  denote (Rv (Vfix ρ defs i args)) t -> Forall2 denote (map Rv vs) ts -> wt (mkApps t ts) ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
  exists ι σ' t0 ts',
    ∥ Σ ;;; Γ |- mkApps t ts ⇝* mkApps (subst σ' 0 (inst_term ι t0)) ts' ∥ /\
    inst_env Σ (map Rv (fix_env ρ defs)) σ' ι /\ (ι = None \/ closedn #|σ'| t0) /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\ Forall2 denote (map Rv (args ++ vs)) ts'.
Proof.
move=> /= Hden Hvs Hwt Hd Hb Hnth Hc.
have Hnth' : nth_error (map Rv args ++ map Rv vs) (lf_rarg d) = Some (Rv vr).
  by rw -map_app nth_error_map Hnth.
have Hc' : is_ctor_value (Rv vr) by rw is_ctor_value_ren.
have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [_ [Hb' Hall]]]]]]]]] :=
  fix_unfold_red_gen Σ wfΣ Γ HPT _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hb Hnth' Hc'.
by exists ι, σ', t0, ts'; rw map_ren_fix_env map_app.
Qed.

(** The environment of the body of a cofixpoint, extended with its
    arguments. *)
Lemma cofix_env_facts ρ defs i args ty bd ids b :
  codeok (Vcofix ρ defs i args) -> fixok (Vcofix ρ defs i args) ->
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  [/\ forallb codeok (List.rev args ++ cofix_env ρ defs),
      forallb fixok (List.rev args ++ cofix_env ρ defs) &
      closedK (#|ids| + #|cofix_env ρ defs|) b].
Proof.
move=> Hc /= /andP [/andP [/andP [Hfρ Hfa] _] Hcd] Hnth Hb.
have /andP [H1 H2] := codeok_cofix_clos _ _ _ _ _ _ _ _ Hc Hnth Hb.
have Hca : forallb codeok args by move: Hc => /= /andP [_ ->].
split.
- by rw forallb_rev_app Hca H1.
- by rw forallb_rev_app Hfa (fixok_cofix_env _ _ _ Hfρ Hcd).
- apply: closedK_intro H2 _; have /andP [_ Hbd] := nth_error_forallb Hnth Hcd.
  exact: consts_decompose _ _ _ _ Hbd Hb.
Qed.

(** What a successful forcing gives: soundness under a match and under a
    projection ([Denote.eval_sound_all]), and the invariants of the forced
    value. *)
Lemma force_facts v0 v t :
  force_ok v0 v -> denote (Rv v0) t -> codeok v0 -> fixok v0 ->
  [/\ forall ci p brs, wt (tCase ci p t brs) ->
        exists t', ∥ Σ ;;; Γ |- tCase ci p t brs ⇝p* tCase ci p t' brs ∥ /\ denote (Rv v) t',
      forall p, wt (tProj p t) ->
        exists t', ∥ Σ ;;; Γ |- tProj p t ⇝p* tProj p t' ∥ /\ denote (Rv v) t',
      codeok v & fixok v].
Proof.
move=> Hf Hd Hc Hfx.
have Hfr := force_ren g _ _ (force_ok_force _ _ _ Hf).
have [H1 H2] := (eval_sound_all Σ wfΣ Γ Hcc Hmk HPT).2.2.2 _ _ Hfr _ Hd.
split => //.
- exact: force_codeok _ _ (ccode_closed Σ wfΣ Hcc) (force_ok_ar _ _ _ Hf) Hc.
- exact: force_ok_fixok _ Hccons _ _ Hf Hfx.
Qed.

Lemma case_force_facts ci p tc0 brs v0 v :
  wt (tCase ci p tc0 brs) -> denote (Rv v0) tc0 -> codeok v0 -> fixok v0 -> force_ok v0 v ->
  exists tc, [/\ wt (tCase ci p tc brs), denote (Rv v) tc, codeok v & fixok v].
Proof.
move=> Hwt Hd Hc Hf Hfo; have [H _ Hcv Hfv] := force_facts _ _ _ Hfo Hd Hc Hf.
have [tc [Hr Hdc]] := H _ _ _ Hwt.
case: Hr => Hr; by exists tc; split => //; exact: (redp_welltyped_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ Hr Hwt).
Qed.

Lemma proj_force_facts p tc0 v0 v :
  wt (tProj p tc0) -> denote (Rv v0) tc0 -> codeok v0 -> fixok v0 -> force_ok v0 v ->
  exists tc, [/\ wt (tProj p tc), denote (Rv v) tc, codeok v & fixok v].
Proof.
move=> Hwt Hd Hc Hf Hfo; have [_ H Hcv Hfv] := force_facts _ _ _ Hfo Hd Hc Hf.
have [tc [Hr Hdc]] := H _ Hwt.
case: Hr => Hr; by exists tc; split => //; exact: (redp_welltyped_x (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ Hr Hwt).
Qed.

(** A well-typed projection of a value has its field: the value is a
    block of the record's constructor ([welltyped_proj_ctor]), or an
    accumulator; a closure, a product or a fixpoint has no record type. *)
Lemma proj_nofield_false p tc v :
  wt (tProj p tc) -> denote (Rv v) tc -> fixok v -> no_field (proj_arg p) v -> False.
Proof.
move=> Hwt Hd Hf Hnf.
have [u [iargs [Hsc]]] : exists u iargs, ∥ Σ ;;; Γ |-x tc : mkApps (tInd (proj_ind p) u) iargs ∥.
{ move: (Hwt) => [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [args [_ Hc _ _]]]]]]]].
  by exists u, args; constructor. }
have Hni : no_unfold v -> is_cofix v = false -> False.
  by move=> Hu Hco; refine (not_ind_value (Rv v) tc _ _ _ Hd _ _ _ Hsc);
    [rw fixok_ren|case: (v) Hu|rw is_cofix_ren].
case: v Hd Hf Hnf Hni => [ρ n b|tag|tag vs|a vs|ρ defs i args|ρ defs i args|?|? ?] Hd Hf Hnf Hni //;
  try by apply: Hni.
- move: Hd => /= Hd.
  inversion Hd as [| ind c u' pars mib oib cdecl ? Hi Hp Ha | | | | | | | | | | | | | |]; subst; last first.
    by case: (welltyped_proj_not_int _ wfΣ _ HPT _ _ Hwt).
  have [_ [_ [_ Hlt]]] := welltyped_proj_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ _ Hwt Hi.1; lia.
- case: (Nat.eqb_spec tag 0) => [E|Htag0]; first by subst; apply: Hni.
  move: Hd => /= Hd.
  inversion Hd as [| | ind c u' pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
    try by lia.
  have [_ [Ec [_ Hlt]]] := welltyped_proj_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ _ Hwt Hi.1.
  have Ht : tag <= 1 by rw Hi.2 Ec /ctor_tag /=; case: Nat.eqb => /=; lia.
  move: Hnf => /= [|/nth_error_None]; first by rw /Bytegen.last_non_constant_constructor_tag; lia.
  move: Ha; rw length_map; lia.
Qed.

(** A bare slot denotes its (renamed) variable. *)
Lemma slot_denote sl v a : slot sl v -> denote (Rv v) a -> exists n, sl n /\ a = tRel (g n).
Proof.
move=> [n [-> Hn]] /= Hd; exists n; split => //.
inversion Hd; subst.
match goal with H : Forall2 _ [] _ |- _ => inversion H; subst end.
match goal with H : denote_atom _ _ _ |- _ => inversion H; subst end.
done.
Qed.

(** Forcing a cofixpoint with as many arguments as its body abstracts,
    under a match or a projection ([Denote.cofix_unfold], [red_cofix_case],
    [red_cofix_proj]): the term [t0] the code of the body stands for, in the
    environment of the body; its instance is well typed, and the match (the
    projection) of its reducts too. *)
Lemma cofix_force_step_gen ρ defs i args ty bd ids b t :
  denote (Rv (Vcofix ρ defs i args)) t ->
  codeok (Vcofix ρ defs i args) -> fixok (Vcofix ρ defs i args) ->
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|args| = #|ids| ->
  exists ι t0 σ,
    [/\ otr t0 b, inst_env Σ (map Rv (List.rev args ++ cofix_env ρ defs)) σ ι,
        ι = None \/ closedn #|σ| t0,
        [/\ closedK #|List.rev args ++ cofix_env ρ defs| b,
            forallb codeok (List.rev args ++ cofix_env ρ defs) &
            forallb fixok (List.rev args ++ cofix_env ρ defs)],
        (forall ci p brs, wt (tCase ci p t brs) ->
           wt (subst σ 0 (inst_term ι t0)) /\
           forall t1, ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t0) ⇝p* t1 ∥ -> wt (tCase ci p t1 brs)) &
        (forall p, wt (tProj p t) ->
           wt (subst σ 0 (inst_term ι t0)) /\
           forall t1, ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t0) ⇝p* t1 ∥ -> wt (tProj p t1))].
Proof.
move=> /= Hden Hc Hf Hd Hbody Hlen.
have [ι [mfix' [narg [σ' [t0 [ts' [Et [Hunf [Hσ' [Hc0 [Hb Hall]]]]]]]]]]] :=
  cofix_unfold_gen Σ _ _ _ _ _ _ _ _ _ Hden Hd Hbody; subst t.
have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall) length_map.
have E : subst (List.rev ts' ++ σ') 0 (inst_term ι (mkApps (lift0 #|ids| t0) (rels #|ids|))) =
         mkApps (subst σ' 0 (inst_term ι t0)) ts' by rw -Hn' subst_saturate_inst.
have [Hce Hfe Hcb] := cofix_env_facts _ _ _ _ _ _ _ _ Hc Hf Hd Hbody.
exists ι, (mkApps (lift0 #|ids| t0) (rels #|ids|)), (List.rev ts' ++ σ'); split => //.
- by rw map_rev_app map_ren_cofix_env; apply: inst_env_app => //; apply: Forall2_rev.
- case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
- by split => //; rw length_app List.length_rev Hlen.
- move=> ci p brs Hwt.
  have Hstep : Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix' i) ts') brs ⇝
                 tCase ci p (mkApps (subst σ' 0 (inst_term ι t0)) ts') brs by exact: red_cofix_case Hunf.
  pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt (sq (red1_red _ _ _ _ Hstep))) as Hwt1.
  rw E; split; first exact: (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt1).
  by move=> t1 Ht1; exact: wtr Hwt1 (rcase Ht1).
- move=> p Hwt.
  have Hstep : Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix' i) ts') ⇝
                 tProj p (mkApps (subst σ' 0 (inst_term ι t0)) ts') by exact: red_cofix_proj Hunf.
  pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt (sq (red1_red _ _ _ _ Hstep))) as Hwt1.
  rw E; split; first exact: (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt1).
  by move=> t1 Ht1; exact: wtr Hwt1 (rproj Ht1).
Qed.

(** A well-typed application of a cofixpoint value does not pass more
    arguments than the code of its body abstracts. *)
Lemma cofix_over_arity ρ defs i args vs ty bd ids b t ts D d :
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|ids| < #|args ++ vs| ->
  denote (Rv (Vcofix ρ defs i args)) t -> dargs Σ D (map Rv vs) ts ->
  (forall j, D j -> vdead (Vcofix ρ defs i args) j) -> (forall j, D j -> denote (Vint (tag_int 0)) d) ->
  wt (mkApps t ts) -> vs <> [] -> codeok (Vcofix ρ defs i args) -> forallb codeok vs ->
  fixok (Vcofix ρ defs i args) -> forallb fixok vs -> False.
Proof.
move=> Hn Hb Hlt Hden [Hl _] _ _ Hwt _ _ _ _ _.
have Hl' : #|vs| = #|ts| by rw -Hl length_map.
have [ty' [bd' [ids' [b' [Hn' [Hb' Hle]]]]]] := cofix_apply_ok _ _ _ _ _ _ _ Hden Hl' Hwt.
by move: Hn' Hb' Hle; rw Hn => -[_ <-]; rw Hb => -[<- _]; lia.
Qed.

(** A universe-polymorphic constant (its universe context is not empty)
    is not well typed without an instance. *)
Lemma const_poly_noinst kn nu m b ι t σ :
  ccode Σ kn = Some (BCdefined_poly nu m b) -> otr t (Lconst kn []) ->
  (ι = None \/ closedn #|σ| t) -> wt (subst σ 0 (inst_term ι t)) -> False.
Proof.
move=> Hk /otr_Lconst_inv Hs Hc0 Hwt0.
have [_ [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
move: Hwt; rw inst_term_const0 => Hwt.
have Hpos := ccode_poly_pos _ _ _ _ _ Hk.
have [decl [body [names [cstrs [Hdecl [_ [Hu [Hn _]]]]]]]] := Hcc.2 _ _ _ _ Hk.
move: Hwt => /= [T /(rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [cb' [_ Hd' Hcons _]]].
have E := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd')
  (declared_constant_to_gen (wfΣ := wfΣ) Hdecl); subst cb'.
by move: Hcons; rw /consistent_instance_ext Hu /= => -[_ [Hl _]]; lia.
Qed.

(** An application run in an instance: its pieces. *)
Lemma app_inst_inv ι σ t f args :
  otr t (Lapp f args) -> (ι = None \/ closedn #|σ| t) -> wt (subst σ 0 (inst_term ι t)) ->
  exists h targs m, [/\ otr h f, margs Σ m targs args, targs <> [],
    m = [] \/ (exists kn' uc lb, f = Lconst kn' uc /\ masked_code (ccode Σ) kn' m lb) &
    [/\ ι = None \/ closedn #|σ| h, ι = None \/ forallb (closedn #|σ|) targs,
        wt (subst σ 0 (inst_term ι h)), Forall wt (map (subst σ 0 ∘ inst_term ι) targs) &
        wt (mkApps (subst σ 0 (inst_term ι h)) (map (subst σ 0 ∘ inst_term ι) targs))]].
Proof.
move=> Ht Hc0 Hwt0.
have [h [targs [m [Hs [Hne [Eh [Eargs HDm]]]]]]] := lapp_mask Σ _ _ _ Ht.
have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
move: Hwt; rw inst_term_mkApps subst_mkApps -map_subst_inst => Hwt.
have [Hwh Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
have [Hch Hcargs] : (ι = None \/ closedn #|σ| h) /\ (ι = None \/ forallb (closedn #|σ|) targs).
  by case: Hc => [->|]; [split; left|rw PCUICClosed.closedn_mkApps => /andP [? ?]; split; right].
by exists h, targs, m.
Qed.

(** The body of a closure applied to exactly its arity, some arguments
    dummies at unused positions ([clos_exact_junk]), in any instance. *)
Lemma clos_body_gen ρ n b vs t ts D d :
  denote (Rv (Vclos ρ n b)) t -> #|vs| = n -> dargs Σ D (map Rv vs) ts ->
  (forall i, D i -> vdead (Vclos ρ n b) i) -> (forall i, D i -> denote (Vint (tag_int 0)) d) ->
  exists ι σ' M, [/\ otr M b, inst_env Σ (map Rv (List.rev vs ++ ρ)) σ' ι,
    ι = None \/ closedn #|σ'| M & subst σ' 0 (inst_term ι M) = mkApps t ts].
Proof.
move=> /= Hden Hlen Hvs HD Hd.
have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
have [σ' [M [Hρ' [HM [HcM EM]]]]] :=
  clos_exact_junk_gen Σ _ _ _ _ _ _ (map Rv vs) _ _ d Hρ Hc0 Hb ltac:(by rw length_map) Hvs HD Hd.
by exists ι, σ', M; split => //; rw map_rev_app.
Qed.

(** The closure of the body of a well-typed polymorphic constant does not
    go wrong on its instance ([SimBack.w_const_inst]), given the second
    motive of [wrong_apply] in [not_wrong_gen_all] for that closure. *)
Lemma const_inst_not_wrong ρ kn u mask b vf u' ι t σ :
  ccode Σ kn = Some (BCdefined_poly #|u| mask b) -> eval_ok [] (mkLlam [anonR] b) vf ->
  L.inst_eval (L.cur_inst ρ) u = Some u' ->
  (forall n b' t', vf = L.Vclos [] n b' -> 0 < n -> lam_like Σ (n - 1) t' ->
     otr (mkApps (lift0 (n - 1) t') (rels (n - 1))) b' -> closedn 0 t' ->
     wt (subst_instance (Instance.of_level_instance u') t') -> codeok vf -> fixok vf -> False) ->
  otr t (Lconst kn u) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) -> False.
Proof.
move=> Hkn Hvf Hu0 IH /otr_Lconst_inv Hs Hρ Hc Hwt0.
have [_ [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc Hwt0.
move: Hu0 Hwt; rw -(cur_inst_ren g) (inst_env_cur _ _ _ _ Hρ) => Hu.
rw (inst_term_const _ _ _ _ Hu) => Hwt.
have [decl [body [names [cstrs [Hdecl [Hbody [_ [_ Hb]]]]]]]] := Hcc.2 _ _ _ _ Hkn.
have Hδ : ∥ Σ ;;; Γ |- subst σ 0 (tConst kn (Instance.of_level_instance u')) ⇝p*
             subst_instance (Instance.of_level_instance u') body ∥.
  by apply: r1p; exact: (@red_delta _ _ _ _ _ Hdecl _ Hbody).
have Hcb : closedn 0 body by exact: PCUICClosedTyp.declared_constant_closed_body wfΣ Hdecl Hbody.
have Hwb := wtr Hwt Hδ.
have Hcl := (ccode_closed Σ wfΣ Hcc).2 _ _ _ _ Hkn.
have Hko := Hccons.2 _ _ _ _ Hkn.
case: (mkLlam1_cases b) Hvf => [[ids [b' [Eb ->]]]|->] Hvf; inversion Hvf; subst.
- have [Hn E] := otr_Llam_inv _ _ _ _ Hb.
  have Hl := otr_Llam_like _ _ _ _ Hb.
  apply: (IH (S #|ids|) b' body) => //=; rw ?Nat.sub_0_r //; move: Hcl Hko => /=.
  + by move=> *; lia.
  + by rw Nat.add_0_r.
- apply: (IH 1 b body) => //=; first exact: ll_zero.
  by rw lift0_p.
Qed.

(** A constant with an instance that is neither a polymorphic constant
    with as many universe variables nor an accumulator is not well typed
    ([SimBack.w_const_inst_none]): the instance of a well-typed constant
    has the size of its universe context. *)
Lemma const_inst_noeval kn u ι t σ :
  u <> [] -> (forall mask b, ccode Σ kn <> Some (BCdefined_poly #|u| mask b)) ->
  ccode Σ kn <> Some BCconstant -> const_ok (ccode Σ) kn -> otr t (Lconst kn u) -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) -> False.
Proof.
move=> Hu Hnp Hnc Hk /otr_Lconst_inv Hs Hc0 Hwt0.
have [_ [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
have [u'' [Eu Hl]] : exists u'', inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn u'' /\
    #|u''| = #|u|.
  case: ι {Hc0 Hwt0 Hwt} => [w|] /=; eexists; split; try reflexivity;
    by rw /Instance.of_level_instance ?length_map.
move: Hwt; rw Eu => Hwt.
move: Hwt => /= [T /(rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [cb' [_ Hd' Hcons _]]].
have Hlen := consistent_instance_length Hcons.
have Hu0 : #|u| <> 0 by case: (u) Hu.
move: Hk; rw /const_ok; case E: (ccode Σ kn) => [[m b|kn'||nu m b]|] //= _.
- have [pre [cb [rest [_ [Hl0 Ebc]]]]] := CtableSound.ccode_decls_lookup _ _ _ _ E.
  have [b0 [H0 _]] := compile_constant_body_defined _ _ _ _ _ (esym Ebc).
  have := declared_constant_to_gen (wfΣ := wfΣ) Hd'.
  rw /declared_constant_gen /lookup_env Hl0 => -[Ec]; subst cb'.
  by move: Hlen; rw H0 Hl.
- have [decl [body [names [cstrs [Hdecl [_ [Hun [Hn _]]]]]]]] := Hcc.2 _ _ _ _ E.
  have E' := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd')
    (declared_constant_to_gen (wfΣ := wfΣ) Hdecl); subst cb'.
  move: Hcons; rw /consistent_instance_ext Hun /= => -[_ [Hl' _]].
  have Enu : nu = #|u| by rw -Hn -Hl Hl'.
  by rw Enu in E; exact: (Hnp m b E).
Qed.

(** The main induction, in any instance ([inst_env], as
    [Denote.eval_sound_gen]). The motives follow [eval_sound_gen];
    besides typing, they carry the scoping of the code ([closedL],
    [codeok]) and the invariant [fixok]. The slot variables [sl] never
    have an applied inductive type ([Hsl]): a match never inspects one,
    nor does a fixpoint as recursive argument. Forcing a cofixpoint does
    not go wrong under a well-typed match or projection (as the fourth
    motive of [Denote.eval_sound_all]). The second motive of
    [wrong_apply] is the closure of a polymorphic body applied to its
    instance (as the second part on [apply] of [eval_sound_gen]). *)
Lemma arr_eval_ren_none f op vs :
  ArrOps.arr_eval L.val_int L.val_arr op vs = None ->
  ArrOps.arr_eval L.val_int L.val_arr op (map (ren_val f) vs) = None.
Proof.
by case: op; case: vs => [|v1 [|v2 [|v3 [|v4 vs]]]] //=; case: v1 => //=; try by case: v2.
Qed.

(** The pieces of a well-typed array literal and of a well-typed
    operation on arrays, in an instance. *)
Lemma parray_inst_inv ι t σ args def :
  otr t (Lparray args def) -> (ι = None \/ closedn #|σ| t) -> wt (subst σ 0 (inst_term ι t)) ->
  exists d l, [/\ Forall2 otr l args, otr d def,
    (ι = None \/ closedn #|σ| d) /\ (ι = None \/ forallb (closedn #|σ|) l),
    wt (subst σ 0 (inst_term ι d)) & Forall wt (map (subst σ 0 ∘ inst_term ι) l)].
Proof.
move=> /otr_Lparray_inv [u [ty [d [l [Hs [_ [Hl Hd]]]]]]] Hc0 Hwt0.
have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
have [u' Eu] := inst_term_arr_lit ι u ty d l.
move: Hwt; rw Eu subst_arr_lit => /(wt_arr_lit Σ wfΣ Γ HPT) [Hwd Hwl].
rw -map_subst_inst in Hwl.
exists d, l; split => //.
by case: Hc => [->|]; [split; left|rw closedn_arr_lit => /andP [/andP [? ?] _]; split; right].
Qed.

Lemma camlprim_inst_inv ι t σ kn u op las :
  otr t (Lcamlprim kn u op las) -> (ι = None \/ closedn #|σ| t) -> wt (subst σ 0 (inst_term ι t)) ->
  exists p args tp targs ui, [/\ las = p :: args, otr tp p, Forall2 otr targs args,
    pt_arr_op kn = Some op /\ #|targs| = ArrOps.arr_nargs op,
    (ι = None \/ closedn #|σ| tp) /\ (ι = None \/ forallb (closedn #|σ|) targs),
    wt (subst σ 0 (inst_term ι tp)) /\ Forall wt (map (subst σ 0 ∘ inst_term ι) targs) &
    inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn ui /\ #|ui| = #|u| /\
    wt (mkApps (tConst kn ui) (subst σ 0 (inst_term ι tp) :: map (subst σ 0 ∘ inst_term ι) targs))].
Proof.
move=> /otr_Lcamlprim_inv [targs0 [Hs [Hop [Hlen Eargs]]]] Hc0 Hwt0.
case: targs0 Eargs Hs Hlen => [|tp targs] Eargs Hs Hlen; inversion Eargs as [|? p ? args Ep Eargs']; subst.
  by [].
have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
have [ui [Eui Hl]] : exists ui, inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn ui /\
    #|ui| = #|u|.
  by case: ι {Hc0 Hwt0 Hwt Hc} => [w|] /=; eexists; split; try reflexivity;
    rw /Instance.of_level_instance ?length_map.
move: Hwt; rw inst_term_mkApps Eui subst_mkApps => Hwt.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
exists p, args, tp, targs, ui; split => //.
- by case: Hlen.
- by case: Hc => [->|]; [split; left|rw PCUICClosed.closedn_mkApps => /andP [_ /= /andP [? ?]]; split; right].
- by move: Hwt; rw /= -map_subst_inst.
Qed.

(** The array cases of [not_wrong_gen_all]. *)
(* lot E *)
Lemma not_wrong_parray_args sl ρ args def :
  wrong_args sl ρ args -> (forall ι ts σ m, margs Σ m ts args -> inst_env Σ (map Rv ρ) σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     forallb (closedK #|ρ|) args -> forallb codeok ρ -> forallb fixok ρ -> False) ->
  forall ι t σ, otr t (Lparray args def) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lparray args def) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR.
move=> _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [Hca _] Hc Hf.
have [d [l [Hl _ [_ Hcl] _ Hwl]]] := parray_inst_inv _ _ _ _ _ Ht Hc0 Hwt0.
exact: IH _ _ _ [] (margs_of_Forall2 _ _ _ _ Hl) Hρ Hcl Hwl Hca Hc Hf.
Qed.

(* lot E *)
Lemma not_wrong_parray_def sl ρ args def :
  wrong sl ρ def -> (forall ι t σ, otr t def -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) ->
     closedK #|ρ| def -> forallb codeok ρ -> forallb fixok ρ -> False) ->
  forall ι t σ, otr t (Lparray args def) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lparray args def) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR.
move=> _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [_ Hcd] Hc Hf.
have [d [l [_ Hd [Hcd' _] Hwd _]]] := parray_inst_inv _ _ _ _ _ Ht Hc0 Hwt0.
exact: IH _ _ _ Hd Hρ Hcd' Hwd Hcd Hc Hf.
Qed.

(* lot E *)
Lemma not_wrong_camlprim_nil ρ kn u op :
  forall ι t σ, otr t (Lcamlprim kn u op []) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lcamlprim kn u op []) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR.
move=> ι t σ Ht _ Hc0 Hwt0 _ _ _.
by have [p [args [tp [targs [ui H]]]]] := camlprim_inst_inv _ _ _ _ _ _ _ Ht Hc0 Hwt0; case: H.
Qed.

(* lot E *)
Lemma not_wrong_camlprim_args sl ρ kn u op p args :
  wrong_args sl ρ args -> (forall ι ts σ m, margs Σ m ts args -> inst_env Σ (map Rv ρ) σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     forallb (closedK #|ρ|) args -> forallb codeok ρ -> forallb fixok ρ -> False) ->
  forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lcamlprim kn u op (p :: args)) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR.
move=> _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [_ /andP [_ Hca]] Hc Hf.
have [p' [args' [tp [targs [ui [[<- <-] _ Eargs _ [_ Hcargs] [_ Hwargs] _]]]]]] :=
  camlprim_inst_inv _ _ _ _ _ _ _ Ht Hc0 Hwt0.
exact: IH _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs Hca Hc Hf.
Qed.

(* lot E *)
Lemma not_wrong_camlprim_stuck ρ kn u op p args vs :
  eval_args_ok ρ args vs -> ~~ existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
  ArrOps.arr_eval L.val_int L.val_arr op vs = None ->
  forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lcamlprim kn u op (p :: args)) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR CB.
move=> Hvs Hnc Hev ι t σ Ht Hρ Hc0 Hwt0 /= /andP [_ /andP [_ Hca]] Hc Hf.
have [p' [args' [tp [targs [ui [[<- <-] _ Eargs [Hop Hlen] [_ Hcargs] [_ Hwargs] [_ [_ Hwt]]]]]]]] :=
  camlprim_inst_inv _ _ _ _ _ _ _ Ht Hc0 Hwt0.
have [[ts' [D [Hargs [Hvs' HD]]]] _] :=
  ok_margs_facts_gen _ _ _ _ _ _ [] Hvs (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs Hc Hca Hf.
have Hds : Forall2 denote (map Rv vs) ts'.
  by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
have Hl : #|map (fun x => subst0 σ (inst_term ι x)) targs| = ArrOps.arr_nargs op by rw length_map.
have [_ H] := SimTyped.camlprim_tested Σ wfΣ HPT Γ kn op ui _ _ _ _ Hop Hl Hwt Hargs Hds.
have Ec : forall l : list value, existsb is_closure_val (map Rv l) = existsb is_closure_val l.
  by elim=> [|[] ? ? IH] //=; rw IH.
have [r Hr] := H ltac:(by rw firstn_map Ec).
by rw (arr_eval_ren_none g _ _ Hev) in Hr.
Qed.

(* lot E *)
Lemma not_wrong_camlprim_param sl ρ kn u op p args vs :
  eval_args_ok ρ args vs -> existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
  wrong sl ρ p -> (forall ι t σ, otr t p -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) ->
     closedK #|ρ| p -> forallb codeok ρ -> forallb fixok ρ -> False) ->
  forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lcamlprim kn u op (p :: args)) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR.
move=> _ _ _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [_ /andP [Hcp _]] Hc Hf.
have [p' [args' [tp [targs [ui [[<- <-] Ep _ _ [Hcp' _] [Hwp _] _]]]]]] :=
  camlprim_inst_inv _ _ _ _ _ _ _ Ht Hc0 Hwt0.
exact: IH _ _ _ Ep Hρ Hcp' Hwp Hcp Hc Hf.
Qed.

(* lot E *)
Lemma not_wrong_camlprim_const ρ kn u op p args vs :
  eval_args_ok ρ args vs -> existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
  u = [] \/ ccode Σ kn <> Some BCconstant ->
  forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lcamlprim kn u op (p :: args)) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR.
move=> _ _ Hu ι t σ Ht _ Hc0 Hwt0 /= /andP [Hk _] _ _.
have [p' [args' [tp [targs [ui [_ _ _ [Hop _] _ _ [_ [Hl Hwt]]]]]]]] :=
  camlprim_inst_inv _ _ _ _ _ _ _ Ht Hc0 Hwt0.
case: Hu => [Eu|Hnc].
  have [u0 Eu0] := camlprim_inst Σ wfΣ Γ HPT _ _ _ _ Hop Hwt.
  by move: Hl; rw Eu0 Eu.
by move: Hk; rw /prim_const_ok; case E: (ccode Σ kn) => [[m b|kn'||nu m b]|] //= _; exact: Hnc E.
Qed.

(** A tested argument is not a slot: [Hslp], no slot has the type of an
    axiom, here [int] or [array A]. *)
Lemma not_wrong_camlprim_slot sl
  (Hslp : forall n k cb tag ui args A, sl n -> declared_constant Σ k cb ->
     primitive_invariants tag cb -> Σ ;;; Γ |-x tRel (g n) : A ->
     ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False)
  ρ kn u op p args vs :
  eval_args_ok ρ args vs -> Exists (slot sl) (firstn (L.arr_ntested op) vs) ->
  forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lcamlprim kn u op (p :: args)) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR CB.
move=> Hvs Hex ι t σ Ht Hρ Hc0 Hwt0 /= /andP [_ /andP [_ Hca]] Hc Hf.
have [p' [args' [tp [targs [ui [[<- <-] _ Eargs [Hop Hlen] [_ Hcargs] [_ Hwargs] [_ [_ Hwt]]]]]]]] :=
  camlprim_inst_inv _ _ _ _ _ _ _ Ht Hc0 Hwt0.
have [[ts' [D [Hargs [Hvs' HD]]]] _] :=
  ok_margs_facts_gen _ _ _ _ _ _ [] Hvs (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs Hc Hca Hf.
have Hds : Forall2 denote (map Rv vs) ts'.
  by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
move: Hex => /Exists_exists [v [Hin Hsv]].
have [j Hj] := In_nth_error _ _ Hin.
have Hjt : j < L.arr_ntested op.
  have := nth_error_Some (firstn (L.arr_ntested op) vs) j; rw Hj length_firstn => -[H _].
  have := H ltac:(discriminate); lia.
have {}Hj := nth_error_firstn _ _ _ _ _ Hj.
have Hjm : nth_error (map Rv vs) j = Some (Rv v) by rw nth_error_map Hj.
have [t' [Ht' Hdv]] := Forall2_nth_error_Some _ _ Hds Hjm.
have [a [Ha [Hra]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ht' Hargs.
have [n [Hn Et']] := slot_denote _ _ _ Hsv Hdv; subst t'.
have Hty : forall A, Σ ;;; Γ |-x a : A -> Σ ;;; Γ |-x tRel (g n) : A.
  by move=> A HaA; exact: (redp_typing_x (SR := SR) Σ (wfΣ := wfΣ) HPT Γ _ _ _ Hra HaA).
have Ha' : nth_error (subst0 σ (inst_term ι tp) :: map (fun x => subst0 σ (inst_term ι x)) targs)
  (S j) = Some a by [].
case: (eqb_spec (Denote.arr_int_pos op) (Some j)) => Ei.
- have [kint [cb [A [[HaA] [HIA] Hdi Hinvi _]]]] :=
    SimTyped.camlprim_int_type Σ wfΣ HPT Γ _ _ _ _ _ _ Hop Ei Hwt Ha'.
  exact: Hslp n _ _ _ _ _ _ Hn Hdi Hinvi (Hty _ HaA) HIA.
- have [Ej Hmk'] : j = 0 /\ op <> ArrOps.Arraymake.
    clear -Hjt Ei; case: op Hjt Ei => /= Hj Ei; case: j Hj Ei => [|[|j]] /= Hj Ei;
      solve [lia | by exfalso; apply: Ei | by split; [|discriminate]].
  subst j.
  have [cba [A [uk [X [[HaA] [HIA] Hda Hinva _]]]]] :=
    SimTyped.camlprim_arr_type Σ wfΣ HPT Γ _ _ _ _ _ Hop Hmk' Hwt Ha'.
  exact: Hslp n _ _ _ _ _ _ Hn Hda Hinva (Hty _ HaA) HIA.
Qed.
(** A tested argument is not the bare function of a block of fixpoints,
    whose type is a product. *)
Lemma not_wrong_camlprim_fix ρ kn u op p args vs :
  eval_args_ok ρ args vs ->
  Exists (fun v => exists ρ' defs i, v = L.Vfix ρ' defs (S i) []) (firstn (L.arr_ntested op) vs) ->
  forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  wt (subst σ 0 (inst_term ι t)) ->
  closedK #|ρ| (Lcamlprim kn u op (p :: args)) -> forallb codeok ρ -> forallb fixok ρ -> False.
Proof using wfΣ HPT Γ g Hcc Hmk Hccons MB SR CB.
move=> Hvs Hex ι t σ Ht Hρ Hc0 Hwt0 /= /andP [_ /andP [_ Hca]] Hc Hf.
have [p' [args' [tp [targs [ui [[<- <-] _ Eargs [Hop Hlen] [_ Hcargs] [_ Hwargs] [_ [_ Hwt]]]]]]]] :=
  camlprim_inst_inv _ _ _ _ _ _ _ Ht Hc0 Hwt0.
have [[ts' [D [Hargs [Hvs' HD]]]] _] :=
  ok_margs_facts_gen _ _ _ _ _ _ [] Hvs (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs Hc Hca Hf.
have Hds : Forall2 denote (map Rv vs) ts'.
  by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
move: Hex => /Exists_exists [v [Hin [ρ' [defs [i Ev]]]]]; subst v.
have [j Hj] := In_nth_error _ _ Hin.
have Hjt : j < L.arr_ntested op.
  have := nth_error_Some (firstn (L.arr_ntested op) vs) j; rw Hj length_firstn => -[H _].
  have := H ltac:(discriminate); lia.
have {}Hj := nth_error_firstn _ _ _ _ _ Hj.
have Hjm : nth_error (map Rv vs) j = Some (Rv (L.Vfix ρ' defs (S i) [])) by rw nth_error_map Hj.
have [H _] := SimTyped.camlprim_tested_pos Σ wfΣ HPT Γ kn op ui _ _ _ _ _ _ Hop Hwt Hargs Hds Hjt Hjm.
exact: H _ _ (S i) erefl.
Qed.


Lemma not_wrong_gen_all (sl : nat -> Prop)
  (Hsl : forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False)
  (Hslp : forall n k cb tag ui args A, sl n -> declared_constant Σ k cb ->
     primitive_invariants tag cb -> Σ ;;; Γ |-x tRel (g n) : A ->
     ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) :
  (forall ρ l, wrong sl ρ l ->
     forall ι t σ, otr t l -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) ->
     closedK #|ρ| l -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall ρ ls, wrong_args sl ρ ls ->
     forall ι ts σ m, margs Σ m ts ls -> inst_env Σ (map Rv ρ) σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     forallb (closedK #|ρ|) ls -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall f vs, wrong_apply sl f vs ->
     (forall t ts D d, denote (Rv f) t -> dargs Σ D (map Rv vs) ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     vs <> [] -> codeok f -> forallb codeok vs -> fixok f -> forallb fixok vs -> False) /\
     (forall n b u t, f = L.Vclos [] n b -> vs = [L.Vuinst u] -> 0 < n -> lam_like Σ (n - 1) t ->
        otr (mkApps (lift0 (n - 1) t) (rels (n - 1))) b -> closedn 0 t ->
        wt (subst_instance (Instance.of_level_instance u) t) -> codeok f -> fixok f -> False)) /\
  (forall v, wrong_force sl v ->
     forall t, denote (Rv v) t -> codeok v -> fixok v ->
     (forall ci p brs, wt (tCase ci p t brs) -> False) /\ (forall p, wt (tProj p t) -> False)).
Proof.
apply: wrong_all_mut.
- (* a variable out of the environment *)
  by move=> ρ n /nth_error_None E ι t σ _ _ _ _ /= /Nat.ltb_spec0; lia.
- (* the arguments of an application *)
  move=> ρ f args _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [Hcf Hca] Hc Hf.
  have [h [targs [m [Eh Eargs _ _ [Hch Hcargs Hwh Hwargs _]]]]] := app_inst_inv _ _ _ _ _ Ht Hc0 Hwt0.
  exact: IH _ _ _ _ Eargs Hρ Hcargs Hwargs Hca Hc Hf.
- (* the function of an application *)
  move=> ρ f args _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [Hcf Hca] Hc Hf.
  have [h [targs [m [Eh Eargs _ _ [Hch Hcargs Hwh Hwargs _]]]]] := app_inst_inv _ _ _ _ _ Ht Hc0 Hwt0.
  exact: IH _ _ _ Eh Hρ Hch Hwh Hcf Hc Hf.
- (* the application of the values *)
  move=> ρ f args vf vs Hargs Hfv _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [Hcf Hca] Hc Hf.
  have [h [targs [m [Eh Eargs Hne HDm [Hch Hcargs Hwh Hwargs Hwt]]]]] :=
    app_inst_inv _ _ _ _ _ Ht Hc0 Hwt0.
  have [[ts' [D [Hargs' [Hvs HD]]]] [Hcvs Hfvs]] :=
    ok_margs_facts_gen _ _ _ _ _ _ _ Hargs Eargs Hρ Hcargs Hwargs Hc Hca Hf.
  have [[tf [Hfr Hdf]] [Hcvf Hfvf]] := ok_facts_gen _ _ _ _ _ _ Hfv Eh Hρ Hch Hwh Hc Hcf Hf.
  have Hred : ∥ Σ ;;; Γ |- mkApps (subst σ 0 (inst_term ι h)) (map (subst σ 0 ∘ inst_term ι) targs)
                ⇝p* mkApps tf ts' ∥ by apply: rapps.
  have Hne' : vs <> [].
    move=> Evs; apply: Hne; apply/length_zero_iff_nil.
    case: Hvs => Hl _; move: (Forall2_length Hargs') Hl.
    by rw !length_map Evs /= => -> ->.
  have [d HD12] : exists d, (forall i, D i -> vdead vf i) /\ (forall i, D i -> denote (Vint (tag_int 0)) d).
  { case: HDm => [Em|[kn' [uc [lb [Ef Ec]]]]].
    + subst m; exists (tRel 0); split => i /HD; by rw mask_keep_nil.
    + subst f; have Hfe := (eval_ok_eval (ccode Σ)).1 _ _ _ Hfv.
      case: Hmk => [Hnm|[d Hd]].
      * have Em := Hnm _ _ _ Ec; subst m.
        by exists (tRel 0); split => i /HD; rw mask_keep_nil.
      * exists d; split => i Hi; last exact: Hd.
        exact: mask_vdead Hfe Ec (HD i Hi). }
  case: HD12 => HD1 HD2.
  exact: IH.1 _ _ _ _ Hdf Hvs HD1 HD2 (wtr Hwt Hred) Hne' Hcvf Hcvs Hfvf Hfvs.
- (* the arguments of a block *)
  move=> ρ tag args _ IH ι t σ
    /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]]
    Hρ Hc0 Hwt0 /= Hca Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_mkApps subst_mkApps !map_app.
  have [u' ->] := inst_term_construct ι ind c u => Hwt.
  have Hwargs : Forall wt (map (subst σ 0 ∘ inst_term ι) targs).
    move: Hwt => /(welltyped_mkApps_inv _ wfΣ _ HPT) [_ /Forall_app [_]].
    by rw map_subst_inst.
  have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
    by case: Hcl => [->|]; [left|rw PCUICClosed.closedn_mkApps forallb_app => /andP [_ /andP [_ ?]]; right].
  exact: IH _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs Hca Hc Hf.
- (* the scrutinee of a match *)
  move=> ρ ci pt sc brs _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [_ [Ec Hcsc _ Hws _]]]]]]]]]] := case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0.
  exact: IH _ _ _ Ec Hρ Hcsc Hws Hsc Hc Hf.
- (* a match without branch for its scrutinee *)
  move=> ρ ci pt sc brs v Hsv Hnb ι t σ Ht Hρ Hc0 Hwt0 /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei _ _ Ebr] [Ec Hcsc _ Hws Hwc]]]]]]]]]] :=
    case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
  have [[tc [Hcr Hdc]] [_ Hfv]] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  exact: case_nomatch_false Ei Ebr (Hwc _ Hcr) Hdc Hfv Hnb.
- (* a match on a bare slot: the scrutinee has an applied inductive type *)
  move=> ρ ci pt sc brs v Hsv Hslv ι t σ Ht Hρ Hc0 Hwt0 /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [_ [Ec Hcsc _ Hws Hwc]]]]]]]]]] := case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0.
  have [[tc [Hcr Hdc]] _] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  have [u [iargs [Htc]]] := case_scrut_ind _ _ _ _ (Hwc _ Hcr).
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hdc; subst tc.
  exact: Hsl n _ _ _ Hn Htc.
- (* the branch of a constant constructor *)
  move=> ρ ci pt sc brs tag b Hsv Hnth _ IHb ι t σ Ht Hρ Hc0 Hwt0
    /= /andP [/andP [/andP [_ Hsc] Hcs] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
    case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
  have [[tc [Hcr Hdc]] _] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  have [tb [Eb Hcbr Hwb]] := case_int_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ Ei Hnpar Elbs Ebr Hcb (Hwc _ Hcr) Hdc Hnth.
  exact: IHb _ _ _ Eb Hρ Hcbr Hwb (nth_error_forallb Hnth Hcs) Hc Hf.
- (* the branch of a block *)
  move=> ρ ci pt sc brs tag vs ids b Hsv Htag0 Hnth Hlen _ IHb ι t σ Ht Hρ Hc0 Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] Hbs'] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
    case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
  have [[tc [Hcr Hdc]] [Hcv Hfv]] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  have [tb [ts [Eb Hvs _ Hcbr Hwb]]] :=
    case_block_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ei Hnpar Elbs Ebr Hcb (Hwc _ Hcr) Hdc Htag0 Hnth.
  have Hρ' : inst_env Σ (map Rv (List.rev vs ++ ρ)) (List.rev ts ++ σ) ι.
    by rw map_rev_app; apply: inst_env_app Hρ; apply: Forall2_rev.
  apply: IHb _ _ _ Eb Hρ' Hcbr Hwb _ _ _.
  + have := nth_error_forallb Hnth Hbs'; rw /= length_app List.length_rev -Hlen Nat.add_comm.
    by [].
  + by move: Hcv => /= Hcv; rw forallb_rev_app Hcv Hc.
  + by move: Hfv => /= Hfv; rw forallb_rev_app Hfv Hf.
- (* the domain of a product *)
  move=> ρ dom codom _ IH ι t σ /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA _]]]]]]] Hρ Hc0 Hwt0
    /= /andP [Hcd _] Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_prod => Hwt.
  have HcA : ι = None \/ closedn #|σ| A by case: Hcl => [->|/= /andP [? _]]; [left|right].
  exact: IH _ _ _ EA Hρ HcA (welltyped_prod_dom _ wfΣ _ HPT _ _ _ Hwt) Hcd Hc Hf.
- (* the codomain of a product is an abstraction *)
  move=> ρ dom codom Hw _ ι t σ /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA [Ec _]]]]]]]] *.
  by subst codom; inversion Hw.
- (* the definition of a let *)
  move=> ρ na d b _ IH ι t σ /otr_Llet_inv [t1 [a [u [Hs [Hsp [Ea Eb]]]]]] Hρ Hc0 Hwt0
    /= /andP [Hcd _] Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  have Hsp' := let_split_inst_term ι _ _ _ Hsp.
  have Hwa : wt (subst σ 0 (inst_term ι a)) := let_split_wt Σ wfΣ Γ (MB := MB) HPT _ _ _ _ Hsp' Hwt.
  have Hca : ι = None \/ closedn #|σ| a.
    by case: Hcl => [->|/(let_split_closedn _ _ _ _ Hsp) [? _]]; [left|right].
  exact: IH _ _ _ Ea Hρ Hca Hwa Hcd Hc Hf.
- (* the body of a let *)
  move=> ρ na d b vd Hd _ IH ι t σ /otr_Llet_inv [t1 [a [u [Hs [Hsp [Ea Eb]]]]]] Hρ Hc0 Hwt0
    /= /andP [Hcd Hcb] Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  have Hsp' := let_split_inst_term ι _ _ _ Hsp.
  have Hwa : wt (subst σ 0 (inst_term ι a)) := let_split_wt Σ wfΣ Γ (MB := MB) HPT _ _ _ _ Hsp' Hwt.
  have [Hca Hcu] : (ι = None \/ closedn #|σ| a) /\ (ι = None \/ closedn (S #|σ|) u).
    by case: Hcl => [->|/(let_split_closedn _ _ _ _ Hsp) [? ?]]; [split; left|split; right].
  have [[a' [Ha' Hda]] [Hcv Hfv]] := ok_facts_gen _ _ _ _ _ _ Hd Ea Hρ Hca Hwa Hc Hcd Hf.
  have [_ Hwb] := let_split_sound Σ wfΣ Γ HPT _ _ _ _ _ Hsp' Hwt Ha'.
  have Hρ' : inst_env Σ (map Rv (vd :: ρ)) (a' :: σ) ι.
    exact: (inst_env_app _ [Rv vd] [a'] _ _ _ (Forall2_cons _ _ Hda (Forall2_nil _)) Hρ).
  by apply: IH _ _ _ Eb Hρ' Hcu Hwb Hcb _ _ => /=; rw ?Hcv ?Hfv.
- (* the argument of a projection *)
  move=> ρ p c _ IH ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0 /= Hpc Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  exact: IH _ _ _ Ec Hρ Hcl (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) Hpc Hc Hf.
- (* a projection without its field *)
  move=> ρ p c v Hv Hnf ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0 /= Hpc Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  have [[tc [Hr Hd]] [_ Hfv]] :=
    ok_facts_gen _ _ _ _ _ _ Hv Ec Hρ Hcl (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) Hc Hpc Hf.
  have Hred : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc ∥ by apply: rproj.
  exact: proj_nofield_false (wtr Hwt Hred) Hd Hfv Hnf.
- (* a projection of a bare slot: the argument has an applied inductive type *)
  move=> ρ p c v Hv Hslv ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0 /= Hpc Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  have [[tc [Hr Hd]] _] :=
    ok_facts_gen _ _ _ _ _ _ Hv Ec Hρ Hcl (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) Hc Hpc Hf.
  have Hred : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc ∥ by apply: rproj.
  have [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [args [_ Htc _ _]]]]]]]] :=
    wtr Hwt Hred.
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hd; subst tc.
  exact: Hsl n _ _ _ Hn Htc.
- (* a constant that does not evaluate: the code names only constants
     that do ([closedK]) *)
  move=> ρ kn Hnd Hnc ι t σ Ho _ Hcl Hwt /=; rw /const_ok => Hk _ _.
  move: Hk; case E: (ccode Σ kn) => [[m b|kn'||nu m b]|] //= _; try solve [exact: Hnd _ _ E | exact: Hnc E].
  exact: const_poly_noinst E Ho Hcl Hwt.
- (* the closure of the body of a polymorphic constant on its instance *)
  move=> ρ kn u mask b vf u' Hk Hvf Hi _ IH ι t σ Ho Hρ Hcl Hwt _ _ _.
  exact: const_inst_not_wrong Hk Hvf Hi (fun n b' t' E => IH.2 n b' u' t' E erefl) Ho Hρ Hcl Hwt.
- (* a constant with an instance that does not evaluate *)
  move=> ρ kn u Hu Hnp Hnc ι t σ Ho _ Hcl Hwt /= Hk _ _.
  exact: const_inst_noeval Hu Hnp Hnc Hk Ho Hcl Hwt.
- (* forcing the scrutinee of a match goes wrong *)
  move=> ρ ci pt sc brs v Hsv _ IH ι t σ Ht Hρ Hc0 Hwt0 /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [_ [Ec Hcsc _ Hws Hwc]]]]]]]]]] := case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0.
  have [[tc0 [Hcr Hdc0]] [Hcv0 Hfv0]] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  exact: (IH _ Hdc0 Hcv0 Hfv0).1 _ _ _ (Hwc _ Hcr).
- (* a match without branch for its forced scrutinee *)
  move=> ρ ci pt sc brs v0 v Hsv _ Hfo Hnb ι t σ Ht Hρ Hc0 Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei _ _ Ebr] [Ec Hcsc _ Hws Hwc]]]]]]]]]] :=
    case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
  have [[tc0 [Hcr Hdc0]] [Hcv0 Hfv0]] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  have [tc [Hwc' Hdc Hcv Hfv]] := case_force_facts _ _ _ _ _ _ (Hwc _ Hcr) Hdc0 Hcv0 Hfv0 Hfo.
  exact: case_nomatch_false Ei Ebr Hwc' Hdc Hfv Hnb.
- (* a match on a cofixpoint forced to a bare slot *)
  move=> ρ ci pt sc brs v0 v Hsv _ Hfo Hslv ι t σ Ht Hρ Hc0 Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [_ [Ec Hcsc _ Hws Hwc]]]]]]]]]] := case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0.
  have [[tc0 [Hcr Hdc0]] [Hcv0 Hfv0]] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  have [tc [Hwc' Hdc Hcv Hfv]] := case_force_facts _ _ _ _ _ _ (Hwc _ Hcr) Hdc0 Hcv0 Hfv0 Hfo.
  have [u [iargs [Htc]]] := case_scrut_ind _ _ _ _ Hwc'.
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hdc; subst tc.
  exact: Hsl n _ _ _ Hn Htc.
- (* the branch of a constant constructor, for a forced scrutinee *)
  move=> ρ ci pt sc brs v0 tag b Hsv _ Hfo Hnth _ IHb ι t σ Ht Hρ Hc0 Hwt0
    /= /andP [/andP [/andP [_ Hsc] Hcs] _] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
    case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
  have [[tc0 [Hcr Hdc0]] [Hcv0 Hfv0]] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  have [tc [Hwc' Hdc _ _]] := case_force_facts _ _ _ _ _ _ (Hwc _ Hcr) Hdc0 Hcv0 Hfv0 Hfo.
  have [tb [Eb Hcbr Hwb]] := case_int_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ Ei Hnpar Elbs Ebr Hcb Hwc' Hdc Hnth.
  exact: IHb _ _ _ Eb Hρ Hcbr Hwb (nth_error_forallb Hnth Hcs) Hc Hf.
- (* the branch of a block, for a forced scrutinee *)
  move=> ρ ci pt sc brs v0 tag vs ids b Hsv _ Hfo Htag0 Hnth Hlen _ IHb ι t σ Ht Hρ Hc0 Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] Hbs'] Hc Hf.
  have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
    case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
  have [[tc0 [Hcr Hdc0]] [Hcv0 Hfv0]] := ok_facts_gen _ _ _ _ _ _ Hsv Ec Hρ Hcsc Hws Hc Hsc Hf.
  have [tc [Hwc' Hdc Hcv Hfv]] := case_force_facts _ _ _ _ _ _ (Hwc _ Hcr) Hdc0 Hcv0 Hfv0 Hfo.
  have [tb [ts [Eb Hvs _ Hcbr Hwb]]] :=
    case_block_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ei Hnpar Elbs Ebr Hcb Hwc' Hdc Htag0 Hnth.
  have Hρ' : inst_env Σ (map Rv (List.rev vs ++ ρ)) (List.rev ts ++ σ) ι.
    by rw map_rev_app; apply: inst_env_app Hρ; apply: Forall2_rev.
  apply: IHb _ _ _ Eb Hρ' Hcbr Hwb _ _ _.
  + have := nth_error_forallb Hnth Hbs'; rw /= length_app List.length_rev -Hlen Nat.add_comm.
    by [].
  + by move: Hcv => /= Hcv; rw forallb_rev_app Hcv Hc.
  + by move: Hfv => /= Hfv; rw forallb_rev_app Hfv Hf.
- (* forcing the argument of a projection goes wrong *)
  move=> ρ p c v Hv _ IH ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0 /= Hpc Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  have [[tc1 [Hr Hd1]] [Hcv1 Hfv1]] :=
    ok_facts_gen _ _ _ _ _ _ Hv Ec Hρ Hcl (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) Hc Hpc Hf.
  have Hred : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc1 ∥ by apply: rproj.
  exact: (IH _ Hd1 Hcv1 Hfv1).2 _ (wtr Hwt Hred).
- (* a projection of a forced cofixpoint without its field *)
  move=> ρ p c v0 v Hv _ Hfo Hnf ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0 /= Hpc Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  have [[tc1 [Hr Hd1]] [Hcv1 Hfv1]] :=
    ok_facts_gen _ _ _ _ _ _ Hv Ec Hρ Hcl (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) Hc Hpc Hf.
  have Hred : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc1 ∥ by apply: rproj.
  have [tc [Hwc Hd Hcv Hfv]] := proj_force_facts _ _ _ _ (wtr Hwt Hred) Hd1 Hcv1 Hfv1 Hfo.
  exact: proj_nofield_false Hwc Hd Hfv Hnf.
- (* a projection of a cofixpoint forced to a bare slot *)
  move=> ρ p c v0 v Hv _ Hfo Hslv ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0 /= Hpc Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  have [[tc1 [Hr Hd1]] [Hcv1 Hfv1]] :=
    ok_facts_gen _ _ _ _ _ _ Hv Ec Hρ Hcl (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) Hc Hpc Hf.
  have Hred : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc1 ∥ by apply: rproj.
  have [tc [Hwc Hd Hcv Hfv]] := proj_force_facts _ _ _ _ (wtr Hwt Hred) Hd1 Hcv1 Hfv1 Hfo.
  have [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [args [_ Htc _ _]]]]]]]] := Hwc.
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hd; subst tc.
  exact: Hsl n _ _ _ Hn Htc.
- (* the arguments of a primitive operation *)
  move=> ρ kn op args _ IH ι t σ /otr_Lprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0
    /= /andP [_ Hca] Hc Hf.
  have [Hcl [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_mkApps inst_term_const0 subst_mkApps -map_subst_inst => Hwt.
  have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
  have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
    by case: Hcl => [->|]; [left|rw PCUICClosed.closedn_mkApps => /andP [_ ?]; right].
  exact: IH _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs Hca Hc Hf.
- (* the fallback of a primitive operation on a constant that is not an
     accumulator: the code names only primitive constants that are
     ([closedK], [prim_const_ok]) *)
  move=> ρ kn op args vs _ _ Hnc ι t σ _ _ _ _ /= /andP [Hk _] _ _.
  by move: Hk; rw /prim_const_ok; case E: (ccode Σ kn) => [[m b|kn'||nu m b]|] //= _; exact: Hnc E.
- exact: not_wrong_parray_args.
- exact: not_wrong_parray_def.
- exact: not_wrong_camlprim_nil.
- exact: not_wrong_camlprim_args.
- exact: not_wrong_camlprim_stuck.
- exact: not_wrong_camlprim_param.
- exact: not_wrong_camlprim_const.
- exact: not_wrong_camlprim_slot Hslp.
- exact: not_wrong_camlprim_fix.
- (* the head of a list of arguments *)
  move=> ρ l ls Hw IH ι ts σ m [Hlen Hm] Hρ Hcl Hwts /= /andP [Hl _] Hc Hf.
  case: ts Hlen Hm Hcl Hwts => [//|t0 ts0] [Hlen] Hm Hcl Hwts.
  inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
  have Hc0 : ι = None \/ closedn #|σ| t0 by case: Hcl => [->|/= /andP [? _]]; [left|right].
  case: (Hm 0 t0 l erefl erefl) => [Et0|[_ El]]; first exact: IH _ _ _ Et0 Hρ Hc0 Hwt0 Hl Hc Hf.
  by subst l; inversion Hw.
- (* the tail of a list of arguments *)
  move=> ρ l ls _ IH ι ts σ m [Hlen Hm] Hρ Hcl Hwts /= /andP [_ Hls] Hc Hf.
  case: ts Hlen Hm Hcl Hwts => [//|t0 ts0] [Hlen] Hm Hcl Hwts.
  inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
  have Hcs : ι = None \/ forallb (closedn #|σ|) ts0 by case: Hcl => [->|/= /andP [_ ?]]; [left|right].
  have Etl : forall i, mask_keep (tl m) i = mask_keep m (S i) by case: (m) => [|? ?] [|?].
  have Hmt : margs Σ (tl m) ts0 ls.
    by split => // i a l' Ha Hl'; rw Etl; exact: Hm (S i) a l' Ha Hl'.
  exact: IH _ _ _ _ Hmt Hρ Hcs Hwts0 Hls Hc Hf.
- (* applying a constructor or a product *)
  move=> f vs Hnf; split; last by move=> n b u t0 Ef; subst f; exfalso; exact: Hnf I.
  move=> t ts D d Hden Hvs' HD _ [T HT] Hne _ _ _ _.
  have Hvs : Forall2 denote (map Rv vs) ts.
    apply: dargs_nodead_ren Hvs' HD _ => ρ n b Ef; subst f; exact: Hnf.
  clear HD Hvs'.
  have Hts : 0 < #|ts|.
    rw -(Forall2_length Hvs) length_map; case: (vs) Hne => //= *; lia.
  case: f Hnf Hden => [ρ n b|tag|tag vs'|a vs'|ρ defs i args|ρ defs i args|?|? ?] Hnf /= Hden;
    try by case: Hnf.
  + inversion Hden as [| ind c u pars mib oib cdecl ? Hi Hp Ha | | | | | |  | | | | | | | |]; subst.
    * move: HT; rw -mkApps_app => HT.
      refine (ctor_over_typed_false Σ wfΣ (prim_env HPT) Γ _ _ _ _ _ _ _ _ _ Hi _ HT).
      by rw length_app Hp Ha; lia.
    * case: ts Hts {Hvs} HT => [|a ts] /= Hts HT; first lia.
      exact: (int_app_typed_false Σ wfΣ HPT _ _ _ _ _ HT).
  + inversion Hden as [| | ind c u pars ? ts0 mib oib cdecl ? Hi Hp Ha Hpos Hvs'
                       | vd A ρ σ n b na B0 HdA Hρ Hn Hl Hb | | | |  | | | | | | | |]; subst.
    * move: HT; rw -mkApps_app => HT.
      refine (ctor_over_typed_false Σ wfΣ (prim_env HPT) Γ _ _ _ _ _ _ _ _ _ Hi _ HT).
      by rw !length_app Hp Ha -(Forall2_length Hvs') length_map; lia.
    * case: ts Hts {Hvs} HT => [|a ts] /= Hts HT; first lia.
      exact: (prod_app_typed_false Σ wfΣ (prim_env HPT) Γ _ _ _ _ _ _ HT).
    * case: ts Hts {Hvs} HT => [|a ts] /= Hts HT; first lia.
      exact: (prod_app_typed_false Σ wfΣ (prim_env HPT) Γ _ _ _ _ _ _ HT).
  + by inversion Hden.
  + exact: array_app_typed_false Hden HT Hts.
- (* applying a closure to exactly its arity *)
  move=> ρ n b vs Hlen Hw IH; split; last first.
    move=> n0 b0 u t0 [Eρ En Eb] Evs Hn Hl Hb0 Hc0 Hw0 Hc Hf; subst ρ n0 b0 vs.
    move: Hlen Hc Hf => /= Hn'; subst n => Hcb Kb.
    rw /= lift0_p in Hb0.
    have Hw1 : wt (subst [] 0 (inst_term (Some u) t0)) by rw subst_empty.
    exact: IH (Some u) t0 [] Hb0 (inst_env_nil Σ u) (or_intror Hc0) Hw1 (closedK_intro _ _ _ Hcb Kb)
      erefl erefl.
  move=> t ts D d Hden Hvs HD Hd Hwt Hne Hc Hcvs Hf Hfvs.
  move: Hc Hf => /= /andP [Hcρ Hcb] /andP [Hfρ Kb].
  have [ι [σ' [M [HM Hρ' HcM EM]]]] := clos_body_gen _ _ _ _ _ _ _ _ Hden Hlen Hvs HD Hd.
  rw -EM in Hwt.
  apply: IH _ _ _ HM Hρ' HcM Hwt _ _ _.
  + by apply: closedK_intro => //; rw length_app List.length_rev Hlen.
  + by rw forallb_rev_app Hcvs.
  + by rw forallb_rev_app Hfvs.
- (* the body of an over-applied closure *)
  move=> ρ n b vs1 vs2 Hlen Hne2 Hw IH; split; last first.
    move=> n0 b0 u t0 [_ En _] /(f_equal (@length _)); rw length_app /= => El Hn; subst n0.
    have : #|vs2| <> 0 by move/length_zero_iff_nil.
    lia.
  move=> t ts D d Hden Hvs0 HD Hd.
  move: Hvs0; rw map_app => Hvs.
  have [ts1 [ts2 [Ets [Hvs1 _]]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt Hne
    /= /andP [Hcρ Hcb]; rw forallb_app => /andP [Hcv1 Hcv2]
    /andP [Hfρ Kb]; rw forallb_app => /andP [Hfv1 Hfv2].
  have [ι [σ' [M [HM Hρ' HcM EM]]]] := clos_body_gen _ _ _ _ _ _ _ _ Hden Hlen Hvs1 HD Hd.
  move: Hwt; rw mkApps_app => Hwt.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
  rw -EM in Hwt1.
  apply: IH _ _ _ HM Hρ' HcM Hwt1 _ _ _.
  + by apply: closedK_intro => //; rw length_app List.length_rev Hlen.
  + by rw forallb_rev_app Hcv1.
  + by rw forallb_rev_app Hfv1.
- (* the result of an over-applied closure *)
  move=> ρ n b vs1 vs2 v1 Hlen Hne2 Hb1 Hw IH; split; last first.
    move=> n0 b0 u t0 [_ En _] /(f_equal (@length _)); rw length_app /= => El Hn; subst n0.
    have : #|vs2| <> 0 by move/length_zero_iff_nil.
    lia.
  move=> t ts D d Hden Hvs0 HD Hd.
  move: Hvs0; rw map_app => Hvs.
  have [ts1 [ts2 [Ets [Hvs1 Hvs2']]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt Hne
    /= /andP [Hcρ Hcb]; rw forallb_app => /andP [Hcv1 Hcv2]
    /andP [Hfρ Kb]; rw forallb_app => /andP [Hfv1 Hfv2].
  have Hvs2 : Forall2 denote (map Rv vs2) ts2.
    apply: dargs_nodead Hvs2' _ => i _; case ED: (D (#|map Rv vs1| + i)) => //.
    by move: (HD _ ED) => /= /andP [/Nat.ltb_spec0]; rw length_map; lia.
  have [ι [σ' [M [HM Hρ' HcM EM]]]] := clos_body_gen _ _ _ _ _ _ _ _ Hden Hlen Hvs1 HD Hd.
  move: Hwt; rw mkApps_app => Hwt.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
  rw -EM in Hwt1.
  have [[t1 [Ht1 Hd1]] [Hcv Hfv]] := ok_facts_gen _ _ _ _ _ _ Hb1 HM Hρ' HcM Hwt1
    ltac:(by rw forallb_rev_app Hcv1)
    ltac:(by apply: closedK_intro => //; rw length_app List.length_rev Hlen)
    ltac:(by rw forallb_rev_app Hfv1).
  rw EM in Ht1.
  have Hred2 := rappf ts2 Ht1.
  exact: IH.1 _ _ (fun _ => false) d Hd1 (dargs_Forall2 _ _ _ Hvs2)
    (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
    (wtr Hwt Hred2) Hne2 Hcv Hcv2 Hfv Hfv2.
- (* a function missing from its block *)
  move=> ρ defs i args vs Hnone; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden Hvs HD Hd0 Hwt Hne Hc Hcvs Hf Hfvs.
  have [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [_ E]]]]]]]] := denote_fix_inv _ _ _ _ _ _ Hden; subst t.
  move: Hwt; rw -mkApps_app inst_term_fix /= => /fix_wt_nth; rw nth_error_map.
  have -> : nth_error (inst_mfix ι mfix) i = None.
    by apply/nth_error_None; rw length_inst_mfix (Forall2_length Hdefs); apply/nth_error_None.
  done.
- (* a recursive argument that is neither a constructor nor an accumulator *)
  move=> ρ defs i args vs d vr Hd Hnth Hnu; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden Hvs' HD Hd0 Hwt Hne Hc Hcvs Hf Hfvs.
  case: Hwt => T HT; move: Hf => /= /andP [/andP [/andP [_ Hfargs] _] _].
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [_ E]]]]]]]] := denote_fix_inv _ _ _ _ _ _ Hden; subst t.
  have [dd [Hdd [Hrarg _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
  have [dd' [HdM [Hr' _]]] := nth_error_inst_mfix ι _ _ _ Hdd.
  have Hall : Forall2 denote (map Rv (args ++ vs)) (ts0 ++ ts).
    by rw map_app; apply: Forall2_app.
  have Hnth' : nth_error (map Rv (args ++ vs)) (lf_rarg d) = Some (Rv vr) by rw nth_error_map Hnth.
  have [a [Ha Hda]] := Forall2_nth_error_Some _ _ Hall Hnth'.
  move: HT; rw -mkApps_app inst_term_fix /= => HT.
  set M := inst_mfix ι mfix in HT.
  have Hn' : nth_error (map (map_def (subst σ0 0) (subst σ0 (#|M| + 0))) M) i =
             Some (map_def (subst σ0 0) (subst σ0 (#|M| + 0)) dd') by rw nth_error_map HdM.
  have Ha' : nth_error (ts0 ++ ts) (rarg (map_def (subst σ0 0) (subst σ0 (#|M| + 0)) dd')) = Some a.
    by rw /= Hr' Hrarg.
  have [ind [u [iargs [Hty Hfin]]]] := fix_rarg_ind Σ wfΣ (prim_env HPT) Γ _ _ _ _ _ _ Hn' Ha' HT.
  apply: (not_ind_rarg (Rv vr) a ind u iargs Hda _ _ Hty Hfin).
  + rw fixok_ren; apply: (nth_error_forallb Hnth); by rw forallb_app Hfargs Hfvs.
  + by case: (vr) Hnu.
- (* a bare slot as recursive argument: it has an applied inductive type *)
  move=> ρ defs i args vs d vr Hd Hnth Hslv; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden Hvs' HD Hd0 Hwt Hne Hc Hcvs Hf Hfvs.
  case: Hwt => T HT.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [ι [σ0 [mfix [ts0 [Hρ [Hdefs [Hargs [_ E]]]]]]]] := denote_fix_inv _ _ _ _ _ _ Hden; subst t.
  have [dd [Hdd [Hrarg _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
  have [dd' [HdM [Hr' _]]] := nth_error_inst_mfix ι _ _ _ Hdd.
  have Hall : Forall2 denote (map Rv (args ++ vs)) (ts0 ++ ts).
    by rw map_app; apply: Forall2_app.
  have Hnth' : nth_error (map Rv (args ++ vs)) (lf_rarg d) = Some (Rv vr) by rw nth_error_map Hnth.
  have [a [Ha Hda]] := Forall2_nth_error_Some _ _ Hall Hnth'.
  move: HT; rw -mkApps_app inst_term_fix /= => HT.
  set M := inst_mfix ι mfix in HT.
  have Hn' : nth_error (map (map_def (subst σ0 0) (subst σ0 (#|M| + 0))) M) i =
             Some (map_def (subst σ0 0) (subst σ0 (#|M| + 0)) dd') by rw nth_error_map HdM.
  have Ha' : nth_error (ts0 ++ ts) (rarg (map_def (subst σ0 0) (subst σ0 (#|M| + 0)) dd')) = Some a.
    by rw /= Hr' Hrarg.
  have [ind [u [iargs [Hty _]]]] := fix_rarg_ind Σ wfΣ (prim_env HPT) Γ _ _ _ _ _ _ Hn' Ha' HT.
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hda; subst a.
  exact: Hsl n _ _ _ Hn Hty.
- (* unfolding a fixpoint, with exactly as many arguments as its body *)
  move=> ρ defs i args vs d ids b vr Hd Hbody Hnth Hctor Hlen _ IH; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden Hvs' HD _ Hwt _ Hcf Hcvs
    /= /andP [/andP [/andP [Hfρ Hfargs] _] Hcd] Hfvs.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hb Hall]]]]]]]] :=
    fix_unfold_facts_gen _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
  pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
  have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall) length_map Hlen.
  have Hρ' : inst_env Σ (map Rv (List.rev (args ++ vs) ++ fix_env ρ defs)) (List.rev ts' ++ σ') ι.
    by rw map_rev_app; apply: inst_env_app Hσ'; apply: Forall2_rev.
  have Hc' : ι = None \/ closedn #|List.rev ts' ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
    case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
  rw -subst_saturate_inst Hn' in Hwt'.
  have [Hce [Hfe Hcb]] := fix_env_facts _ _ _ _ _ _ _ Hcf Hfρ Hcd Hd Hbody.
  have Hcargs : forallb codeok args by move: Hcf => /= /andP [_ ->].
  apply: IH _ _ _ Hb Hρ' Hc' Hwt' _ _ _.
  + by rw length_app List.length_rev Hlen.
  + by rw forallb_rev_app forallb_app Hcargs Hcvs Hce.
  + by rw forallb_rev_app forallb_app Hfargs Hfvs Hfe.
- (* the body of an over-applied fixpoint *)
  move=> ρ defs i args vs vs1 vs2 d ids b vr Hd Hbody Hnth Hctor Heq Hlen1 Hne2 _ IH; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden Hvs'
    HD _ Hwt _ Hcf Hcvs /= /andP [/andP [/andP [Hfρ Hfargs] _] Hcd] Hfvs.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hb Hall]]]]]]]] :=
    fix_unfold_facts_gen _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
  pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
  move: Hall; rw Heq map_app => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
  have Hn' : #|ts1| = #|vs1| by rw -(Forall2_length Hvs1) length_map.
  have Hρ' : inst_env Σ (map Rv (List.rev vs1 ++ fix_env ρ defs)) (List.rev ts1 ++ σ') ι.
    by rw map_rev_app; apply: inst_env_app Hσ'; apply: Forall2_rev.
  have Hc' : ι = None \/ closedn #|List.rev ts1 ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
    case: Hc0 => [->|Hc0]; [by left|right].
    rw length_app List.length_rev Hn' Hlen1; exact: closedn_lift_rels.
  rw mkApps_app in Hwt'.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt'.
  rw -subst_saturate_inst Hn' Hlen1 in Hwt1.
  have [Hce [Hfe Hcb]] := fix_env_facts _ _ _ _ _ _ _ Hcf Hfρ Hcd Hd Hbody.
  have Hcargs : forallb codeok args by move: Hcf => /= /andP [_ ->].
  have /andP [Hcv1 _] : forallb codeok vs1 && forallb codeok vs2.
    by rw -forallb_app -Heq forallb_app Hcargs Hcvs.
  have /andP [Hfv1 _] : forallb fixok vs1 && forallb fixok vs2.
    by rw -forallb_app -Heq forallb_app Hfargs Hfvs.
  apply: IH _ _ _ Hb Hρ' Hc' Hwt1 _ _ _.
  + by rw length_app List.length_rev Hlen1.
  + by rw forallb_rev_app Hcv1 Hce.
  + by rw forallb_rev_app Hfv1 Hfe.
- (* the result of an over-applied fixpoint *)
  move=> ρ defs i args vs vs1 vs2 d ids b vr v1 Hd Hbody Hnth Hctor Heq Hlen1 Hne2 Hb1 _ IH
   ; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden Hvs' HD _ Hwt _ Hcf Hcvs /= /andP [/andP [/andP [Hfρ Hfargs] _] Hcd] Hfvs.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hb Hall]]]]]]]] :=
    fix_unfold_facts_gen _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
  pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
  move: Hall; rw Heq map_app => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
  have Hn' : #|ts1| = #|vs1| by rw -(Forall2_length Hvs1) length_map.
  have Hρ' : inst_env Σ (map Rv (List.rev vs1 ++ fix_env ρ defs)) (List.rev ts1 ++ σ') ι.
    by rw map_rev_app; apply: inst_env_app Hσ'; apply: Forall2_rev.
  have Hc' : ι = None \/ closedn #|List.rev ts1 ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
    case: Hc0 => [->|Hc0]; [by left|right].
    rw length_app List.length_rev Hn' Hlen1; exact: closedn_lift_rels.
  rw mkApps_app in Hwt'.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt'.
  rw -subst_saturate_inst Hn' Hlen1 in Hwt1.
  have [Hce [Hfe Hcb]] := fix_env_facts _ _ _ _ _ _ _ Hcf Hfρ Hcd Hd Hbody.
  have Hcargs : forallb codeok args by move: Hcf => /= /andP [_ ->].
  have /andP [Hcv1 Hcv2] : forallb codeok vs1 && forallb codeok vs2.
    by rw -forallb_app -Heq forallb_app Hcargs Hcvs.
  have /andP [Hfv1 Hfv2] : forallb fixok vs1 && forallb fixok vs2.
    by rw -forallb_app -Heq forallb_app Hfargs Hfvs.
  have [[t1 [Ht1 Hd1]] [Hcv Hfv]] := ok_facts_gen _ _ _ _ _ _ Hb1 Hb Hρ' Hc' Hwt1
    ltac:(by rw forallb_rev_app Hcv1 Hce) ltac:(by rw length_app List.length_rev Hlen1)
    ltac:(by rw forallb_rev_app Hfv1 Hfe).
  rw -Hlen1 -Hn' subst_saturate_inst in Ht1.
  have Hred2 := rappf ts2 Ht1.
  exact: IH.1 _ _ (fun _ => false) d0 Hd1 (dargs_Forall2 _ _ _ Hvs2)
    (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
    (wtr Hwt' Hred2) Hne2 Hcv Hcv2 Hfv Hfv2.
- (* an applied cofixpoint: no cofixpoint [i] in the block *)
  move=> ρ defs i args vs Hnone; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden _ _ _ Hwt _ _ _ _ _.
  have [ty [bd [Hn _]]] := cofix_value_facts Σ wfΣ HPT Γ _ _ _ _ _ _ Hden Hwt.
  by rw Hnone in Hn.
- (* a cofixpoint applied beyond the arity of its body *)
  move=> ρ defs i args vs ty bd ids b Hn Hb Hlt; split; last by move=> ? ? ? ? E; discriminate E.
  move=> t ts D d0 Hden Hvs HD Hd0 Hwt Hne Hc Hcvs Hf Hfvs.
  exact: cofix_over_arity Hn Hb Hlt Hden Hvs HD Hd0 Hwt Hne Hc Hcvs Hf Hfvs.
- (* forcing: no cofixpoint [i] in the block *)
  move=> ρ defs i args Hnone t Hden _ _.
  have Hw : wt t -> False.
    move=> Hwt; have [ty [bd [Hn _]]] := cofix_value_facts Σ wfΣ HPT Γ _ _ _ _ _ [] Hden Hwt.
    by rw Hnone in Hn.
  split => [ci p brs Hwt|p Hwt]; apply: Hw.
  + exact: (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
  + exact: (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt).
- (* forcing with a number of arguments that is not the one of the body:
     a matched or projected term has an applied inductive type *)
  move=> ρ defs i args ty bd ids b Hn Hb Hneq t Hden _ Hf.
  have Hw ind u iargs : Σ ;;; Γ |-x t : mkApps (tInd ind u) iargs -> False.
    by move=> HT; apply: Hneq; exact: cofix_forced_arity Hden HT Hn Hb.
  split => [ci p brs /case_scrut_ind [u [iargs [HT]]]
           |p [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [iargs [_ HT _ _]]]]]]]]];
    exact: Hw HT.
- (* the body of a forced cofixpoint *)
  move=> ρ defs i args ty bd ids b Hd Hbody Hlen _ IH t Hden Hc Hf.
  have [ι [t0 [σ [Hb Hρ' Hcl0 [Hcl Hce Hfe] HC HP]]]] :=
    cofix_force_step_gen _ _ _ _ _ _ _ _ _ Hden Hc Hf Hd Hbody Hlen.
  by split => [ci p brs /HC [Hws _]|p /HP [Hws _]]; exact: IH _ _ _ Hb Hρ' Hcl0 Hws Hcl Hce Hfe.
- (* forcing the value of the body *)
  move=> ρ defs i args ty bd ids b v Hd Hbody Hlen He _ IH t Hden Hc Hf.
  have [ι [t0 [σ [Hb Hρ' Hcl0 [Hcl Hce Hfe] HC HP]]]] :=
    cofix_force_step_gen _ _ _ _ _ _ _ _ _ Hden Hc Hf Hd Hbody Hlen.
  split => [ci p brs /HC [Hws Hnx]|p /HP [Hws Hnx]];
    have [[t1 [Ht1 Hd1]] [Hcv Hfv]] := ok_facts_gen _ _ _ _ _ _ He Hb Hρ' Hcl0 Hws Hce Hcl Hfe.
  + exact: (IH _ Hd1 Hcv Hfv).1 _ _ _ (Hnx _ Ht1).
  + exact: (IH _ Hd1 Hcv Hfv).2 _ (Hnx _ Ht1).
Qed.

Lemma not_wrong_gen (sl : nat -> Prop)
  (Hsl : forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False)
  (Hslp : forall n k cb tag ui args A, sl n -> declared_constant Σ k cb ->
     primitive_invariants tag cb -> Σ ;;; Γ |-x tRel (g n) : A ->
     ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) :
  (forall ρ l, wrong sl ρ l ->
     forall ι t σ, otr t l -> inst_env Σ (map Rv ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) ->
     closedK #|ρ| l -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall ρ ls, wrong_args sl ρ ls ->
     forall ι ts σ m, margs Σ m ts ls -> inst_env Σ (map Rv ρ) σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     forallb (closedK #|ρ|) ls -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall f vs, wrong_apply sl f vs ->
     forall t ts D d, denote (Rv f) t -> dargs Σ D (map Rv vs) ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     vs <> [] -> codeok f -> forallb codeok vs -> fixok f -> forallb fixok vs -> False) /\
  (forall v, wrong_force sl v ->
     forall t, denote (Rv v) t -> codeok v -> fixok v ->
     (forall ci p brs, wt (tCase ci p t brs) -> False) /\ (forall p, wt (tProj p t) -> False)).
Proof.
have [H1 [H2 [H3 H4]]] := not_wrong_gen_all sl Hsl Hslp.
by split => //; split => //; split => // f vs /H3 [].
Qed.

(** [not_wrong_gen] on the application and the forcing of values built
    in an instance ([has_inst]). *)
Lemma not_wrong_inst_sl4 (sl : nat -> Prop)
  (Hsl : forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False)
  (Hslp : forall n k cb tag ui args A, sl n -> declared_constant Σ k cb ->
     primitive_invariants tag cb -> Σ ;;; Γ |-x tRel (g n) : A ->
     ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) :
  (forall f vs, wrong_apply sl f vs -> has_inst f ->
     forall t ts D d, denote (Rv f) t -> dargs Σ D (map Rv vs) ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     vs <> [] -> codeok f -> forallb codeok vs -> fixok f -> forallb fixok vs -> False) /\
  (forall v, wrong_force sl v -> has_inst v ->
     forall t, denote (Rv v) t -> codeok v -> fixok v ->
     (forall ci p brs, wt (tCase ci p t brs) -> False) /\ (forall p, wt (tProj p t) -> False)).
Proof.
have [_ [_ [H3 H4]]] := not_wrong_gen sl Hsl Hslp.
by split => [f vs Hw _|v Hw _]; [exact: H3 | exact: H4].
Qed.

Lemma not_wrong_all_sl4 (sl : nat -> Prop)
  (Hsl : forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False)
  (Hslp : forall n k cb tag ui args A, sl n -> declared_constant Σ k cb ->
     primitive_invariants tag cb -> Σ ;;; Γ |-x tRel (g n) : A ->
     ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) :
  (forall ρ l, wrong sl ρ l ->
     forall t σ, otr t l -> Forall2 denote (map Rv ρ) σ -> wt (subst σ 0 t) ->
     closedK #|ρ| l -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall ρ ls, wrong_args sl ρ ls ->
     forall ts σ m, margs Σ m ts ls -> Forall2 denote (map Rv ρ) σ ->
     Forall wt (map (subst σ 0) ts) ->
     forallb (closedK #|ρ|) ls -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall f vs, wrong_apply sl f vs ->
     forall t ts D d, denote (Rv f) t -> dargs Σ D (map Rv vs) ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     vs <> [] -> codeok f -> forallb codeok vs -> fixok f -> forallb fixok vs -> False) /\
  (forall v, wrong_force sl v ->
     forall t, denote (Rv v) t -> codeok v -> fixok v ->
     (forall ci p brs, wt (tCase ci p t brs) -> False) /\ (forall p, wt (tProj p t) -> False)).
Proof.
have [H1 [H2 H34]] := not_wrong_gen sl Hsl Hslp.
split; first by move=> ρ l Hw t σ Ht Hρ; exact: H1 _ _ Hw None t σ Ht Hρ (or_introl erefl).
split => //.
by move=> ρ ls Hw ts σ m Hm Hρ; exact: H2 _ _ Hw None ts σ m Hm Hρ (or_introl erefl).
Qed.

Lemma not_wrong_all_sl (sl : nat -> Prop)
  (Hsl : forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False)
  (Hslp : forall n k cb tag ui args A, sl n -> declared_constant Σ k cb ->
     primitive_invariants tag cb -> Σ ;;; Γ |-x tRel (g n) : A ->
     ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) :
  (forall ρ l, wrong sl ρ l ->
     forall t σ, otr t l -> Forall2 denote (map Rv ρ) σ -> wt (subst σ 0 t) ->
     closedK #|ρ| l -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall ρ ls, wrong_args sl ρ ls ->
     forall ts σ m, margs Σ m ts ls -> Forall2 denote (map Rv ρ) σ ->
     Forall wt (map (subst σ 0) ts) ->
     forallb (closedK #|ρ|) ls -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall f vs, wrong_apply sl f vs ->
     forall t ts D d, denote (Rv f) t -> dargs Σ D (map Rv vs) ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     vs <> [] -> codeok f -> forallb codeok vs -> fixok f -> forallb fixok vs -> False).
Proof. by have [? [? [? _]]] := not_wrong_all_sl4 sl Hsl Hslp. Qed.

(** Without slots. *)
Lemma not_wrong_all :
  (forall ρ l, wrong noslot ρ l ->
     forall t σ, otr t l -> Forall2 denote (map Rv ρ) σ -> wt (subst σ 0 t) ->
     closedK #|ρ| l -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall ρ ls, wrong_args noslot ρ ls ->
     forall ts σ, Forall2 otr ts ls -> Forall2 denote (map Rv ρ) σ ->
     Forall wt (map (subst σ 0) ts) ->
     forallb (closedK #|ρ|) ls -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall f vs, wrong_apply noslot f vs ->
     forall t ts, denote (Rv f) t -> Forall2 denote (map Rv vs) ts -> wt (mkApps t ts) ->
     vs <> [] -> codeok f -> forallb codeok vs -> fixok f -> forallb fixok vs -> False).
Proof.
have [H1 [H2 H3]] := not_wrong_all_sl noslot (fun n _ _ _ (H : noslot n) _ => H)
  (fun n _ _ _ _ _ _ (H : noslot n) _ _ _ _ => H).
split; first exact: H1.
split; first by move=> ρ ls Hw ts σ Hts; exact: (H2 _ _ Hw ts σ [] (margs_of_Forall2 _ _ _ _ Hts)).
move=> f vs Hw t ts Hf Hvs.
exact: (H3 _ _ Hw t ts (fun _ => false) (tRel 0) Hf (dargs_Forall2 _ _ _ Hvs)
  (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))).

Qed.

End NotWrong.

(** ** Slots of a block of fixpoints

    The slots of [Vm.reduce_fix]'s copy of a block of fixpoints are the
    functions of the block. Their types are products (every body of a
    fixpoint is an abstraction, [wf_fixpoint]), never applied inductive
    types: this discharges the hypothesis of [not_wrong_all_sl]. *)

(** The variable [x] of [Γ] has a type that a product is a subtype of
    (in the cumulativity extended with the primitive rules, RewMeta.v). *)
Definition prod_decl {cf : checker_flags} (Σ : global_env_ext) (Γ : context) (x : nat) : Prop :=
  exists decl na A B, nth_error Γ x = Some decl /\
    ∥ ws_cumul_pb_x (R := prim_rules) Cumul Σ Γ (tProd na A B) (lift0 (S x) (decl_type decl)) ∥.

Section ProdDecl.
Context {cf : checker_flags} {MB : rew_meta prim_rules}.

Lemma prod_decl_not_ind (Σ : global_env_ext) Γ x ind u iargs :
  wf Σ -> prim_table_wf Σ -> prod_decl Σ Γ x ->
  Σ ;;; Γ |-x tRel x : mkApps (tInd ind u) iargs -> False.
Proof.
move=> wfΣ HPT [decl [na [A [B [Hd [Hc]]]]]] /(rmb_inversion_Rel MB Σ (wfΣ := wfΣ) _ _ _ HPT)
  [decl' [Hwf Hd' Hc']].
move: Hd'; rw Hd => -[E]; subst decl'.
have Ht : Σ ;;; Γ |-x tRel x : lift0 (S x) (decl_type decl) := @typeg_Rel _ cumulx Σ Γ x decl Hwf Hd.
have Hc2 := rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Ht Hc Hc'.
exact: (rmb_prod_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HPT Hc2).
Qed.

(** Weakening: [Γ''] inserted below the variables of [Γ'], [x] not one
    of them. *)
Lemma prod_decl_weaken (Σ : global_env_ext) Γ Γ' Γ'' x : wf Σ -> prim_table_wf Σ ->
  is_closed_context (Γ ,,, Γ'') -> #|Γ'| <= x ->
  prod_decl Σ (Γ ,,, Γ') x -> prod_decl Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ') (#|Γ''| + x).
Proof.
move=> wfΣ HPT Hcl Hx [decl [na [A [B [Hd [Hc]]]]]].
have Hw := rmb_weakening_ws_cumul MB Σ (wfΣ := wfΣ) _ _ _ Γ'' _ _ HPT Hc Hcl.
exists decl, na, (lift #|Γ''| #|Γ'| A), (lift #|Γ''| (S #|Γ'|) B); split.
- have E : nth_error (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ') (#|Γ''| + x) =
           nth_error Γ (x - #|Γ'|).
    rw nth_error_app_context_ge; rw ?lift_context_length; try lia.
    rw nth_error_app_context_ge; try lia.
    by have -> : #|Γ''| + x - #|Γ'| - #|Γ''| = x - #|Γ'| by lia.
  by rw E -nth_error_app_context_ge.
- constructor; move: Hw; rw /= simpl_lift; try lia.
  by rw -Nat.add_succ_r.
Qed.

Lemma prod_decl_app (Σ : global_env_ext) Γ Δ x :
  wf Σ -> prim_table_wf Σ -> is_closed_context (Γ ,,, Δ) -> prod_decl Σ Γ x ->
  prod_decl Σ (Γ ,,, Δ) (#|Δ| + x).
Proof.
by move=> wfΣ HPT HΓΔ; apply: (prod_decl_weaken Σ Γ [] Δ x wfΣ HPT HΓΔ (Nat.le_0_l x)).
Qed.

Lemma fix_slots_prod (Σ : global_env_ext) Γ mfix i T j :
  wf Σ -> prim_table_wf Σ -> Σ ;;; Γ |-x tFix mfix i : T -> j < #|mfix| ->
  prod_decl Σ (Γ ,,, fix_context mfix) j.
Proof.
move=> wfΣ HPT /(rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [decl [_ _ _ Hbodies Hwf _]] Hj.
have [d Hd] : exists d, nth_error mfix (#|mfix| - S j) = Some d.
  case E: nth_error => [d|]; first by exists d.
  by move/nth_error_None: E; lia.
have Hlam : isLambda (dbody d).
  move: Hwf; rw /wf_fixpoint /wf_fixpoint_gen => /andP [/forallb_All Hl _].
  exact: All_nth_error _ _ _ _ _ Hl Hd.
have Hb : Σ ;;; Γ ,,, fix_context mfix |-x dbody d : lift0 #|fix_context mfix| (dtype d).
  exact: (All_nth_error _ _ _ _ _ Hbodies Hd).1.
move: Hlam Hb; case: (dbody d) => // na A b _
  /(rmb_inversion_Lambda MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT) [B [_ _ Hc]].
exists (vass (dname d) (lift0 (#|mfix| - S j) (dtype d))), na, A, B; split.
- rw nth_error_app_context_lt ?fix_context_length // /fix_context nth_error_rev_inv;
    first by rw mapi_length.
  by rw mapi_length nth_error_mapi Hd.
- constructor; rw /= simpl_lift; [lia|lia|].
  by move: Hc; rw fix_context_length; have -> : S j + (#|mfix| - S j) = #|mfix| by lia.
Qed.

(** The hypothesis of [not_wrong_all_sl] for the renaming of levels into
    the variables of [Ξ]. *)
Lemma slots_Hsl (Σ : global_env_ext) Ξ (sl : nat -> Prop) :
  wf Σ -> prim_table_wf Σ -> (forall m, sl m -> m < #|Ξ| /\ prod_decl Σ Ξ (#|Ξ| - S m)) ->
  forall n ind u iargs, sl n -> Σ ;;; Ξ |-x tRel (#|Ξ| - S n) : mkApps (tInd ind u) iargs -> False.
Proof.
by move=> wfΣ HPT H n ind u iargs /H [_ Hp]; apply: (prod_decl_not_ind Σ _ _ _ _ _ wfΣ HPT Hp).
Qed.

(** The same for the types of the arrays' tested arguments: no slot has
    the type of an axiom. *)
Lemma slots_Hslp (Σ : global_env_ext) Ξ (sl : nat -> Prop) :
  wf Σ -> prim_table_wf Σ -> (forall m, sl m -> m < #|Ξ| /\ prod_decl Σ Ξ (#|Ξ| - S m)) ->
  forall n k cb tag ui args A, sl n -> declared_constant Σ k cb -> primitive_invariants tag cb ->
  Σ ;;; Ξ |-x tRel (#|Ξ| - S n) : A -> ws_cumul_pb_x Conv Σ Ξ (mkApps (tConst k ui) args) A -> False.
Proof.
move=> wfΣ HPT H n k cb tag ui args A /H [_ [decl [na [P [B [Hd [Hc]]]]]]] Hdk Hinv Hx HA.
have [decl' [Hwf Hd' Hc']] := rmb_inversion_Rel MB Σ (wfΣ := wfΣ) _ _ _ HPT Hx.
move: Hd'; rw Hd => -[E]; subst decl'.
have Ht : Σ ;;; Ξ |-x tRel (#|Ξ| - S n) : lift0 (S (#|Ξ| - S n)) (decl_type decl) :=
  @typeg_Rel _ cumulx Σ Ξ _ decl Hwf Hd.
have Hc2 := rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Ht Hc Hc'.
have [na' [P' [B' [Hr _ _ _]]]] := rmb_Prod_l_inv MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hc2.
exact: (SimTyped.axiom_conv_other Σ wfΣ HPT Ξ _ _ _ _ _ _ _ _ Hdk Hinv Hx HA Hr
  (SimTyped.oh_prod _ _ _ _ _)).
Qed.

End ProdDecl.

(** ** Main theorems *)

Lemma forallb_wf_closed n ls :
  Forall (fun l => forall n, wf_lam n l -> closedL n l) ls ->
  forallb (wf_lam n) ls -> forallb (closedL n) ls.
Proof. by move=> H; apply: forallb_impl_Forall; apply: (Forall_impl H) => l Hl; apply: Hl. Qed.

(** The side conditions of the compiler include scoping. *)
Lemma wf_lam_closedL l : forall n, wf_lam n l -> closedL n l.
Proof.
elim/lambda_ind_decompose: l => /=.
- done.
- by move=> ids b IH n /andP [_ H]; rw Nat.add_comm; apply: IH.
- by move=> f args IHf IHa n /andP [/andP [_ Hf] Ha]; rw IHf //= forallb_wf_closed.
- done.
- by move=> tag args IH n /andP [_ H]; apply: forallb_wf_closed.
- move=> ci pt sc brs IHpt IHsc IHc IHb n
    /andP [/andP [/andP [/andP [/andP [/andP [Hsc _] _] Hcs] Hbs] Hpt] _].
  rw IHpt // IHsc // forallb_wf_closed //=.
  apply: forallb_impl_Forall Hbs; apply: (Forall_impl IHb) => -[ids b] /= H Hw.
  by rw Nat.add_comm; apply: H.
- done.
- done.
- by move=> d c IHd IHc n /andP [Hd Hc]; rw IHd // IHc.
- by move=> na d b IHd IHb n /andP [Hd Hb]; rw IHd // IHb.
- done.
- move=> init defs IH n /andP [/andP [_ H] _].
  apply: forallb_impl_Forall H; apply: (Forall_impl IH) => -[r ty bd] /= [Hty [Hbd _]]
    /andP [H1 H2].
  by rw Hty // Nat.add_comm Hbd.
- by move=> p c IHc n /andP [_ Hc]; apply: IHc.
- move=> init defs IH n /andP [_ H].
  apply: forallb_impl_Forall H; apply: (Forall_impl IH) => -[ty bd] /= [Hty [Hbd _]]
    /andP [H1 H2].
  by rw Hty // Nat.add_comm Hbd.
- done.
- done.
- by move=> kn op args IH n /andP [_ H]; apply: forallb_wf_closed.
- by move=> args def IH IHd n /andP [H Hd]; rw forallb_wf_closed // IHd.
- by move=> kn u op args IH n /andP [/andP [_ H] _]; apply: forallb_wf_closed.
Qed.

Lemma fixok_fresh G k n : forallb (fixok G) (fresh k n).
Proof. by elim: n k => //= n IH k; rw IH. Qed.

Lemma codeok_fresh k n : forallb codeok (fresh k n).
Proof. by elim: n k => //= n IH k; rw IH. Qed.

Section Main.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (HPT : prim_table_wf Σ).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** The table of compiled bodies of [Σ]: code for the bodies of the
    constants, naming only constants that evaluate ([consts_ok]); for the
    translation, its aliases unfold and it erases no argument. *)
Context (Hcc : ccode_sound Σ)
  (Hccons : consts_bodies (ccode Σ))
  (Halias : alias_ok Σ (ccode Σ)) (Hmk : masks_ok Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Local Abbreviation wrong := (wrong (ccode Σ)).
Local Abbreviation wrong_apply := (wrong_apply (ccode Σ)).
Local Abbreviation fixok := (fixok (ccode Σ)).

(** L1 progress, for an environment whose values, renamed by [g], denote
    the substitution [σ], with slots [sl] whose variables do not have an
    applied inductive type nor the type of an axiom (e.g. [slots_Hsl],
    [slots_Hslp]). *)
Theorem not_wrong_ren_sl sl g Γ ρ l t σ T :
  (forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False) ->
  (forall n k cb tag ui args A, sl n -> declared_constant Σ k cb -> primitive_invariants tag cb ->
     Σ ;;; Γ |-x tRel (g n) : A -> ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) ->
  otr Σ t l -> Forall2 (denote Σ) (map (ren_val g) ρ) σ -> Σ ;;; Γ |-x subst σ 0 t : T ->
  closedL #|ρ| l -> consts_ok (ccode Σ) l -> forallb codeok ρ -> forallb fixok ρ ->
  ~ wrong sl ρ l.
Proof.
move=> Hsl Hslp Ht Hρ HT Hc Hk Hco Hf Hw.
exact: (not_wrong_all_sl Σ wfΣ HPT Γ g Hcc Hmk Hccons sl Hsl Hslp).1 _ _ Hw _ _ Ht Hρ (iswelltyped_x HT)
  (closedK_intro _ _ _ Hc Hk) Hco Hf.
Qed.

(** The same for code run in the instance [ι]. *)
Theorem not_wrong_inst_ren_sl sl g Γ ρ l ι t σ T :
  (forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False) ->
  (forall n k cb tag ui args A, sl n -> declared_constant Σ k cb -> primitive_invariants tag cb ->
     Σ ;;; Γ |-x tRel (g n) : A -> ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) ->
  otr Σ t l -> inst_env Σ (map (ren_val g) ρ) σ ι -> (ι = None \/ closedn #|σ| t) ->
  Σ ;;; Γ |-x subst σ 0 (inst_term ι t) : T ->
  closedL #|ρ| l -> consts_ok (ccode Σ) l -> forallb codeok ρ -> forallb fixok ρ ->
  ~ wrong sl ρ l.
Proof.
move=> Hsl Hslp Ht Hρ Hic HT Hc Hk Hco Hf Hw.
exact: (not_wrong_gen Σ wfΣ HPT Γ g Hcc Hmk Hccons sl Hsl Hslp).1 _ _ Hw _ _ _ Ht Hρ Hic (iswelltyped_x HT)
  (closedK_intro _ _ _ Hc Hk) Hco Hf.
Qed.

(** The same for the application of values. *)
Theorem not_wrong_apply_ren_sl sl g Γ f vs t ts :
  (forall n ind u iargs, sl n -> Σ ;;; Γ |-x tRel (g n) : mkApps (tInd ind u) iargs -> False) ->
  (forall n k cb tag ui args A, sl n -> declared_constant Σ k cb -> primitive_invariants tag cb ->
     Σ ;;; Γ |-x tRel (g n) : A -> ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> False) ->
  denote Σ (ren_val g f) t -> Forall2 (denote Σ) (map (ren_val g) vs) ts ->
  welltyped_x Σ Γ (mkApps t ts) -> vs <> [] -> codeok f -> forallb codeok vs -> fixok f ->
  forallb fixok vs -> ~ wrong_apply sl f vs.
Proof.
move=> Hsl Hslp Hf Hvs Hwt Hne Hcf Hcvs Hff Hfvs Hw.
exact: (not_wrong_all_sl Σ wfΣ HPT Γ g Hcc Hmk Hccons sl Hsl Hslp).2.2 _ _ Hw _ _ (fun _ => false) (tRel 0) Hf
  (dargs_Forall2 _ _ _ Hvs) (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
  Hwt Hne Hcf Hcvs Hff Hfvs.
Qed.

(** Without slots. *)
Theorem not_wrong_ren g Γ ρ l t σ T :
  otr Σ t l -> Forall2 (denote Σ) (map (ren_val g) ρ) σ -> Σ ;;; Γ |-x subst σ 0 t : T ->
  closedL #|ρ| l -> consts_ok (ccode Σ) l -> forallb codeok ρ -> forallb fixok ρ ->
  ~ wrong noslot ρ l.
Proof.
exact: not_wrong_ren_sl (fun n _ _ _ (H : noslot n) _ => H)
  (fun n _ _ _ _ _ _ (H : noslot n) _ _ _ _ => H).
Qed.

(** L1 progress: code for a well-typed term does not go wrong. *)
Theorem not_wrong_typed Γ ρ l t σ T :
  otr Σ t l -> Forall2 (denote Σ) ρ σ -> Σ ;;; Γ |-x subst σ 0 t : T ->
  closedL #|ρ| l -> consts_ok (ccode Σ) l -> forallb codeok ρ -> forallb fixok ρ ->
  ~ wrong noslot ρ l.
Proof. by move=> Ht Hρ; apply: (not_wrong_ren id) Ht _; rw map_ren_val_id. Qed.

(** The code the VM runs for a well-typed term, in the environment of the
    free variables of its context ([Conv.rel_env]), does not go wrong. *)
Theorem vm_not_wrong_x Γ t T lam :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> Σ ;;; Γ |-x t : T -> consts_ok (ccode Σ) lam ->
  ~ wrong noslot (rel_env #|Γ|) lam.
Proof.
move=> El0 HT Hk.
have El := vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_x_insts_ok _ wfΣ _ _ _ HT) El0.
have Hc : closedn #|Γ| t.
  rw -is_open_term_closedn.
  exact: (typing_x_open_term (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ HT).
have Ht : subst (List.rev (rels #|Γ|)) 0 t = t.
  by have := subst_ids_lift #|Γ| 0 t; rw /= (lift_closed _ _ _ Hc).
have Hρ : Forall2 (denote Σ) (map (reindex #|Γ|) (rel_env #|Γ|)) (List.rev (rels #|Γ|)).
  by apply/Forall2_den_reindex; apply: Forall2_rev; exact: (den_fresh Σ 0 #|Γ|).
apply: (not_wrong_ren (fun l => #|Γ| - S l) Γ _ _ t _ T El Hρ).
- rw Ht; exact: HT.
- by rw /rel_env List.length_rev length_fresh; exact: otr_closedn Σ wfΣ _ _ _ El Hc.
- exact: Hk.
- by rw /rel_env forallb_rev codeok_fresh.
- by rw /rel_env forallb_rev fixok_fresh.
Qed.

(** The same for a term typed by MetaRocq. *)
Theorem vm_not_wrong Γ t T lam :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> Σ ;;; Γ |- t : T -> consts_ok (ccode Σ) lam ->
  ~ wrong noslot (rel_env #|Γ|) lam.
Proof.
move=> El HT; apply: (vm_not_wrong_x Γ t T lam El).
exact: (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ HT).
Qed.

(** The same in the empty environment, for code scoped by it (for
    instance [wf_lam 0 lam], [wf_lam_closedL]). *)
Theorem vm_not_wrong_nil Γ t T lam :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> Σ ;;; Γ |- t : T -> closedL 0 lam ->
  consts_ok (ccode Σ) lam -> ~ wrong noslot [] lam.
Proof.
move=> El0 HT0 Hc Hk.
have El := vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_insts_ok _ wfΣ _ _ _ HT0) El0.
pose proof (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ HT0) as HT.
apply: (not_wrong_typed Γ [] lam t [] T El (Forall2_nil _)) => //.
rw subst_empty; exact: HT.
Qed.

End Main.

End PrimTable.
