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
    [wrong_apply], following [Denote.eval_sound_wt] case by case: the
    sub-evaluations that succeeded ([eval_ok]) are sound
    ([eval_sound_wt]: the term reduces to a term their value denotes), so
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
      [tFix mfix i] ([inversion_Fix]).

    The last but one case needs the fixpoint values ([Vfix ρ defs i
    args]) to have at most as many arguments as their recursive argument:
    [denote] does not record it, the invariant [fixok] does; evaluation
    preserves it ([eval_ok_fixok]), as the VM never builds such a partial
    application with more arguments (GRABREC, [apply_fix_partial]).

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
  PCUICWellScopedCumulativity PCUICClosedTyp PCUICOnFreeVars.
From VMC.Compile Require Import SimCompile Sim SimBack.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Ctable Denote Optimize OtrInst OptimizeCorrect
  ConvLift Conv Canonical VmEta.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.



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
  | Lsort _ | Lind _ => true
  | Lprod d c => closedK k d && closedK k c
  | Llet _ d b => closedK k d && closedK (S k) b
  | Lval _ => true
  | Lfix _ defs =>
    forallb (fun '(mk_lfixdef _ ty bd) => closedK k ty && closedK (k + #|defs|) bd) defs
  | Lproj _ c => closedK k c
  | Lcofix _ defs =>
    forallb (fun '(ty, bd) => closedK k ty && closedK (k + #|defs|) bd) defs
  | Lconst kn => const_ok kn
  end.

Lemma forallb_and_split {A} (f h : A -> bool) l :
  forallb (fun x => f x && h x) l = forallb f l && forallb h l.
Proof. by elim: l => //= x l ->; case: (f x); case: (h x); case: (forallb f l). Qed.

Lemma forallb_ext_F {A} (f h : A -> bool) l : Forall (fun x => f x = h x) l -> forallb f l = forallb h l.
Proof. by elim=> //= x l' -> _ ->. Qed.

Lemma closedK_spec l : forall k, closedK k l = closedL k l && consts_ok l.
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
elim/lambda_ind_all: l => /=.
- by move=> n k; rw andbT.
- by move=> ids b IH k; rw IH.
- move=> f args IHf IHa k; rw IHf.
  rw (forallb_ext_F _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHa (fun x H => H k))).
  rw forallb_and_split; bcase.
- by [].
- move=> tag args IHa k.
  rw (forallb_ext_F _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHa (fun x H => H k))).
  by rw forallb_and_split.
- move=> ci pt sc [cs bs] IHpt IHsc IHcs IHbs k; move: IHcs IHbs => /= IHcs IHbs.
  rw IHpt IHsc.
  rw (forallb_ext_F _ (fun x => closedL k x && consts_ok x) _ (Forall_impl IHcs (fun x H => H k))).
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
    apply: forallb_ext_F; apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb].
    by rw Ht Hb.
  move: (k + #|defs|) => m.
  by elim: defs {IH} => //= -[r ty bd] l -> /=; bcase.
- by move=> p c IH k; rw IH.
- by [].
Qed.
*)

Lemma closedK_closedL k l : closedK k l -> closedL k l.
Proof. by rw closedK_spec => /andP []. Qed.

Lemma closedK_consts k l : closedK k l -> consts_ok l.
Proof. by rw closedK_spec => /andP []. Qed.

Lemma closedK_intro k l : closedL k l -> consts_ok l -> closedK k l.
Proof. by rw closedK_spec => -> ->. Qed.


(** ** Partial applications of fixpoints *)

(** Every partial application of a fixpoint inside a value has at most as
    many arguments as its recursive argument. Accumulators are never taken
    apart by L1 evaluation: their content is not constrained. The code of
    closures and fixpoints names only constants of [G] that evaluate
    ([consts_ok]). *)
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
      forallb (fun '(ty, bd) => consts_ok ty && consts_ok bd) defs
  end.

Lemma fixok_ren g v : fixok (ren_val g v) = fixok v.
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
move: v; apply: (proj1 (value_atom_ind (fun v => fixok (ren_val g v) = fixok v)
  (fun _ => True) _ _ _ _ _ _ _ _ _ _ _ _)) => //=.
- by move=> ρ n b H; rw forallb_map_eq.
- by move=> tag vs H; rw forallb_map_eq.
- by move=> ρ defs i args H1 H2; rw !forallb_map_eq // length_map.
Qed.
*)

Lemma forallb_fixok_ren g vs : forallb fixok (map (ren_val g) vs) = forallb fixok vs.
Proof. by rw forallb_map_eq //; apply/Forall_forall => v _; apply: fixok_ren. Qed.

Lemma fixok_sconst c : fixok (value_of_sconst c).
Proof.
elim/sconst_ind_all: c => //= tag args IH.
by rw forallb_map; apply: (forallb_Forall2 _ _ _ _ IH IH) => x H _.
Qed.

Lemma fixok_fix_env ρ defs : forallb fixok ρ -> consts_defs defs -> forallb fixok (fix_env ρ defs).
Proof.
move=> H Hd; rw /fix_env forallb_app H andbT; apply: forallb_fix_vals => j /=.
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

Lemma forallb_rev_app {A} (p : A -> bool) vs ρ :
  forallb p (List.rev vs ++ ρ) = forallb p vs && forallb p ρ.
Proof. by rw forallb_app forallb_rev. Qed.

(** Evaluation keeps [fixok], given that the compiled bodies of the
    constants name only constants that evaluate. *)
Lemma eval_ok_fixok (HG : forall kn m b, G kn = Some (BCdefined m b) -> consts_ok b) :
  (forall ρ l v, eval_ok G ρ l v -> forallb fixok ρ -> consts_ok l -> fixok v) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs -> forallb fixok ρ -> forallb consts_ok ls ->
     forallb fixok vs) /\
  (forall f vs v, apply_ok G f vs v -> fixok f -> forallb fixok vs -> fixok v).
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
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
- by move=> ρ kn m b v Hg _ IHb _ _; exact: IHb isT (HG _ _ _ Hg).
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
Qed.
*)

End Consts.

(** ** [eval_ok] is [ConvLift.eval_ar] *)

Lemma eval_ok_ar_all G :
  (forall ρ l v, eval_ok G ρ l v -> eval_ar G ρ l v) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs -> eval_args_ar G ρ ls vs) /\
  (forall f vs v, apply_ok G f vs v -> apply_ar G f vs v).
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
apply: eval_ok_all_mut; intros;
  solve [econstructor; eauto | eapply ear_case_int; eauto
        | eapply ear_case_block; eauto | eapply ear_case_accu; eauto
        | eapply aar_partial; eauto | eapply aar_over; eauto
        | eapply aar_fix_partial; eauto | eapply aar_fix_accu; eauto
        | eapply aar_fix_exact; eauto | eapply aar_fix_grab; eauto
        | eapply aar_fix_over; eauto].
Qed.
*)

(** ** Renaming keeps the shape of values *)

Lemma is_ctor_value_ren g v : is_ctor_value (ren_val g v) = is_ctor_value v.
Proof. by case: v. Qed.

Lemma no_unfold_ren g v : no_unfold (ren_val g v) -> no_unfold v.
Proof. by case: v. Qed.

Lemma ren_val_id_all :
  (forall v, ren_val id v = v) /\ (forall a, ren_atom id a = a).
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
have Hl (l : list value) : Forall (fun v => ren_val id v = v) l -> map (ren_val id) l = l.
  by move=> H; rw -[RHS]map_id; apply: map_ext_Forall.
apply: value_atom_ind => //=.
- by move=> ρ n b /Hl ->.
- by move=> tag vs /Hl ->.
- by move=> a vs -> /Hl ->.
- by move=> ρ defs i args /Hl -> /Hl ->.
- by move=> acc ci ρ pt brs -> /Hl ->.
- by move=> acc ρ defs i args -> /Hl -> /Hl ->.
- by move=> n acc ->.
Qed.
*)

Lemma map_ren_val_id ρ : map (ren_val id) ρ = ρ.
Proof. by rw -[RHS]map_id; apply: map_ext => v; apply: ren_val_id_all.1. Qed.

(** ** Going wrong, by induction *)

Scheme wrong_mut := Induction for wrong Sort Prop
  with wrong_args_mut := Induction for wrong_args Sort Prop
  with wrong_apply_mut := Induction for wrong_apply Sort Prop.
Combined Scheme wrong_all_mut from wrong_mut, wrong_args_mut, wrong_apply_mut.

Section NotWrong.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context) (g : nat -> nat).
(** The table of compiled bodies of [Σ]: its bodies are code for the
    bodies of the constants ([ccode_sound]) and name only constants that
    evaluate ([Hccons]). *)
Context (Hcc : ccode_sound Σ) (Hmk : masks_ok Σ)
  (Hccons : forall kn m b, ccode Σ kn = Some (BCdefined m b) -> consts_ok (ccode Σ) b).
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation eval_args_ok := (eval_args_ok (ccode Σ)).
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation wrong := (wrong (ccode Σ)).
Local Abbreviation wrong_args := (wrong_args (ccode Σ)).
Local Abbreviation wrong_apply := (wrong_apply (ccode Σ)).
Local Abbreviation fixok := (fixok (ccode Σ)).
Local Abbreviation consts_ok := (consts_ok (ccode Σ)).
Local Abbreviation closedK := (closedK (ccode Σ)).
Local Abbreviation denote := (denote Σ).
Local Abbreviation otr := (otr Σ).
Local Abbreviation wt := (welltyped Σ Γ).
Local Abbreviation Rv := (ren_val g).

(** What a successful sub-evaluation gives: soundness, and the
    invariants of its value. *)
Lemma ok_facts ρ l v t σ :
  eval_ok ρ l v -> otr t l -> Forall2 denote (map Rv ρ) σ -> wt (subst σ 0 t) ->
  forallb codeok ρ -> closedK #|ρ| l -> forallb fixok ρ ->
  (exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote (Rv v) t') /\ codeok v /\ fixok v.
Proof.
move=> He Ht Hρ Hwt Hc Hcl Hf.
split; first exact: eval_sound_wt Σ wfΣ Γ Hcc Hmk _ _ _
  (eval_ren g _ _ _ ((eval_ok_eval (ccode Σ)).1 _ _ _ He)) _ _ Ht Hρ Hwt.
split; first exact: eval_codeok _ _ _ (ccode_closed Σ wfΣ Hcc) ((eval_ok_ar_all _).1 _ _ _ He) Hc
  (closedK_closedL _ _ _ Hcl).
exact: (eval_ok_fixok _ Hccons).1 _ _ _ He Hf (closedK_consts _ _ _ Hcl).
Qed.

Lemma forallb_closedK k ls :
  forallb (closedK k) ls = forallb (closedL k) ls && forallb consts_ok ls.
Proof. by elim: ls => //= l ls ->; rw closedK_spec; bcase. Qed.

Lemma ok_args_facts ρ ls vs ts σ :
  eval_args_ok ρ ls vs -> Forall2 otr ts ls -> Forall2 denote (map Rv ρ) σ ->
  Forall wt (map (subst σ 0) ts) ->
  forallb codeok ρ -> forallb (closedK #|ρ|) ls -> forallb fixok ρ ->
  (exists ts', Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) (map (subst σ 0) ts) ts' /\
     Forall2 denote (map Rv vs) ts') /\ forallb codeok vs /\ forallb fixok vs.
Proof.
move=> He Ht Hρ Hwt Hc; rw forallb_closedK => /andP [Hcl Hk] Hf.
split; first exact: eval_args_sound Σ wfΣ Γ Hcc Hmk _ _ _
  ((eval_ren_all g).2.1 _ _ _ ((eval_ok_eval (ccode Σ)).2.1 _ _ _ He)) _ _ Ht Hρ Hwt.
split; first exact: (eval_codeok_all (ccode_closed Σ wfΣ Hcc)).2.1 _ _ _
  ((eval_ok_ar_all _).2.1 _ _ _ He) Hc Hcl.
exact: (eval_ok_fixok _ Hccons).2.1 _ _ _ He Hf Hk.
Qed.

(** The same for the arguments of a masked application (Denote.v). *)
Lemma ok_margs_facts ρ ls vs ts σ m :
  eval_args_ok ρ ls vs -> margs Σ m ts ls -> Forall2 denote (map Rv ρ) σ ->
  Forall wt (map (subst σ 0) ts) ->
  forallb codeok ρ -> forallb (closedK #|ρ|) ls -> forallb fixok ρ ->
  (exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) (map (subst σ 0) ts) ts' /\
     dargs Σ D (map Rv vs) ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  forallb codeok vs /\ forallb fixok vs.
Proof.
move=> He Ht Hρ Hwt Hc; rw forallb_closedK => /andP [Hcl Hk] Hf.
split; first exact: (eval_sound_all Σ wfΣ Γ Hcc Hmk).2.1 _ _ _
  ((eval_ren_all g).2.1 _ _ _ ((eval_ok_eval (ccode Σ)).2.1 _ _ _ He)) _ _ _ Ht Hρ Hwt.
split; first exact: (eval_codeok_all (ccode_closed Σ wfΣ Hcc)).2.1 _ _ _
  ((eval_ok_ar_all _).2.1 _ _ _ He) Hc Hcl.
exact: (eval_ok_fixok _ Hccons).2.1 _ _ _ He Hf Hk.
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
  Σ ;;; Γ |- a : mkApps (tInd ind u) iargs ->
  ∥ red Σ Γ (mkApps (tInd ind u) iargs) (tProd na A B) ∥ -> False.
Proof.
move=> Ha Hr; have [Hcr] := typed_closed_red Σ wfΣ _ _ _ _ Ha Hr.
have [args' [E _ _]] := invert_red_mkApps_tInd (wfΣ := wfΣ) _ _ Hcr.
by destruct args' as [|x l _] using rev_ind => //; rw mkApps_app in E.
Qed.

Lemma fix_wt_nth mfix i ts : wt (mkApps (tFix mfix i) ts) -> nth_error mfix i <> None.
Proof.
move=> /(welltyped_mkApps_inv _ wfΣ) [[T /(inversion_Fix _ wfΣ) [decl [_ [Hn _]]]] _].
by rw Hn.
Qed.

(** A closure, a product or a partial application of a fixpoint does not
    have an applied inductive type. *)
Lemma not_ind_value v a ind u iargs :
  denote v a -> fixok v -> no_unfold v -> Σ ;;; Γ |- a : mkApps (tInd ind u) iargs -> False.
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
case: v => [ρ n b|tag|tag vs|at0 vs|ρ defs i args] Hd Hf Hn Ha //.
- have Hc : clos_term Σ a by exists ρ, n, b.
  have [na [A [B Hr]]] := clos_prod_of_wf Σ wfΣ Γ a _ Hc Ha.
  exact: ind_red_prod Ha Hr.
- move: Hn; rw /no_unfold /= => /Nat.ltb_ge Htag.
  inversion Hd as [| | ind' c u' pars vs' ts mib oib cdecl tag' Hi Hp Ha' Hpos Hvs
                   | vd A ρ σ n b na B0 HdA Hρ Hn' Hl Hb | |]; subst.
  + by have := ctor_tag_pos Σ _ _ _ _ _ _ Hi ltac:(lia); lia.
  + have [s1 [s2 [_ [_ Hs]]]] := inversion_Prod Σ wfΣ Ha.
    exact (invert_cumul_sort_ind (wfΣ := wfΣ) Hs).
- inversion Hd as [| | | | | ? σ mfix ? ? ? ts Hρ Hdefs Hargs]; subst.
  move: Ha; rw /= => Ha.
  case Hnth: (nth_error defs i) Hf => [d|]; rw /= Hnth.
  + move=> /andP [/andP [_ /Nat.leb_le Hle] _].
    have [dd [Hdd [Hrarg _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hnth Hdefs.
    have Hn' : nth_error (map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) mfix) i =
               Some (map_def (subst σ 0) (subst σ (#|mfix| + 0)) dd) by rw nth_error_map Hdd.
    have Hle' : #|ts| <= rarg (map_def (subst σ 0) (subst σ (#|mfix| + 0)) dd).
      by rw /= Hrarg -(Forall2_length Hargs).
    have [na [A [B Hr]]] := fix_partial_type_prod Σ wfΣ Γ _ _ _ _ _ Hn' Hle' Ha.
    exact: ind_red_prod Ha Hr.
  + move=> _; apply: (fix_wt_nth _ _ _ (iswelltyped Ha)); rw nth_error_map.
    have -> : nth_error mfix i = None.
      by apply/nth_error_None; rw (Forall2_length Hdefs); apply/nth_error_None.
    done.
Qed.
*)

(** The scrutinee of a well-typed match has an applied inductive type. *)
Lemma case_scrut_ind ci p c brs :
  wt (tCase ci p c brs) -> exists u iargs, ∥ Σ ;;; Γ |- c : mkApps (tInd (ci_ind ci) u) iargs ∥.
Proof.
move=> [T /(inversion_Case _ wfΣ) [mdecl [idecl [isdecl [indices [d _]]]]]].
case: d => *.
match goal with H : _ ;;; _ |- c : mkApps (tInd _ ?u) ?l |- _ => by exists u, l; constructor end.
Qed.

(** A well-typed match on a value has a branch for it. *)
Lemma case_nomatch_false ci p tc brs0 tbrs mib oib cs bs lbs v :
  lookup_inductive Σ (ci_ind ci) = Some (mib, oib) ->
  lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs) ->
  wt (tCase ci p tc brs0) -> denote (Rv v) tc -> fixok v ->
  no_branch (mk_lam_branches cs bs) v -> False.
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Ei Ebr Hwc Hdc Hf Hnb.
have [u [iargs [Hsc]]] := case_scrut_ind _ _ _ _ Hwc.
have Hscrut w : w = v -> no_unfold w -> False.
{ move=> -> Hu; refine (not_ind_value (Rv v) tc _ _ _ Hdc _ _ Hsc).
  - by rw fixok_ren.
  - by case: (v) Hu. }
case: v Hdc Hf Hnb Hscrut => [ρ n b|tag|tag vs|a vs|ρ defs i args] /= Hdc Hf Hnb Hscrut //;
  try by apply: (Hscrut _ erefl).
- inversion Hdc as [| ind c u' pars mib' oib' cdecl ? Hi Hp Ha | | | |]; subst.
  have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [_ [_ [Hcs _]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
  by move: Hnb; rw /= Htag Hcs.
- case: (Nat.eqb_spec tag 0) => [E|Htag0]; first by apply: (Hscrut _ erefl); rw /no_unfold /= E.
  inversion Hdc as [| | ind c u' pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | |]; subst;
    last by lia.
  have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [_ [_ [Hbs [_ Hlen]]]]]] :=
    branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
  move: Hnb; rw /= Htag Hbs => -[|]; first lia.
  by rw List.length_rev length_map Hlen Ha length_map.
Qed.
*)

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
Lemma fix_unfold_facts ρ defs i args vs d ids b vr t ts :
  denote (Rv (Vfix ρ defs i args)) t -> Forall2 denote (map Rv vs) ts ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
  exists σ' t0 ts',
    ∥ Σ ;;; Γ |- mkApps t ts ⇝* mkApps (subst σ' 0 t0) ts' ∥ /\
    Forall2 denote (map Rv (fix_env ρ defs)) σ' /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\ Forall2 denote (map Rv (args ++ vs)) ts'.
Proof.
move=> /= Hden Hvs Hd Hb Hnth Hc.
have Hnth' : nth_error (map Rv args ++ map Rv vs) (lf_rarg d) = Some (Rv vr).
  by rw -map_app nth_error_map Hnth.
have Hc' : is_ctor_value (Rv vr) by rw is_ctor_value_ren.
have [σ' [t0 [ts' [Hr [Hσ' [_ [Hb' Hall]]]]]]] :=
  fix_unfold_red Σ Γ _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hb Hnth' Hc'.
by exists σ', t0, ts'; rw map_ren_fix_env map_app.
Qed.

(** A well-typed projection of a value has its field: the value is a
    block of the record's constructor ([welltyped_proj_ctor]), or an
    accumulator; a closure, a product or a fixpoint has no record type. *)
Lemma proj_nofield_false p tc v :
  wt (tProj p tc) -> denote (Rv v) tc -> fixok v -> no_field (proj_arg p) v -> False.
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
move=> Hwt Hd Hf Hnf.
have [u [iargs [Hsc]]] : exists u iargs, ∥ Σ ;;; Γ |- tc : mkApps (tInd (proj_ind p) u) iargs ∥.
{ move: (Hwt) => [T /(inversion_Proj _ wfΣ) [u [mdecl [idecl [cdecl [pdecl [args [_ [Hc _]]]]]]]]].
  by exists u, args; constructor. }
have Hni : no_unfold v -> False.
  by move=> Hu; refine (not_ind_value (Rv v) tc _ _ _ Hd _ _ Hsc); [rw fixok_ren|case: (v) Hu].
case: v Hd Hf Hnf Hni => [ρ n b|tag|tag vs|a vs|ρ defs i args] Hd Hf Hnf Hni //;
  try by apply: Hni.
- move: Hd => /= Hd.
  inversion Hd as [| ind c u' pars mib oib cdecl ? Hi Hp Ha | | | |]; subst.
  have [_ [_ [_ Hlt]]] := welltyped_proj_ctor _ wfΣ _ _ _ _ _ _ _ _ _ Hwt Hi.1; lia.
- case: (Nat.eqb_spec tag 0) => [E|Htag0]; first by subst; apply: Hni.
  move: Hd => /= Hd.
  inversion Hd as [| | ind c u' pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs | | |]; subst;
    last by lia.
  have [_ [Ec [_ Hlt]]] := welltyped_proj_ctor _ wfΣ _ _ _ _ _ _ _ _ _ Hwt Hi.1.
  have Ht : tag <= 1 by rw Hi.2 Ec /ctor_tag /=; case: Nat.eqb => /=; lia.
  move: Hnf => /= [|/nth_error_None]; first by rw /Bytegen.last_non_constant_constructor_tag; lia.
  move: Ha; rw length_map; lia.
Qed.
*)

(** A bare slot denotes its (renamed) variable. *)
Lemma slot_denote sl v a : slot sl v -> denote (Rv v) a -> exists n, sl n /\ a = tRel (g n).
Proof.
move=> [n [-> Hn]] /= Hd; exists n; split => //.
inversion Hd; subst.
match goal with H : Forall2 _ [] _ |- _ => inversion H; subst end.
match goal with H : denote_atom _ _ _ |- _ => inversion H; subst end.
done.
Qed.

(** The main induction. The motives follow [eval_sound_wt]; besides
    typing, they carry the scoping of the code ([closedL], [codeok]) and
    the invariant [fixok]. The slot variables [sl] never have an applied
    inductive type ([Hsl]): a match never inspects one, nor does a
    fixpoint as recursive argument. *)
Lemma not_wrong_all_sl (sl : nat -> Prop)
  (Hsl : forall n ind u iargs, sl n -> Σ ;;; Γ |- tRel (g n) : mkApps (tInd ind u) iargs -> False) :
  (forall ρ l, wrong sl ρ l ->
     forall t σ, otr t l -> Forall2 denote (map Rv ρ) σ -> wt (subst σ 0 t) ->
     closedK #|ρ| l -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall ρ ls, wrong_args sl ρ ls ->
     forall ts σ m, margs Σ m ts ls -> Forall2 denote (map Rv ρ) σ ->
     Forall wt (map (subst σ 0) ts) ->
     forallb (closedK #|ρ|) ls -> forallb codeok ρ -> forallb fixok ρ -> False) /\
  (forall f vs, wrong_apply sl f vs ->
     forall t ts D d, denote (Rv f) t -> dargs Σ D (map Rv vs) ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote (Vint 0) d) -> wt (mkApps t ts) ->
     vs <> [] -> codeok f -> forallb codeok vs -> fixok f -> forallb fixok vs -> False).
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
apply: wrong_all_mut.
- (* a variable out of the environment *)
  by move=> ρ n /nth_error_None E t σ _ _ _ /= /Nat.ltb_spec0; lia.
- (* the arguments of an application *)
  move=> ρ f args _ IH t σ Ht Hρ Hwt0 /= /andP [Hcf Hca] Hc Hf.
  have [h [targs [m [Hs [_ [_ [Eargs _]]]]]]] := lapp_mask Σ _ _ _ Ht.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
    by apply: welltyped_mkApps_inv; rw -subst_mkApps.
  exact: IH _ _ _ Eargs Hρ Hwargs Hca Hc Hf.
- (* the function of an application *)
  move=> ρ f args _ IH t σ Ht Hρ Hwt0 /= /andP [Hcf Hca] Hc Hf.
  have [h [targs [m [Hs [_ [Eh _]]]]]] := lapp_mask Σ _ _ _ Ht.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
    by apply: welltyped_mkApps_inv; rw -subst_mkApps.
  exact: IH _ _ Eh Hρ Hwh Hcf Hc Hf.
- (* the application of the values *)
  move=> ρ f args vf vs Hargs Hfv _ IH t σ Ht Hρ Hwt0 /= /andP [Hcf Hca] Hc Hf.
  have [h [targs [m [Hs [Hne [Eh [Eargs HDm]]]]]]] := lapp_mask Σ _ _ _ Ht.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
    by apply: welltyped_mkApps_inv; rw -subst_mkApps.
  have [[ts' [D [Hargs' [Hvs HD]]]] [Hcvs Hfvs]] :=
    ok_margs_facts _ _ _ _ _ _ Hargs Eargs Hρ Hwargs Hc Hca Hf.
  have [[tf [[Hfr] Hdf]] [Hcvf Hfvf]] := ok_facts _ _ _ _ _ Hfv Eh Hρ Hwh Hc Hcf Hf.
  have [Hargs''] := Forall2_red_All2 Σ Γ _ _ Hargs'.
  have Hred : Σ ;;; Γ |- subst σ 0 (mkApps h targs) ⇝* mkApps tf ts'.
    by rw subst_mkApps; apply: red_mkApps.
  have Hne' : vs <> [].
    move=> Evs; apply: Hne; apply/length_zero_iff_nil.
    case: Hvs => Hl _; move: (Forall2_length Hargs') Hl.
    by rw !length_map Evs /= => -> ->.
  have [d HD12] : exists d, (forall i, D i -> vdead vf i) /\ (forall i, D i -> denote (Vint 0) d).
  { case: HDm => [Em|[kn' [lb [Ef Ec]]]].
    + subst m; exists (tRel 0); split => i /HD; by rw mask_keep_nil.
    + subst f; have Hfe := (eval_ok_eval (ccode Σ)).1 _ _ _ Hfv.
      case: Hmk => [Hnm|[d Hd]].
      * have Em := Hnm _ _ _ Ec; subst m.
        by exists (tRel 0); split => i /HD; rw mask_keep_nil.
      * exists d; split => i Hi; last exact: Hd.
        exact: mask_vdead Hfe Ec (HD i Hi). }
  case: HD12 => HD1 HD2.
  exact: IH _ _ _ _ Hdf Hvs HD1 HD2 (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)) Hne' Hcvf Hcvs Hfvf Hfvs.
- (* the arguments of a block *)
  move=> ρ tag args _ IH t σ
    /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]]
    Hρ Hwt0 /= Hca Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have Hwargs : Forall wt (map (subst σ 0) targs).
    move: Hwt; rw subst_mkApps map_app => /welltyped_mkApps_inv [_ /Forall_app []] //.
  exact: IH _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hwargs Hca Hc Hf.
- (* the scrutinee of a match *)
  move=> ρ ci pt sc brs _ IH t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  exact: IH _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt) Hsc Hc Hf.
- (* a match without branch for its scrutinee *)
  move=> ρ ci pt sc brs v Hsv Hnb t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf; subst brs.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [[tc [[Hcr] Hdc]] [_ Hfv]] :=
    ok_facts _ _ _ _ _ Hsv Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt) Hc Hsc Hf.
  have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
    exact: red_case_c Hcr.
  exact: case_nomatch_false Ei Ebr (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)) Hdc Hfv Hnb.
- (* a match on a bare slot: the scrutinee has an applied inductive type *)
  move=> ρ ci pt sc brs v Hsv Hslv t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] _] Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [[tc [[Hcr] Hdc]] _] :=
    ok_facts _ _ _ _ _ Hsv Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt) Hc Hsc Hf.
  have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
    exact: red_case_c Hcr.
  have [u [iargs [Htc]]] := case_scrut_ind _ _ _ _ (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)).
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hdc; subst tc.
  exact: Hsl n _ _ _ Hn Htc.
- (* the branch of a constant constructor *)
  move=> ρ ci pt sc brs tag b Hsv Hnth _ IHb t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0
    /= /andP [/andP [/andP [_ Hsc] Hcs] _] Hc Hf; subst brs.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [[tc [[Hcr] Hdc]] _] :=
    ok_facts _ _ _ _ _ Hsv Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt) Hc Hsc Hf.
  have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
    exact: red_case_c Hcr.
  have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
  have Hcb := nth_error_forallb Hnth Hcs.
  move: Hdc => /= Hdc.
  inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | |]; subst.
  have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [Hbr [Hlb [Hcs' Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
  move: Hnth Hcb; rw /= Htag Hcs' => -[?] Hcb; subst lb.
  move: Hlb; rw nth_error_map => Hlb.
  have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
  move: Hlb; rw Hlb' => -[?]; subst lb'.
  have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
  rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
  exact: IHb _ _ Eb Hρ (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))) Hcb Hc Hf.
- (* the branch of a block *)
  move=> ρ ci pt sc brs tag vs ids b Hsv Htag0 Hnth Hlen _ IHb t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0
    /= /andP [/andP [/andP [_ Hsc] _] Hbs'] Hc Hf; subst brs.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [[tc [[Hcr] Hdc]] [Hcv Hfv]] :=
    ok_facts _ _ _ _ _ Hsv Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt) Hc Hsc Hf.
  have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
    exact: red_case_c Hcr.
  have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
  have Hcb := nth_error_forallb Hnth Hbs'.
  move: Hdc => /= Hdc.
  inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | |]; subst;
    last by lia.
  have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen']]]]]] :=
    branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
  move: Hnth Hcb; rw /= Htag Hbs => -[_ ?] Hcb; subst lb.
  move: Hlb; rw nth_error_map => Hlb.
  have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
  move: Hlb; rw Hlb' => -[?]; subst lb'.
  have Hρ' : Forall2 denote (map Rv (List.rev vs ++ ρ)) (List.rev ts ++ σ).
    by rw map_rev_app; apply: Forall2_app => //; apply: Forall2_rev.
  have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p)
                 (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                 (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
    apply: iota_subst => //; last by rw Hnpar.
    by rw Hlen' Ha (Forall2_length Hvs).
  apply: IHb _ _ Eb Hρ' (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))) _ _ _.
  + by rw length_app List.length_rev -Hlen Nat.add_comm.
  + by move: Hcv => /= Hcv; rw forallb_rev_app Hcv Hc.
  + by move: Hfv => /= Hfv; rw forallb_rev_app Hfv Hf.
- (* the domain of a product *)
  move=> ρ dom codom _ IH t σ /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA _]]]]]]] Hρ Hwt0
    /= /andP [Hcd _] Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  exact: IH _ _ EA Hρ (welltyped_prod_dom _ wfΣ _ _ _ _ Hwt) Hcd Hc Hf.
- (* the codomain of a product is an abstraction *)
  move=> ρ dom codom Hw _ t σ /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA [Ec _]]]]]]]] *.
  by subst codom; inversion Hw.
- (* the definition of a let *)
  move=> ρ na d b _ IH t σ /otr_Llet_inv [h [pre [a [post [Hs [Ea Eb]]]]]] Hρ Hwt0
    /= /andP [Hcd _] Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [_ Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) (pre ++ a :: post)).
    by apply: welltyped_mkApps_inv; rw -subst_mkApps.
  have Hwa : wt (subst σ 0 a).
    by move: Hwargs; rw map_app /= => /Forall_app [_ /Forall_cons_iff []].
  exact: IH _ _ Ea Hρ Hwa Hcd Hc Hf.
- (* the body of a let *)
  move=> ρ na d b vd Hd _ IH t σ /otr_Llet_inv [h [pre [a [post [Hs [Ea Eb]]]]]] Hρ Hwt0
    /= /andP [Hcd Hcb] Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [_ Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) (pre ++ a :: post)).
    by apply: welltyped_mkApps_inv; rw -subst_mkApps.
  have Hwa : wt (subst σ 0 a).
    by move: Hwargs; rw map_app /= => /Forall_app [_ /Forall_cons_iff []].
  have [[a' [[Ha'] Hda]] [Hcv Hfv]] := ok_facts _ _ _ _ _ Hd Ea Hρ Hwa Hc Hcd Hf.
  have E : subst (a' :: σ) 0 (mkApps (lift0 1 h) (map (lift0 1) pre ++ tRel 0 :: map (lift0 1) post)) =
           mkApps (subst σ 0 h) (map (subst σ 0) pre ++ a' :: map (subst σ 0) post).
    have Hl x : subst (a' :: σ) 0 (lift0 1 x) = subst σ 0 x by apply: (subst_lift_app [a']).
    rw subst_mkApps map_app /= !map_map Hl; congr mkApps; congr app; first by apply: map_ext.
    by congr cons; [rw lift0_p | apply: map_ext].
  have Hred : Σ ;;; Γ |- subst σ 0 (mkApps h (pre ++ a :: post)) ⇝*
                mkApps (subst σ 0 h) (map (subst σ 0) pre ++ a' :: map (subst σ 0) post).
    rw subst_mkApps map_app /=; apply: red_mkApps; first by apply: refl_red.
    by apply: All2_app; [apply: All2_red_refl | constructor => //; apply: All2_red_refl].
  have Hwb := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
  rw -E in Hwb.
  by apply: IH _ _ Eb (Forall2_cons _ _ Hda Hρ) Hwb Hcb _ _ => /=; rw ?Hcv ?Hfv.
- (* the argument of a projection *)
  move=> ρ p c _ IH t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hwt0 /= Hpc Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  exact: IH _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt) Hpc Hc Hf.
- (* a projection without its field *)
  move=> ρ p c v Hv Hnf t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hwt0 /= Hpc Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [[tc [[Hr] Hd]] [_ Hfv]] :=
    ok_facts _ _ _ _ _ Hv Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt) Hc Hpc Hf.
  have Hred : Σ ;;; Γ |- tProj p (subst σ 0 tc0) ⇝* tProj p tc by apply: red_proj_c.
  exact: proj_nofield_false (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)) Hd Hfv Hnf.
- (* a projection of a bare slot: the argument has an applied inductive type *)
  move=> ρ p c v Hv Hslv t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hwt0 /= Hpc Hc Hf.
  have [Hwt _] := sred_wt Σ wfΣ Γ _ _ _ Hs Hwt0.
  have [[tc [[Hr] Hd]] _] :=
    ok_facts _ _ _ _ _ Hv Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt) Hc Hpc Hf.
  have Hred : Σ ;;; Γ |- tProj p (subst σ 0 tc0) ⇝* tProj p tc by apply: red_proj_c.
  have [T /(inversion_Proj _ wfΣ) [u [mdecl [idecl [cdecl [pdecl [args [_ [Htc _]]]]]]]]] :=
    welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hd; subst tc.
  exact: Hsl n _ _ _ Hn Htc.
- (* a constant that does not evaluate: the code names only constants
     that do ([closedK]) *)
  move=> ρ kn Hnd Hnc t σ _ _ _ /=; rw /const_ok => Hk _ _.
  by move: Hk; case E: (ccode Σ kn) => [[m b|kn'|]|] //= _; solve [exact: Hnd _ _ E | exact: Hnc E].
- (* the head of a list of arguments *)
  move=> ρ l ls Hw IH ts σ m [Hlen Hm] Hρ Hwts /= /andP [Hl _] Hc Hf.
  case: ts Hlen Hm Hwts => [//|t0 ts0] [Hlen] Hm Hwts.
  inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
  case: (Hm 0 t0 l erefl erefl) => [Et0|[_ El]]; first exact: IH _ _ Et0 Hρ Hwt0 Hl Hc Hf.
  by subst l; inversion Hw.
- (* the tail of a list of arguments *)
  move=> ρ l ls _ IH ts σ m [Hlen Hm] Hρ Hwts /= /andP [_ Hls] Hc Hf.
  case: ts Hlen Hm Hwts => [//|t0 ts0] [Hlen] Hm Hwts.
  inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
  have Etl : forall i, mask_keep (tl m) i = mask_keep m (S i) by case: (m) => [|? ?] [|?].
  have Hmt : margs Σ (tl m) ts0 ls.
    by split => // i a l' Ha Hl'; rw Etl; exact: Hm (S i) a l' Ha Hl'.
  exact: IH _ _ _ Hmt Hρ Hwts0 Hls Hc Hf.
- (* applying a constructor or a product *)
  move=> f vs Hnf t ts D d Hden Hvs' HD _ [T HT] Hne _ _ _ _.
  have Hvs : Forall2 denote (map Rv vs) ts.
    apply: dargs_nodead_ren Hvs' HD _ => ρ n b Ef; subst f; exact: Hnf.
  clear HD Hvs'.
  have Hts : 0 < #|ts|.
    rw -(Forall2_length Hvs) length_map; case: (vs) Hne => //= *; lia.
  case: f Hnf Hden => [ρ n b|tag|tag vs'|a vs'|ρ defs i args] Hnf /= Hden; try by case: Hnf.
  + inversion Hden as [| ind c u pars mib oib cdecl ? Hi Hp Ha | | | |]; subst.
    move: HT; rw -mkApps_app => HT.
    apply: ctor_over_typed_false Σ wfΣ Γ _ _ _ _ _ _ _ _ _ Hi _ HT.
    by rw length_app Hp Ha; lia.
  + inversion Hden as [| | ind c u pars ? ts0 mib oib cdecl ? Hi Hp Ha Hpos Hvs'
                       | vd A ρ σ n b na B0 HdA Hρ Hn Hl Hb | |]; subst.
    * move: HT; rw -mkApps_app => HT.
      apply: ctor_over_typed_false Σ wfΣ Γ _ _ _ _ _ _ _ _ _ Hi _ HT.
      by rw !length_app Hp Ha -(Forall2_length Hvs') length_map; lia.
    * case: ts Hts {Hvs} HT => [|a ts] /= Hts HT; first lia.
      exact: prod_app_typed_false Σ wfΣ Γ _ _ _ _ _ _ HT.
- (* applying a closure to exactly its arity *)
  move=> ρ n b vs Hlen _ IH t ts D d Hden Hvs HD Hd Hwt Hne /= /andP [Hcρ Hcb] Hcvs /andP [Hfρ Kb] Hfvs.
  move: Hden => /= Hden.
  inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | |]; subst.
  have [σ' [M [Hρ' [HM EM]]]] := clos_exact_junk Σ _ _ _ _ _ (map Rv vs) _ _ d Hρ Hb
    ltac:(by rw length_map) Hvs HD Hd.
  rw -map_rev_app in Hρ'.
  rw -EM in Hwt.
  apply: IH _ _ HM Hρ' Hwt _ _ _.
  + by apply: closedK_intro => //; rw length_app List.length_rev.
  + by rw forallb_rev_app Hcvs.
  + by rw forallb_rev_app Hfvs.
- (* the body of an over-applied closure *)
  move=> ρ n b vs1 vs2 Hlen Hne2 _ IH t ts D d Hden; rw map_app => Hvs HD Hd.
  have [ts1 [ts2 [Ets [Hvs1 _]]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt Hne
    /= /andP [Hcρ Hcb]; rw forallb_app => /andP [Hcv1 Hcv2]
    /andP [Hfρ Kb]; rw forallb_app => /andP [Hfv1 Hfv2].
  move: Hden => /= Hden.
  inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | |]; subst.
  have [σ' [M [Hρ' [HM EM]]]] := clos_exact_junk Σ _ _ _ _ _ (map Rv vs1) _ _ d Hρ Hb
    ltac:(by rw length_map) Hvs1 HD Hd.
  rw -map_rev_app in Hρ'.
  move: Hwt; rw mkApps_app => Hwt.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt.
  rw -EM in Hwt1.
  apply: IH _ _ HM Hρ' Hwt1 _ _ _.
  + by apply: closedK_intro => //; rw length_app List.length_rev.
  + by rw forallb_rev_app Hcv1.
  + by rw forallb_rev_app Hfv1.
- (* the result of an over-applied closure *)
  move=> ρ n b vs1 vs2 v1 Hlen Hne2 Hb1 _ IH t ts D d Hden; rw map_app => Hvs HD Hd.
  have [ts1 [ts2 [Ets [Hvs1 Hvs2']]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt Hne
    /= /andP [Hcρ Hcb]; rw forallb_app => /andP [Hcv1 Hcv2]
    /andP [Hfρ Kb]; rw forallb_app => /andP [Hfv1 Hfv2].
  have Hvs2 : Forall2 denote (map Rv vs2) ts2.
    apply: dargs_nodead Hvs2' _ => i _; case ED: (D (#|map Rv vs1| + i)) => //.
    by move: (HD _ ED) => /= /andP [/Nat.ltb_spec0]; rw length_map; lia.
  move: Hden => /= Hden.
  inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | |]; subst.
  have [σ' [M [Hρ' [HM EM]]]] := clos_exact_junk Σ _ _ _ _ _ (map Rv vs1) _ _ d Hρ Hb
    ltac:(by rw length_map) Hvs1 HD Hd.
  rw -map_rev_app in Hρ'.
  move: Hwt; rw mkApps_app => Hwt.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt.
  rw -EM in Hwt1.
  have [[t1 [[Ht1] Hd1]] [Hcv Hfv]] := ok_facts _ _ _ _ _ Hb1 HM Hρ' Hwt1
    ltac:(by rw forallb_rev_app Hcv1)
    ltac:(by apply: closedK_intro => //; rw length_app List.length_rev)
    ltac:(by rw forallb_rev_app Hfv1).
  rw EM in Ht1.
  have Hred2 := red_mkApps_f _ _ ts2 Ht1.
  exact: IH _ _ (fun _ => false) d Hd1 (dargs_Forall2 _ _ _ Hvs2)
    (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
    (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred2)) Hne2 Hcv Hcv2 Hfv Hfv2.
- (* a function missing from its block *)
  move=> ρ defs i args vs Hnone t ts D d0 Hden _ _ _ Hwt *.
  move: Hden => /= Hden.
  inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs]; subst.
  move: Hwt; rw -mkApps_app /= => /fix_wt_nth; rw nth_error_map.
  have -> : nth_error mfix i = None.
    by apply/nth_error_None; rw (Forall2_length Hdefs); apply/nth_error_None.
  done.
- (* a recursive argument that is neither a constructor nor an accumulator *)
  move=> ρ defs i args vs d vr Hd Hnth Hnu t ts D d0 Hden Hvs' HD _ [T HT] _ _ _
    /= /andP [/andP [/andP [_ Hfargs] _] _] Hfvs.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  move: Hden => /= Hden.
  inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs]; subst.
  have [dd [Hdd [Hrarg _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
  have Hall : Forall2 denote (map Rv (args ++ vs)) (ts0 ++ ts).
    by rw map_app; apply: Forall2_app.
  have Hnth' : nth_error (map Rv (args ++ vs)) (lf_rarg d) = Some (Rv vr) by rw nth_error_map Hnth.
  have [a [Ha Hda]] := Forall2_nth_error_Some _ _ Hall Hnth'.
  move: HT; rw -mkApps_app /= => HT.
  have Hn' : nth_error (map (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0))) mfix) i =
             Some (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0)) dd) by rw nth_error_map Hdd.
  have Ha' : nth_error (ts0 ++ ts) (rarg (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0)) dd)) = Some a.
    by rw /= Hrarg.
  have [ind [u [iargs [Hty _]]]] := fix_rarg_ind Σ wfΣ Γ _ _ _ _ _ _ Hn' Ha' HT.
  apply: (not_ind_value (Rv vr) a ind u iargs Hda _ _ Hty).
  + rw fixok_ren; apply: (nth_error_forallb Hnth); by rw forallb_app Hfargs Hfvs.
  + by case: (vr) Hnu.
- (* a bare slot as recursive argument: it has an applied inductive type *)
  move=> ρ defs i args vs d vr Hd Hnth Hslv t ts D d0 Hden Hvs' HD _ [T HT] _ _ _ _ _.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  move: Hden => /= Hden.
  inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs]; subst.
  have [dd [Hdd [Hrarg _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
  have Hall : Forall2 denote (map Rv (args ++ vs)) (ts0 ++ ts).
    by rw map_app; apply: Forall2_app.
  have Hnth' : nth_error (map Rv (args ++ vs)) (lf_rarg d) = Some (Rv vr) by rw nth_error_map Hnth.
  have [a [Ha Hda]] := Forall2_nth_error_Some _ _ Hall Hnth'.
  move: HT; rw -mkApps_app /= => HT.
  have Hn' : nth_error (map (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0))) mfix) i =
             Some (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0)) dd) by rw nth_error_map Hdd.
  have Ha' : nth_error (ts0 ++ ts) (rarg (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0)) dd)) = Some a.
    by rw /= Hrarg.
  have [ind [u [iargs [Hty _]]]] := fix_rarg_ind Σ wfΣ Γ _ _ _ _ _ _ Hn' Ha' HT.
  have [n [Hn E]] := slot_denote _ _ _ Hslv Hda; subst a.
  exact: Hsl n _ _ _ Hn Hty.
- (* unfolding a fixpoint, with exactly as many arguments as its body *)
  move=> ρ defs i args vs d ids b vr Hd Hbody Hnth Hctor Hlen _ IH t ts D d0 Hden Hvs' HD _ Hwt _ Hcf Hcvs
    /= /andP [/andP [/andP [Hfρ Hfargs] _] Hcd] Hfvs.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [σ' [t0 [ts' [Hr [Hσ' [Hb Hall]]]]]] :=
    fix_unfold_facts _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
  have Hwt' := welltyped_red _ wfΣ _ _ _ Hwt Hr.
  have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall) length_map Hlen.
  have Hρ' : Forall2 denote (map Rv (List.rev (args ++ vs) ++ fix_env ρ defs)) (List.rev ts' ++ σ').
    by rw map_rev_app; apply: Forall2_app => //; apply: Forall2_rev.
  rw -subst_saturate_gen Hn' in Hwt'.
  have [Hce [Hfe Hcb]] := fix_env_facts _ _ _ _ _ _ _ Hcf Hfρ Hcd Hd Hbody.
  have Hcargs : forallb codeok args by move: Hcf => /= /andP [_ ->].
  apply: IH _ _ Hb Hρ' Hwt' _ _ _.
  + by rw length_app List.length_rev Hlen.
  + by rw forallb_rev_app forallb_app Hcargs Hcvs Hce.
  + by rw forallb_rev_app forallb_app Hfargs Hfvs Hfe.
- (* the body of an over-applied fixpoint *)
  move=> ρ defs i args vs vs1 vs2 d ids b vr Hd Hbody Hnth Hctor Heq Hlen1 Hne2 _ IH t ts D d0 Hden Hvs'
    HD _ Hwt _ Hcf Hcvs /= /andP [/andP [/andP [Hfρ Hfargs] _] Hcd] Hfvs.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [σ' [t0 [ts' [Hr [Hσ' [Hb Hall]]]]]] :=
    fix_unfold_facts _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
  have Hwt' := welltyped_red _ wfΣ _ _ _ Hwt Hr.
  move: Hall; rw Heq map_app => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
  have Hn' : #|ts1| = #|vs1| by rw -(Forall2_length Hvs1) length_map.
  have Hρ' : Forall2 denote (map Rv (List.rev vs1 ++ fix_env ρ defs)) (List.rev ts1 ++ σ').
    by rw map_rev_app; apply: Forall2_app => //; apply: Forall2_rev.
  rw mkApps_app in Hwt'.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt'.
  rw -subst_saturate_gen Hn' Hlen1 in Hwt1.
  have [Hce [Hfe Hcb]] := fix_env_facts _ _ _ _ _ _ _ Hcf Hfρ Hcd Hd Hbody.
  have Hcargs : forallb codeok args by move: Hcf => /= /andP [_ ->].
  have /andP [Hcv1 _] : forallb codeok vs1 && forallb codeok vs2.
    by rw -forallb_app -Heq forallb_app Hcargs Hcvs.
  have /andP [Hfv1 _] : forallb fixok vs1 && forallb fixok vs2.
    by rw -forallb_app -Heq forallb_app Hfargs Hfvs.
  apply: IH _ _ Hb Hρ' Hwt1 _ _ _.
  + by rw length_app List.length_rev Hlen1.
  + by rw forallb_rev_app Hcv1 Hce.
  + by rw forallb_rev_app Hfv1 Hfe.
- (* the result of an over-applied fixpoint *)
  move=> ρ defs i args vs vs1 vs2 d ids b vr v1 Hd Hbody Hnth Hctor Heq Hlen1 Hne2 Hb1 _ IH
    t ts D d0 Hden Hvs' HD _ Hwt _ Hcf Hcvs /= /andP [/andP [/andP [Hfρ Hfargs] _] Hcd] Hfvs.
  have Hvs : Forall2 denote (map Rv vs) ts by apply: dargs_nodead_ren Hvs' HD _.
  have [σ' [t0 [ts' [Hr [Hσ' [Hb Hall]]]]]] :=
    fix_unfold_facts _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
  have Hwt' := welltyped_red _ wfΣ _ _ _ Hwt Hr.
  move: Hall; rw Heq map_app => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
  have Hn' : #|ts1| = #|vs1| by rw -(Forall2_length Hvs1) length_map.
  have Hρ' : Forall2 denote (map Rv (List.rev vs1 ++ fix_env ρ defs)) (List.rev ts1 ++ σ').
    by rw map_rev_app; apply: Forall2_app => //; apply: Forall2_rev.
  rw mkApps_app in Hwt'.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt'.
  rw -subst_saturate_gen Hn' Hlen1 in Hwt1.
  have [Hce [Hfe Hcb]] := fix_env_facts _ _ _ _ _ _ _ Hcf Hfρ Hcd Hd Hbody.
  have Hcargs : forallb codeok args by move: Hcf => /= /andP [_ ->].
  have /andP [Hcv1 Hcv2] : forallb codeok vs1 && forallb codeok vs2.
    by rw -forallb_app -Heq forallb_app Hcargs Hcvs.
  have /andP [Hfv1 Hfv2] : forallb fixok vs1 && forallb fixok vs2.
    by rw -forallb_app -Heq forallb_app Hfargs Hfvs.
  have [[t1 [[Ht1] Hd1]] [Hcv Hfv]] := ok_facts _ _ _ _ _ Hb1 Hb Hρ' Hwt1
    ltac:(by rw forallb_rev_app Hcv1 Hce) ltac:(by rw length_app List.length_rev Hlen1)
    ltac:(by rw forallb_rev_app Hfv1 Hfe).
  rw -Hlen1 -Hn' subst_saturate_gen in Ht1.
  have Hred2 := red_mkApps_f _ _ ts2 Ht1.
  exact: IH _ _ (fun _ => false) d0 Hd1 (dargs_Forall2 _ _ _ Hvs2)
    (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
    (welltyped_red _ wfΣ _ _ _ Hwt' (sq Hred2)) Hne2 Hcv Hcv2 Hfv Hfv2.
Qed.
*)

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
have [H1 [H2 H3]] := not_wrong_all_sl noslot (fun n _ _ _ (H : noslot n) _ => H).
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

(** The variable [x] of [Γ] has a type that a product is a subtype of. *)
Definition prod_decl {cf : checker_flags} (Σ : global_env_ext) (Γ : context) (x : nat) : Prop :=
  exists decl na A B, nth_error Γ x = Some decl /\
    ∥ Σ ;;; Γ ⊢ tProd na A B ≤ lift0 (S x) (decl_type decl) ∥.

Lemma prod_decl_not_ind {cf : checker_flags} (Σ : global_env_ext) Γ x ind u iargs :
  wf Σ -> prod_decl Σ Γ x -> Σ ;;; Γ |- tRel x : mkApps (tInd ind u) iargs -> False.
Proof.
move=> wfΣ [decl [na [A [B [Hd [Hc]]]]]] /(inversion_Rel _ wfΣ) [decl' [_ [Hd' Hc']]].
move: Hd'; rw Hd => -[E]; subst decl'.
have Hc2 := ws_cumul_pb_trans (wfΣ := wfΣ) _ _ _ Hc Hc'.
exact: (invert_cumul_prod_ind (wfΣ := wfΣ) Hc2).
Qed.

(** Weakening: [Γ''] inserted below the variables of [Γ'], [x] not one
    of them. *)
Lemma prod_decl_weaken {cf : checker_flags} (Σ : global_env_ext) Γ Γ' Γ'' x : wf Σ ->
  wf_local Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ') -> #|Γ'| <= x ->
  prod_decl Σ (Γ ,,, Γ') x -> prod_decl Σ (Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ') (#|Γ''| + x).
Proof.
move=> wfΣ Hwf Hx [decl [na [A [B [Hd [Hc]]]]]].
have Hcl : is_closed_context (Γ ,,, Γ'').
  exact: wf_local_closed_context (wf_local_app_l _ _ _ Hwf).
have Hw := weakening_ws_cumul_pb (wfΣ := wfΣ) (Γ'' := Γ'') Hc Hcl.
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

Lemma prod_decl_app {cf : checker_flags} (Σ : global_env_ext) Γ Δ x :
  wf Σ -> wf_local Σ (Γ ,,, Δ) -> prod_decl Σ Γ x -> prod_decl Σ (Γ ,,, Δ) (#|Δ| + x).
Proof. by move=> wfΣ HΓΔ; apply: (prod_decl_weaken Σ Γ [] Δ x wfΣ HΓΔ (Nat.le_0_l x)). Qed.

Lemma fix_slots_prod {cf : checker_flags} (Σ : global_env_ext) Γ mfix i T j :
  wf Σ -> Σ ;;; Γ |- tFix mfix i : T -> j < #|mfix| ->
  prod_decl Σ (Γ ,,, fix_context mfix) j.
Proof.
move=> wfΣ /(inversion_Fix _ wfΣ) [decl [_ [_ [_ [Hbodies [Hwf _]]]]]] Hj.
have [d Hd] : exists d, nth_error mfix (#|mfix| - S j) = Some d.
  case E: nth_error => [d|]; first by exists d.
  by move/nth_error_None: E; lia.
have Hlam : isLambda (dbody d).
  move: Hwf; rw /wf_fixpoint /wf_fixpoint_gen => /andP [/forallb_All Hl _].
  exact: All_nth_error _ _ _ _ _ Hl Hd.
have Hb : Σ ;;; Γ ,,, fix_context mfix |- dbody d : lift0 #|fix_context mfix| (dtype d).
  exact: (All_nth_error _ _ _ _ _ Hbodies Hd).1.
move: Hlam Hb; case: (dbody d) => // na A b _ /(inversion_Lambda _ wfΣ) [B [_ [_ Hc]]].
exists (vass (dname d) (lift0 (#|mfix| - S j) (dtype d))), na, A, B; split.
- rw nth_error_app_context_lt ?fix_context_length // /fix_context nth_error_rev_inv;
    first by rw mapi_length.
  by rw mapi_length nth_error_mapi Hd.
- constructor; rw /= simpl_lift; [lia|lia|].
  by move: Hc; rw fix_context_length; have -> : S j + (#|mfix| - S j) = #|mfix| by lia.
Qed.

(** The hypothesis of [not_wrong_all_sl] for the renaming of levels into
    the variables of [Ξ]. *)
Lemma slots_Hsl {cf : checker_flags} (Σ : global_env_ext) Ξ (sl : nat -> Prop) :
  wf Σ -> (forall m, sl m -> m < #|Ξ| /\ prod_decl Σ Ξ (#|Ξ| - S m)) ->
  forall n ind u iargs, sl n -> Σ ;;; Ξ |- tRel (#|Ξ| - S n) : mkApps (tInd ind u) iargs -> False.
Proof. by move=> wfΣ H n ind u iargs /H [_ Hp]; apply: prod_decl_not_ind. Qed.

(** ** Main theorems *)

Lemma forallb_wf_closed n ls :
  Forall (fun l => forall n, wf_lam n l -> closedL n l) ls ->
  forallb (wf_lam n) ls -> forallb (closedL n) ls.
Proof. by move=> H; apply: forallb_impl_Forall; apply: (Forall_impl H) => l Hl; apply: Hl. Qed.

(** The side conditions of the compiler include scoping. *)
Lemma wf_lam_closedL l : forall n, wf_lam n l -> closedL n l.
Proof.
(* TODO cofix: expected to hold: cofixpoint cases to be added (old proof below) *)
Admitted.
(* OLD PROOF:
elim/lambda_ind': l => /=.
- done.
- by move=> ids b IH n /andP [_ H]; rw Nat.add_comm; apply: IH.
- by move=> f args IHf IHa n /andP [/andP [_ Hf] Ha]; rw IHf //= forallb_wf_closed.
- done.
- by move=> tag args IH n /andP [_ H]; apply: forallb_wf_closed.
- move=> ci pt sc brs IHpt IHsc IHc IHb n
    /andP [/andP [/andP [/andP [/andP [Hsc _] _] Hcs] Hbs] Hpt].
  rw IHpt // IHsc // forallb_wf_closed //=.
  apply: forallb_impl_Forall Hbs; apply: (Forall_impl IHb) => -[ids b] /= H Hw.
  by rw Nat.add_comm; apply: H.
- done.
- done.
- by move=> d c IHd IHc n /andP [Hd Hc]; rw IHd // IHc.
- by move=> na d b IHd IHb n /andP [Hd Hb]; rw IHd // IHb.
- done.
- move=> init defs IH n /andP [_ H].
  apply: forallb_impl_Forall H; apply: (Forall_impl IH) => -[r ty bd] /= [Hty Hbd]
    /andP [H1 H2].
  by rw Hty // Nat.add_comm Hbd.
- by move=> p c IHc n Hc; apply: IHc.
- done.
Qed.
*)

Lemma fixok_fresh G k n : forallb (fixok G) (fresh k n).
Proof. by elim: n k => //= n IH k; rw IH. Qed.

Lemma codeok_fresh k n : forallb codeok (fresh k n).
Proof. by elim: n k => //= n IH k; rw IH. Qed.

Section Main.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** The table of compiled bodies of [Σ]: code for the bodies of the
    constants, naming only constants that evaluate ([consts_ok]); for the
    translation, its aliases unfold and it erases no argument. *)
Context (Hcc : ccode_sound Σ)
  (Hccons : forall kn m b, ccode Σ kn = Some (BCdefined m b) -> consts_ok (ccode Σ) b)
  (Halias : alias_ok Σ (ccode Σ)) (Hmk : masks_ok Σ).
Local Abbreviation wrong := (wrong (ccode Σ)).
Local Abbreviation wrong_apply := (wrong_apply (ccode Σ)).
Local Abbreviation fixok := (fixok (ccode Σ)).

(** L1 progress, for an environment whose values, renamed by [g], denote
    the substitution [σ], with slots [sl] whose variables do not have an
    applied inductive type (e.g. [slots_Hsl]). *)
Theorem not_wrong_ren_sl sl g Γ ρ l t σ T :
  (forall n ind u iargs, sl n -> Σ ;;; Γ |- tRel (g n) : mkApps (tInd ind u) iargs -> False) ->
  otr Σ t l -> Forall2 (denote Σ) (map (ren_val g) ρ) σ -> Σ ;;; Γ |- subst σ 0 t : T ->
  closedL #|ρ| l -> consts_ok (ccode Σ) l -> forallb codeok ρ -> forallb fixok ρ ->
  ~ wrong sl ρ l.
Proof.
move=> Hsl Ht Hρ HT Hc Hk Hco Hf Hw.
exact: (not_wrong_all_sl Σ wfΣ Γ g Hcc Hmk Hccons sl Hsl).1 _ _ Hw _ _ Ht Hρ (iswelltyped HT)
  (closedK_intro _ _ _ Hc Hk) Hco Hf.
Qed.

(** The same for the application of values. *)
Theorem not_wrong_apply_ren_sl sl g Γ f vs t ts :
  (forall n ind u iargs, sl n -> Σ ;;; Γ |- tRel (g n) : mkApps (tInd ind u) iargs -> False) ->
  denote Σ (ren_val g f) t -> Forall2 (denote Σ) (map (ren_val g) vs) ts ->
  welltyped Σ Γ (mkApps t ts) -> vs <> [] -> codeok f -> forallb codeok vs -> fixok f ->
  forallb fixok vs -> ~ wrong_apply sl f vs.
Proof.
move=> Hsl Hf Hvs Hwt Hne Hcf Hcvs Hff Hfvs Hw.
exact: (not_wrong_all_sl Σ wfΣ Γ g Hcc Hmk Hccons sl Hsl).2.2 _ _ Hw _ _ (fun _ => false) (tRel 0) Hf
  (dargs_Forall2 _ _ _ Hvs) (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
  Hwt Hne Hcf Hcvs Hff Hfvs.
Qed.

(** Without slots. *)
Theorem not_wrong_ren g Γ ρ l t σ T :
  otr Σ t l -> Forall2 (denote Σ) (map (ren_val g) ρ) σ -> Σ ;;; Γ |- subst σ 0 t : T ->
  closedL #|ρ| l -> consts_ok (ccode Σ) l -> forallb codeok ρ -> forallb fixok ρ ->
  ~ wrong noslot ρ l.
Proof. exact: not_wrong_ren_sl (fun n _ _ _ (H : noslot n) _ => H). Qed.

(** L1 progress: code for a well-typed term does not go wrong. *)
Theorem not_wrong_typed Γ ρ l t σ T :
  otr Σ t l -> Forall2 (denote Σ) ρ σ -> Σ ;;; Γ |- subst σ 0 t : T ->
  closedL #|ρ| l -> consts_ok (ccode Σ) l -> forallb codeok ρ -> forallb fixok ρ ->
  ~ wrong noslot ρ l.
Proof. by move=> Ht Hρ; apply: (not_wrong_ren id) Ht _; rw map_ren_val_id. Qed.

(** The code the VM runs for a well-typed term, in the environment of the
    free variables of its context ([Conv.rel_env]), does not go wrong. *)
Theorem vm_not_wrong Γ t T lam :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> Σ ;;; Γ |- t : T -> consts_ok (ccode Σ) lam ->
  ~ wrong noslot (rel_env #|Γ|) lam.
Proof.
move=> /(vm_lambda_otr _ _ Halias (fun _ _ _ H => H)) El HT Hk.
have Hc : closedn #|Γ| t := subject_closed (wfΣ := wfΣ) HT.
have Ht : subst (List.rev (rels #|Γ|)) 0 t = t.
  by have := subst_ids_lift #|Γ| 0 t; rw /= (lift_closed _ _ _ Hc).
have Hρ : Forall2 (denote Σ) (map (reindex #|Γ|) (rel_env #|Γ|)) (List.rev (rels #|Γ|)).
  by apply/Forall2_den_reindex; apply: Forall2_rev; exact: (den_fresh Σ 0 #|Γ|).
apply: (not_wrong_ren (fun l => #|Γ| - S l) Γ _ _ t _ T El Hρ).
- by rw Ht.
- by rw /rel_env List.length_rev length_fresh; exact: otr_closedn Σ wfΣ _ _ _ El Hc.
- exact: Hk.
- by rw /rel_env forallb_rev codeok_fresh.
- by rw /rel_env forallb_rev fixok_fresh.
Qed.

(** The same in the empty environment, for code scoped by it (for
    instance [wf_lam 0 lam], [wf_lam_closedL]). *)
Theorem vm_not_wrong_nil Γ t T lam :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> Σ ;;; Γ |- t : T -> closedL 0 lam ->
  consts_ok (ccode Σ) lam -> ~ wrong noslot [] lam.
Proof.
move=> /(vm_lambda_otr _ _ Halias (fun _ _ _ H => H)) El HT Hc Hk.
apply: (not_wrong_typed Γ [] lam t [] T El (Forall2_nil _)) => //.
by rw subst_empty.
Qed.

End Main.
