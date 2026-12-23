(** * Eta: equality up to universes at full application

    [EtaDefs.compare_eta] compares the universe instances of inductive
    types and constructors as if they were fully applied, in
    [eta_variance_env Σ]. This file shows that it contains MetaRocq's
    [compare_term] ([compare_term_eta]: at any number of arguments the
    variance of the modified environment is no stricter: an inductive is
    compared by its variance or for equality, a constructor up to the
    length of its instance), that it is an equivalence
    ([compare_eta_sym], [compare_eta_trans]) and a congruence for stack
    entries ([compare_eta_fill], [compare_eta_zipc]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICInduction PCUICPosition.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules EtaDefs EtaDom.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The modified environment *)

Lemma lookup_env_eta (Σ : global_env) kn :
  lookup_env (eta_variance_env Σ) kn = option_map eta_var_decl (lookup_env Σ kn).
Proof.
  rw /lookup_env /=; elim: (declarations Σ) => [|[k d] l ih] //=.
  by case: eqb.
Qed.

Lemma cmp_global_instance_eta (Σ : global_env) cmpu pb gr napp napp' u u' :
  cmp_global_instance Σ cmpu pb gr napp u u' ->
  cmp_global_instance (eta_variance_env Σ) cmpu pb gr napp' u u'.
Proof.
  have hle : forall v, cmp_opt_variance cmpu pb AllEqual u u' -> v <> AllIrrelevant ->
      cmp_opt_variance cmpu pb v u u'.
  { by case=> //= v h _; left. }
  have hirr : cmp_opt_variance cmpu pb AllEqual u u' -> cmp_opt_variance cmpu pb AllIrrelevant u u'.
  { by move=> /= h; exact: Forall2_length h. }
  rw /cmp_global_instance_gen /global_variance_gen /lookup_constructor_gen /lookup_inductive_gen.
  rw /lookup_minductive_gen.
  case: gr => // [ind|ind k]; cbn -[lookup_env]; rw (lookup_env_eta Σ).
  - case: (lookup_env Σ _) => [[c|m]|] //=.
    rw nth_error_map; case: nth_error => [i|] //=.
    case: (ind_variance m) => [v|]; last by case: destArity => [[ctx s]|] //; case: (_ <=? _).
    by case: destArity => [[ctx s]|] //; case: (_ <=? _) => // h; apply: hle.
  - case: (lookup_env Σ _) => [[c|m]|] //=.
    rw nth_error_map; case: nth_error => [i|] //=.
    rw nth_error_map; case: nth_error => [cd|] //=.
    by case: (_ <=? napp) => // h; apply: hirr.
Qed.

(** ** [compare_term] is included in [compare_eta] *)

Lemma eq_term_upto_univ_eta (Σ : global_env) cu cs pb napp t u :
  eq_term_upto_univ_napp Σ cu cs pb napp t u ->
  eq_term_upto_univ_napp (eta_variance_env Σ) cu cs pb napp t u.
Proof.
  elim/term_forall_list_ind: t pb napp u => /=.
  all: try by move=> *; match goal with h : eq_term_upto_univ_napp _ _ _ _ _ _ _ |- _ =>
    depelim h end; constructor.
  - move=> ev l hl pb napp u h; depelim h; constructor.
    by apply: (All2_impl (All2_All_mix_left hl a)) => x y [hx hxy]; apply: hx.
  - move=> na A ihA B ihB pb napp u h; depelim h; constructor; [done|exact: ihA|exact: ihB].
  - move=> na A ihA B ihB pb napp u h; depelim h; constructor; [done|exact: ihA|exact: ihB].
  - move=> na d ihd A ihA b ihb pb napp u h; depelim h; constructor;
      [done|exact: ihd|exact: ihA|exact: ihb].
  - move=> f a ihf iha pb napp u h; depelim h; constructor; [exact: ihf|exact: iha].
  - by move=> i u pb napp t h; depelim h; constructor; exact: cmp_global_instance_eta c.
  - by move=> i k u pb napp t h; depelim h; constructor; exact: cmp_global_instance_eta c.
  - move=> ci [pars u ctx ret] [hpar [_ hret]] c ihc brs hbrs pb napp t h; depelim h.
    case: e => /= [hp [hu [hc hr]]].
    constructor => //=.
    + rw /eq_predicate /=; split; [|split; [done|split]].
      * by apply: (All2_impl (All2_All_mix_left hpar hp)) => x y [hx hxy]; apply: hx.
      * exact: hc.
      * exact: hret.
    + exact: ihc.
    + apply: (All2_impl (All2_All_mix_left hbrs e0)) => x y [[_ hx] [h1 h2]].
      split; [exact: h1|exact: hx].
  - by move=> pr c ihc pb napp u h; depelim h; constructor; exact: ihc.
  - move=> m n hm pb napp u h; depelim h; constructor.
    apply: (All2_impl (All2_All_mix_left hm e)) => x y [[h1 h2] [e1 [e2 [e3 e4]]]].
    by split; [exact: h1|split; [exact: h2|split]].
  - move=> m n hm pb napp u h; depelim h; constructor.
    apply: (All2_impl (All2_All_mix_left hm e)) => x y [[h1 h2] [e1 [e2 [e3 e4]]]].
    by split; [exact: h1|split; [exact: h2|split]].
  - move=> [? []] /=.
    1-3: by move=> x _ pb napp u h; depelim h; depelim o; constructor; constructor.
    move=> a [h1 [h2 h3]] pb napp u h; depelim h; depelim o; constructor; constructor => //=.
    + exact: (h2 _ _ _ e).
    + exact: (h1 _ _ _ e0).
    + by apply: (All2_impl (All2_All_mix_left h3 a1)) => x y [hx hxy]; apply: hx.
Qed.

Lemma compare_term_eta {cf : checker_flags} (Σ : global_env) φ t u :
  compare_term Σ φ Conv t u -> compare_eta Σ φ t u.
Proof. exact: eq_term_upto_univ_eta. Qed.

(** ** An equivalence and a congruence *)

Section Cmp.
Context {cf : checker_flags} (Σ : global_env) (φ : UnivConstraintSet.t).

Lemma compare_eta_refl t : compare_eta Σ φ t t.
Proof. rw /compare_eta /compare_term; reflexivity. Qed.

Lemma compare_eta_sym t u : compare_eta Σ φ t u -> compare_eta Σ φ u t.
Proof. rw /compare_eta /compare_term => h; symmetry; exact: h. Qed.

Lemma compare_eta_trans t u v :
  compare_eta Σ φ t u -> compare_eta Σ φ u v -> compare_eta Σ φ t v.
Proof. rw /compare_eta /compare_term => h1 h2; etransitivity; [exact: h1|exact: h2]. Qed.

Lemma compare_eta_napp n t u :
  compare_eta Σ φ t u ->
  eq_term_upto_univ_napp (eta_variance_env Σ) (compare_universe φ) (compare_sort φ) Conv n t u.
Proof.
  move=> h; refine (eq_term_upto_univ_impl _ _ _ _ _ Conv Conv 0 n _ _ _ _ _ _ _ h).
  all: try (by move=> ? ?); try lia.
Qed.

#[local] Abbreviation E n :=
  (eq_term_upto_univ_napp (eta_variance_env Σ) (compare_universe φ) (compare_sort φ) Conv n).

Lemma compare_eta_fill t u se :
  compare_eta Σ φ t u -> compare_eta Σ φ (fill_hole t se) (fill_hole u se).
Proof.
  move=> h; have hr n x : E n x x by reflexivity.
  have hl l : All2 (E 0) l l by apply: All2_refl => x; exact: hr.
  have hm (l : mfixpoint term) : All2 (fun d d' => E 0 d.(dtype) d'.(dtype) ×
      E 0 d.(dbody) d'.(dbody) × d.(rarg) = d'.(rarg) × eq_binder_annot d.(dname) d'.(dname)) l l.
  { by apply: All2_refl => d; split; [exact: hr|split; [exact: hr|split]]. }
  have hb (l : list (branch term)) : All2 (fun b b' =>
      eq_context_upto_names b.(bcontext) b'.(bcontext) × E 0 b.(bbody) b'.(bbody)) l l.
  { by apply: All2_refl => b; split; [reflexivity|exact: hr]. }
  case: se => /=; rw /compare_eta /compare_term.
  - by move=> v; constructor; [exact: compare_eta_napp|exact: hr].
  - by move=> v; constructor; [exact: hr|exact: h].
  - by move=> *; constructor; [exact: hr|exact: h].
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx /=; constructor; apply: All2_app; try exact: hm;
      constructor; try exact: hm.
    + by split; [exact: h|split; [exact: hr|split]].
    + by split; [exact: hr|split; [exact: h|split]].
  - by move=> *; constructor; [exact: hr|exact: h].
  - move=> [[m1 [na bo ra|na ty ra]] m2] idx /=; constructor; apply: All2_app; try exact: hm;
      constructor; try exact: hm.
    + by split; [exact: h|split; [exact: hr|split]].
    + by split; [exact: hr|split; [exact: h|split]].
  - move=> ci [p1 p2 ui ctx ret|pars ui ctx] c brs /=; constructor; try exact: hr; try exact: hb.
    + split; last by split; [reflexivity|split; [reflexivity|exact: hr]].
      by apply: All2_app; [exact: hl|constructor; [exact: h|exact: hl]].
    + by split; [exact: hl|split; [reflexivity|split; [reflexivity|exact: h]]].
  - move=> ci [pars ui ctx ret] brs; constructor; [|exact: h|exact: hb].
    by split; [exact: hl|split; [reflexivity|split; [reflexivity|exact: hr]]].
  - move=> ci [pars ui ctx ret] c [[b1 [bctx]] b2] /=; constructor; [|exact: hr|].
    + by split; [exact: hl|split; [reflexivity|split; [reflexivity|exact: hr]]].
    + by apply: All2_app; [exact: hb|constructor; [split; [reflexivity|exact: h]|exact: hb]].
  - by move=> p; constructor.
  - by move=> na B; constructor; [|exact: h|exact: hr].
  - by move=> na A; constructor; [|exact: hr|exact: h].
  - by move=> na b; constructor; [|exact: h|exact: hr].
  - by move=> na A; constructor; [|exact: hr|exact: h].
  - by move=> na B b; constructor; [|exact: h|exact: hr|exact: hr].
  - by move=> na b b'; constructor; [|exact: hr|exact: h|exact: hr].
  - by move=> na b B; constructor; [|exact: hr|exact: hr|exact: h].
  - by move=> l v d; constructor; constructor => //=; reflexivity.
  - by move=> l v ty; constructor; constructor => //=; reflexivity.
  - move=> l bef aft d ty; constructor; constructor => //=.
    + reflexivity.
    + by apply: All2_app; [exact: hl|constructor; [exact: h|exact: hl]].
Qed.

Lemma compare_eta_zipc t u π :
  compare_eta Σ φ t u -> compare_eta Σ φ (zipc t π) (zipc u π).
Proof. elim: π t u => [|se π ih] t u //= h; apply: ih; exact: compare_eta_fill. Qed.

End Cmp.
