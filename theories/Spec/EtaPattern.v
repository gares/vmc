(** * Eta: the consequences of the pattern condition on the rules

    [EtaDefs.re_pattern] says that a redex is a head constant applied to
    linear patterns ([rpat]), and that every instance of the same patterns
    is a redex with the same right-hand side. The proof of [eta_inv_x]
    uses three consequences of it, derived here:
    - [re_erase]: a left-hand side whose lambda domains are erased is a
      left-hand side, with the same right-hand side up to erasure (no
      pattern looks into a lambda);
    - [re_peta]: parallel eta steps inside the arguments of a left-hand
      side leave a left-hand side, whose right-hand side is a parallel eta
      reduct of the old one (eta never applies at a literal, and the
      instance of a pattern variable is arbitrary);
    - [re_peta_inv]: the converse, for eta-expansions of the arguments
      that keep the literals literals. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst.
From VMC.Spec Require Import RewRules EtaDefs EtaBasic EtaConfl.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Patterns *)

Lemma rpat_inst_map f ps xss : rpat_inst ps xss -> rpat_inst ps (map (map f) xss).
Proof.
  elim=> [|p ps' xs xss' e _ ih] /=; constructor => //.
  by rw length_map.
Qed.

Lemma erase_dom_rpat_fill p xs :
  #|xs| = rpat_arity p -> erase_dom (rpat_fill p xs) = rpat_fill p (map erase_dom xs).
Proof. by case: p => [|i|f|u n] /=; case: xs => [|x [|y xs]] //=. Qed.

Lemma map_erase_dom_rpat_fill ps xss : rpat_inst ps xss ->
  map erase_dom (map2 rpat_fill ps xss) = map2 rpat_fill ps (map (map erase_dom) xss).
Proof.
  elim=> [|p ps' xs xss' e _ ih] //=.
  by rw ih (erase_dom_rpat_fill _ _ e).
Qed.

Lemma peta_rpat_fill p xs a' : #|xs| = rpat_arity p -> peta (rpat_fill p xs) a' ->
  ∑ xs', [× a' = rpat_fill p xs', #|xs'| = rpat_arity p & All2 peta xs xs'].
Proof.
  case: p => [|i|f|u n]; case: xs => [|x [|y xs]] //= e.
  - by move=> h; exists [a']; split => //; constructor.
  - move/peta_tPrim_inv => [q [-> o]]; exists []; split => //.
    by move E: (primInt; primIntModel i) o => z o; case: o E => // ? [<-].
  - move/peta_tPrim_inv => [q [-> o]]; exists []; split => //.
    by move E: (primFloat; primFloatModel f) o => z o; case: o E => // ? [<-].
  - move/peta_tPrim_inv => [q [-> o]].
    move E: (primArray; _) o => z o; case: o E => // a1 a2 hu hd ht hv E.
    have {}E : a1 = {| array_universe := u; array_type := x; array_default := y;
      array_value := xs |} by case: E.
    subst a1; case: a2 hu hd ht hv => u2 t2 d2 v2 /= <- hd ht hv.
    exists (t2 :: d2 :: v2); split => //=.
    + by rw -(All2_length hv) e.
    + by apply: All2_cons => //; apply: All2_cons.
Qed.

Lemma peta_rpat_fill_inv p xs' a : #|xs'| = rpat_arity p -> peta a (rpat_fill p xs') ->
  (is_prim_lit (rpat_fill p xs') -> is_prim_lit a) ->
  ∑ xs, [× a = rpat_fill p xs, #|xs| = rpat_arity p & All2 peta xs xs'].
Proof.
  case: p => [|i|f|u n]; case: xs' => [|x [|y xs']] //= e.
  - by move=> h _; exists [a]; split => //; constructor.
  - move=> h /(_ isT); case: a h => // q /peta_tPrim_inv [q' [[<-] o]] _; exists []; split => //.
    by move E: (primInt; primIntModel i) o => z o; case: o E => // ? [<-].
  - move=> h /(_ isT); case: a h => // q /peta_tPrim_inv [q' [[<-] o]] _; exists []; split => //.
    by move E: (primFloat; primFloatModel f) o => z o; case: o E => // ? [<-].
  - move=> h /(_ isT); case: a h => // q /peta_tPrim_inv [q' [[<-] o]] _.
    move E: (primArray; _) o => z o; case: o E => // a1 a2 hu hd ht hv E.
    have {}E : a2 = {| array_universe := u; array_type := x; array_default := y;
      array_value := xs' |} by case: E.
    subst a2; case: a1 hu hd ht hv => u2 t2 d2 v2 /= -> hd ht hv.
    exists (t2 :: d2 :: v2); split => //=.
    + by rw (All2_length hv) e.
    + by apply: All2_cons => //; apply: All2_cons.
Qed.

Lemma All2_peta_rpat_fill ps xss args' : rpat_inst ps xss ->
  All2 peta (map2 rpat_fill ps xss) args' ->
  ∑ xss', [× args' = map2 rpat_fill ps xss', rpat_inst ps xss' & All2 (All2 peta) xss xss'].
Proof.
  move=> hi; elim: hi args' => [|p ps' xs xss0 e _ ih] args' /= h.
  - by inversion h; subst; exists []; split => //; constructor.
  - inversion h as [|? a' ? l' hp hl]; subst.
    have [xs' [-> e' hxs]] := peta_rpat_fill _ _ _ e hp.
    have [xss' [-> hi' hall]] := ih _ hl.
    by exists (xs' :: xss'); split => //; constructor.
Qed.

Lemma All2_peta_rpat_fill_inv ps xss' args : rpat_inst ps xss' ->
  All2 (fun a a' => peta a a' × (is_prim_lit a' -> is_prim_lit a)) args (map2 rpat_fill ps xss') ->
  ∑ xss, [× args = map2 rpat_fill ps xss, rpat_inst ps xss & All2 (All2 peta) xss xss'].
Proof.
  move=> hi; elim: hi args => [|p ps' xs' xss0 e _ ih] args /= h.
  - by inversion h; subst; exists []; split => //; constructor.
  - inversion h as [|a ? l ? [hp hlit] hl]; subst.
    have [xs [-> e' hxs]] := peta_rpat_fill_inv _ _ _ e hp hlit.
    have [xss [-> hi' hall]] := ih _ hl.
    by exists (xs :: xss); split => //; constructor.
Qed.

Lemma All2_peta_concat xss xss' : All2 (All2 peta) xss xss' -> All2 peta (concat xss) (concat xss').
Proof. by elim=> [|xs xs' l l' h _ ih] //=; exact: All2_app. Qed.

Lemma lift_rpat_fill n k p xs : #|xs| = rpat_arity p ->
  lift n k (rpat_fill p xs) = rpat_fill p (map (lift n k) xs).
Proof. by case: p => [|i|f|u m] /=; case: xs => [|x [|y xs]] //=. Qed.

Lemma map_lift_rpat_fill n k ps xss : rpat_inst ps xss ->
  map (lift n k) (map2 rpat_fill ps xss) = map2 rpat_fill ps (map (map (lift n k)) xss).
Proof.
  elim=> [|p ps' xs xss' e _ ih] //=.
  by rw ih (lift_rpat_fill _ _ _ _ e).
Qed.

Lemma rpat_ntrail_split K ps : K <= rpat_ntrail ps -> ∑ ps1, ps = ps1 ++ repeat rp_var K.
Proof.
  rw /rpat_ntrail => h.
  suff [qs e] : ∑ qs, List.rev ps = repeat rp_var K ++ qs.
  { exists (List.rev qs); rw -(rev_involutive ps) e rev_app_distr.
    by rw rev_repeat. }
  elim: K (List.rev ps) h => [|K ih] [|p qs] //= h.
  - by exists [].
  - by exists (p :: qs).
  - lia.
  - case: p h => //= h; [|lia..].
    have [qs' ->] := ih qs ltac:(lia).
    by exists qs'.
Qed.

Lemma rpat_inst_repeat_var K xss : rpat_inst (repeat rp_var K) xss ->
  ∑ ys, xss = map (fun x => [x]) ys × map2 rpat_fill (repeat rp_var K) xss = ys.
Proof.
  elim: K xss => [|K ih] xss /= h.
  - by inversion h; subst; exists [].
  - inversion h as [|? xs ? xss0 e hl]; subst; clear h.
    move: e hl; case: xs => [|x [|? ?]] // _ hl.
    have [ys [-> e]] := ih _ hl.
    by exists (x :: ys); split => //=; rw e.
Qed.

Lemma rpat_inst_repeat_var_map K ys : #|ys| = K ->
  rpat_inst (repeat rp_var K) (map (fun x => [x]) ys).
Proof.
  elim: K ys => [|K ih] [|y ys] //= e; first by constructor.
  by constructor => //; apply: ih; lia.
Qed.

Lemma map2_rpat_fill_var ys : map2 rpat_fill (repeat rp_var #|ys|) (map (fun x => [x]) ys) = ys.
Proof. by elim: ys => //= y ys ->. Qed.

(** ** The consequences *)

Section Rules.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma re_erase (HE : rew_rules_eta R) Σ t u : rew_env Σ -> rew_step Σ t u ->
  ∑ u', rew_step Σ (erase_dom t) u' × (erase_dom u' = erase_dom u).
Proof.
  move=> hE h; have [kn [ui [ps [xss [r [-> -> hi hr hall]]]]]] := re_pattern HE Σ _ _ hE h.
  exists (subst0 (concat (map (map erase_dom) xss)) r); split.
  - rw erase_dom_mkApps /= (map_erase_dom_rpat_fill _ _ hi).
    exact: hall _ (rpat_inst_map _ _ _ hi).
  - rw !erase_dom_subst0 -concat_map map_map; f_equal; apply: map_ext => x.
    exact: erase_dom_idem.
Qed.

Lemma re_peta (HE : rew_rules_eta R) Σ kn ui args args' u : rew_env Σ ->
  rew_step Σ (mkApps (tConst kn ui) args) u -> All2 peta args args' ->
  ∑ u', rew_step Σ (mkApps (tConst kn ui) args') u' × peta u u'.
Proof.
  move=> hE h hp; have [kn' [ui' [ps [xss [r [E -> hi hr hall]]]]]] := re_pattern HE Σ _ _ hE h.
  move/mkApps_eq_inj: E => /(_ erefl erefl) [[-> ->] eargs]; subst args.
  have [xss' [-> hi' hxs]] := All2_peta_rpat_fill _ _ _ hi hp.
  exists (subst0 (concat xss') r); split; first exact: hall _ hi'.
  exact: peta_subst_proof (All2_peta_concat _ _ hxs) hr (peta_refl r).
Qed.

Lemma re_peta_inv (HE : rew_rules_eta R) Σ kn ui args args' u' : rew_env Σ ->
  rew_step Σ (mkApps (tConst kn ui) args') u' ->
  All2 (fun a a' => peta a a' × (is_prim_lit a' -> is_prim_lit a)) args args' ->
  ∑ u, rew_step Σ (mkApps (tConst kn ui) args) u × peta u u'.
Proof.
  move=> hE h hp; have [kn' [ui' [ps [xss' [r [E -> hi hr hall]]]]]] := re_pattern HE Σ _ _ hE h.
  move/mkApps_eq_inj: E => /(_ erefl erefl) [[-> ->] eargs]; subst args'.
  have [xss [-> hi' hxs]] := All2_peta_rpat_fill_inv _ _ _ hi hp.
  exists (subst0 (concat xss) r); split; first exact: hall _ hi'.
  exact: peta_subst_proof (All2_peta_concat _ _ hxs) hr (peta_refl r).
Qed.

End Rules.
