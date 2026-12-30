(** * L1: correctness of the passes of the VM compiler ([Optimize.v])

    Every pass the VM compiler runs between [lambda_of_term] and code
    generation preserves [otr] (Otr.v): the code it produces is still code
    for the translated term, up to substitutive reduction.
    - [lval_pass_otr]: pre-building constant blocks ([Lval]);
    - [simplify_otr]: [simplify], for any fuel (on fuel exhaustion the pass
      falls back to the plain substitution [csubst], [csubst_otr]);
    - [remove_let_otr]: [remove_let] (its soundness does not depend on the
      occurrence check [occur_once]);
    - [vm_lambda_otr]: the code [vm_lambda_of_term] gives to the VM is code
      for the term, when its instances have the size of their universe
      context ([insts_ok], which the delta reduction of aliases needs); a
      typed term has them ([typing_insts_ok]).

    The substitutions of the passes ([sub]) are related to the
    substitutions of the sigma calculus of MetaRocq by [compat s σ]: the
    lambda term [s i] is code for the term [σ i]. Then a pass run under [s]
    on code for [t] gives code for [inst σ t]. *)

From Stdlib Require Import List PeanoNat Lia Wf_nat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICTyping PCUICSize.
From VMC.Lambda Require Import Syntax Translate Eval Optimize Otr Ctable LiftL OtrInst Denote.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.
Local Open Scope sigma_scope.
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require Import PrimOps ArrOps PrimRed RewRules RewTyping RewTypingInd RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section Passes.
Context (Σ : global_env).

(** ** Compatible substitutions *)

Definition compat (s : sub) (σ : nat -> term) : Prop := forall i, otr Σ (σ i) (s i).

Lemma compat_ext s σ σ' : σ =1 σ' -> compat s σ -> compat s σ'.
Proof. by move=> E H i; rw -(E i). Qed.

Lemma compat_id : compat sid ids.
Proof. by move=> i; apply: o_rel. Qed.

Lemma compat_scons s σ a d : otr Σ a d -> compat s σ -> compat (scons d s) (a ⋅ σ).
Proof. by move=> Ha Hs [|i] /=; [apply: Ha | apply: Hs]. Qed.

(** The hypothesis of the substitution lemma for [csubst]: compatibility
    under any number of binders. *)
Definition csg (s : sub) (σ : nat -> term) : Prop := forall j, compat (sliftn j s) (⇑^j σ).

Lemma csg_up n s σ : csg s σ -> csg (sliftn n s) (⇑^n σ).
Proof.
move=> H j; rw -sliftn_add; apply: compat_ext (H (j + n)).
exact: Upn_Upn.
Qed.

Lemma csg_compat s σ : csg s σ -> compat s σ.
Proof. by move=> H; apply: compat_ext (H 0); apply: Upn_0. Qed.

Lemma sliftn_lift_spec k n s :
  (forall i, s i = Lrel (if n <=? i then k + i else i)) ->
  forall m i, sliftn m s i = Lrel (if m + n <=? i then k + i else i).
Proof.
move=> H; elim=> [|m IH] i //= ; rw /slift.
case: i => [|i] //; rw IH /=.
by case: (m + n <=? i) => //; f_equal; lia.
Qed.

Lemma lift_lam_csubst l : forall k n s,
  (forall i, s i = Lrel (if n <=? i then k + i else i)) -> lift_lam k n l = csubst s l.
Proof.
elim/lambda_ind_all: l.
- by move=> i k n s H /=; rw H; case: (n <=? i).
- by move=> ns b IH k n s H /=; rw (IH k (#|ns| + n) (sliftn #|ns| s)) //; apply: sliftn_lift_spec.
- move=> f args IHf IHa k n s H /=; rw (IHf k n s H); f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => a Ha; apply: Ha.
- by [].
- move=> tag args IHa k n s H /=; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => a Ha; apply: Ha.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs k n s H.
  rw (IHpt k n s H) (IHsc k n s H); f_equal; f_equal.
  + by apply: map_ext_Forall; apply: (Forall_impl IHcs) => a Ha; apply: Ha.
  + apply: map_ext_Forall; apply: (Forall_impl IHbs) => -[ids b] /= Hb; f_equal.
    by apply: Hb; apply: sliftn_lift_spec.
- by [].
- by [].
- by move=> d c IHd IHc k n s H /=; rw (IHd k n s H) (IHc k n s H).
- move=> na d b IHd IHb k n s H /=; rw (IHd k n s H) (IHb k (S n) (slift s)) //.
  exact: (sliftn_lift_spec k n s H 1).
- by [].
- move=> init defs IH k n s H /=; f_equal.
  apply: map_ext_Forall; apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb].
  rw (Ht k n s H) (Hb k (#|defs| + n) (sliftn #|defs| s)) //.
  exact: sliftn_lift_spec.
- by move=> p c IHc k n s H /=; rw (IHc k n s H).
- move=> init defs IH k n s H /=; f_equal.
  apply: map_ext_Forall; apply: (Forall_impl IH) => -[ty bd] /= [Ht Hb].
  rw (Ht k n s H) (Hb k (#|defs| + n) (sliftn #|defs| s)) //.
  exact: sliftn_lift_spec.
- by [].
- by [].
- move=> kn op args IHa k n s H /=; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => a Ha; apply: Ha.
- move=> args def IHa IHd k n s H /=; rw (IHd k n s H); f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => a Ha; apply: Ha.
- move=> kn u op args IHa k n s H /=; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => a Ha; apply: Ha.
Qed.

Lemma csubst_otr_gen l : forall s σ t, csg s σ -> otr Σ t l -> otr Σ (inst σ t) (csubst s l).
Proof.
elim/lambda_ind_otr: l.
- by move=> n s σ t Hs H; apply: otr_Lrel_inst H _; apply: csg_compat.
- move=> ns b IH s σ t Hs H; apply: otr_mkLlam; apply: otr_Llam_inst H _ => T HT.
  by apply: IH HT; apply: csg_up.
- move=> f args IHf IHa s σ t Hs H; apply: otr_Lapp_inst H _ _ _ _.
  + by move=> T HT; apply: IHf.
  + by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
  + by move=> kn u ->.
  + by [].
- by move=> tag s σ t _; apply: otr_Lint_inst.
- move=> tag args IHa s σ t Hs H; apply: otr_Lmakeblock_inst H _.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs s σ t Hs H.
  apply: (otr_Lcase_inst _ _ _ _ _ _ _ _ _ (fun n => csubst (sliftn n s)) H).
  + move=> ns lt T Ept HT; exists (csubst (sliftn #|ns| s) lt); split.
    * by rw Ept (op_mkLlam csubst csubst_Llam).
    * by apply: (IHpt _ _ Ept) HT; apply: csg_up.
  + by move=> T HT; apply: IHsc.
  + by apply: (Forall_impl IHcs) => a Ha T HT; apply: Ha.
  + by apply: (Forall_impl IHbs) => a Ha T HT; apply: Ha HT; apply: csg_up.
- by move=> so s σ t _; apply: otr_Lsort_inst.
- by move=> ind u s σ t _; apply: otr_Lind_inst.
- move=> d c IHd IHc IHb s σ t Hs H.
  apply: (otr_Lprod_inst _ _ _ _ _ _ (fun n => csubst (sliftn n s)) H).
  + by move=> T HT; apply: IHd.
  + move=> ns b Ec; split; first by rw Ec.
    by move=> T HT; apply: (IHb _ _ Ec) HT; apply: csg_up.
- move=> na d b IHd IHb s σ t Hs H.
  have [a [u [Ha [Hu [_ Hlet]]]]] := otr_Llet_dec σ _ _ _ _ H.
  apply: (Hlet []); first by apply: IHd.
  by rw /= -inst_Upn1; apply: IHb Hu; apply: (csg_up 1).
- by move=> c s σ t _; apply: otr_Lval_inst.
- move=> init defs IH s σ t Hs H.
  apply: (otr_Lfix_inst _ _ _ _ (csubst s) (csubst (sliftn #|defs| s)) H).
  apply: (Forall_impl IH) => d [Ht Hb]; split => T HT; first by apply: Ht.
  by apply: Hb HT; apply: csg_up.
- move=> p c IHc s σ t Hs H; apply: (otr_Lproj_inst _ _ _ _ (csubst s) H).
  by move=> T HT; apply: IHc.
- move=> init defs IH s σ t Hs H.
  apply: (otr_Lcofix_inst _ _ _ _ (csubst s) (csubst (sliftn #|defs| s)) H).
  apply: (Forall_impl IH) => d [Ht Hb]; split => [T HT|ns x T E HT]; first by apply: Ht.
  exists (csubst (sliftn #|ns| (sliftn #|defs| s)) x); split.
  + by rw E (op_mkLlam csubst csubst_Llam).
  + by apply: (Hb _ _ E) HT; do 2 apply: csg_up.
- by move=> kn u s σ t _; apply: otr_Lconst_inst.
- by move=> i s σ t _; apply: otr_Luint_inst.
- move=> kn op args IHa s σ t Hs H; apply: otr_Lprim_inst H _.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
- move=> args def IHa IHd s σ t Hs H; apply: otr_Lparray_inst H _ _; last by move=> T HT; apply: IHd.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
- move=> kn u op args IHa s σ t Hs H; apply: otr_Lcamlprim_inst H _.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
Qed.

Lemma lift_otr k t l : otr Σ t l -> otr Σ (lift0 k t) (lift_lam k 0 l).
Proof.
move=> H; have Hs : forall i, (fun i => Lrel (k + i)) i = Lrel (if 0 <=? i then k + i else i) by [].
rw (lift_lam_csubst l k 0 _ Hs) PCUICInstConv.lift0_inst.
apply: csubst_otr_gen H => j i.
rw (sliftn_lift_spec k 0 _ Hs) Upn_shiftk Nat.add_0_r.
by case: (j <=? i); apply: o_rel.
Qed.

Lemma lift1_otr t l : otr Σ t l -> otr Σ (lift0 1 t) (lift_lam 1 0 l).
Proof. exact: lift_otr. Qed.

Lemma compat_slift s σ : compat s σ -> compat (slift s) (⇑ σ).
Proof.
move=> H [|i] /=; first exact: o_rel.
by rw /subst_compose -lift1_inst_shift; apply: lift1_otr.
Qed.

Lemma compat_sliftn n s σ : compat s σ -> compat (sliftn n s) (⇑^n σ).
Proof.
move=> H; elim: n => [|n IH]; first by apply: compat_ext H => i; rw Upn_0.
rw sliftn_S; apply: compat_ext (compat_slift _ _ IH) => i.
by rw Upn_S.
Qed.

Lemma compat_csg s σ : compat s σ -> csg s σ.
Proof. by move=> H j; apply: compat_sliftn. Qed.

Lemma compat_sshift s σ : compat s σ -> compat (sshift s) (σ ∘s ↑).
Proof. by move=> H i; rw /sshift /subst_compose -lift1_inst_shift; apply: lift1_otr. Qed.

Lemma csubst_otr s σ t l : compat s σ -> otr Σ t l -> otr Σ (inst σ t) (csubst s l).
Proof. by move/compat_csg; apply: csubst_otr_gen. Qed.

(** ** [simplify] *)

(** A pending argument [(sa, a)] of [simplify_app] stands for the term
    [inst σa A0] when [a] is code for [A0] and [sa] is compatible with
    [σa]. *)
Definition argrel (A : term) (sa : sub * lambda) : Prop :=
  exists σa A0, A = inst σa A0 /\ otr Σ A0 sa.2 /\ compat sa.1 σa.

Lemma argrel_map s σ targs args :
  Forall2 (otr Σ) targs args -> compat s σ -> Forall2 argrel (map (inst σ) targs) (map (pair s) args).
Proof.
move=> H Hs; elim: H => [|A a targs' args' HA _ IH] /=; constructor => //.
by exists σ, A.
Qed.

Lemma argrel_shift As args :
  Forall2 argrel As args -> Forall2 argrel (map (lift0 1) As) (shift_args args).
Proof.
elim=> [|A [sa a] As' args' [σa [A0 [-> [HA Hc]]]] _ IH] /=; constructor => //.
exists (σa ∘s ↑), A0; split; first by rw lift1_inst_shift inst_assoc.
by split => //; apply: compat_sshift.
Qed.

Lemma argrel_otr (g : sub -> lambda -> lambda) As args :
  Forall2 argrel As args ->
  (forall sa σa A0 a, compat sa σa -> otr Σ A0 a -> otr Σ (inst σa A0) (g sa a)) ->
  Forall2 (otr Σ) As (map (fun '(s, a) => g s a) args).
Proof.
elim=> [|A [sa a] As' args' [σa [A0 [-> [Ha Hc]]]] _ IH] Hg /=; constructor.
- exact: Hg Hc Ha.
- exact: IH Hg.
Qed.

(** The function of [reduce_lapp]: [Llam lids body], or [body] when all
    the binders have been consumed. *)
Definition lstate (lids : list aname) (body : lambda) : lambda :=
  match lids with [] => body | _ => Llam lids body end.

Lemma lstate_Llam t ns b : otr Σ t (Llam ns b) -> otr Σ t (lstate ns b).
Proof.
case: ns => [|na ns] H //; have [Hn _] := otr_Llam_inv _ _ _ _ H.
by move: Hn => /=; lia.
Qed.

Lemma lstate_step t id lids body :
  otr Σ t (lstate (id :: lids) body) -> otr Σ (tApp (lift0 1 t) (tRel 0)) (lstate lids body).
Proof.
move=> /= Ht; have [_ H] := otr_Llam_inv _ _ _ _ Ht.
case: lids Ht H => [|id' lids] Ht H //=.
apply: o_lam; first by rw /=; lia.
  by have := lam_like_rels _ _ 1 _ (otr_Llam_like _ _ _ _ Ht); rw /= ?Nat.sub_0_r.
have E : mkApps (lift0 (S #|lids|) (tApp (lift0 1 t) (tRel 0))) (rels (S #|lids|)) =
  mkApps (lift0 (S (S #|lids|)) t) (rels (S (S #|lids|))).
  exact: (mkApps_lift_rels_add t 1 (S (S #|lids|)) ltac:(lia)).
exact: (eq_rect_r (fun x => otr Σ x body) H E).
Qed.

Definition simp_ok (F : nat) : Prop :=
  (forall s σ t l, compat s σ -> otr Σ t l -> otr Σ (inst σ t) (simplify F s l)) /\
  (forall sf σ t f args As, compat sf σ -> otr Σ t f -> Forall2 argrel As args ->
     otr Σ (mkApps (inst σ t) As) (simplify_app F sf f args)) /\
  (forall sf σ t lids body args As, compat sf σ -> otr Σ t (lstate lids body) ->
     Forall2 argrel As args -> otr Σ (mkApps (inst σ t) As) (reduce_lapp F sf lids body args)).

Lemma simp_ok_0 : simp_ok 0.
Proof.
have Ha : forall As args, Forall2 argrel As args ->
    Forall2 (otr Σ) As (map (fun '(s, a) => csubst s a) args).
  by move=> As args HA; apply: argrel_otr HA _ => sa σa A0 a; apply: csubst_otr.
split; [|split].
- by move=> s σ t l; apply: csubst_otr.
- move=> sf σ t f args As Hs H HA /=.
  by apply: otr_mkLapp; [apply: csubst_otr Hs H | apply: Ha].
- move=> sf σ t lids body args As Hs H HA /=.
  apply: otr_mkLapp; last exact: Ha.
  by apply: csubst_otr Hs _; case: lids H => [|id lids] H //; apply: otr_mkLlam.
Qed.

(** ** Masked applications (genlambda's erasure of unused parameters) *)

Lemma margs_inst σ m targs args (g : lambda -> lambda) :
  margs Σ m targs args -> g (Lint 0) = Lint 0 ->
  (forall a T, In a args -> otr Σ T a -> otr Σ (inst σ T) (g a)) ->
  margs Σ m (map (inst σ) targs) (map g args).
Proof.
move=> [Hlen Hm] Hg H; split; first by rw !length_map.
move=> i a l; rw !nth_error_map.
case Ea: (nth_error targs i) => [a0|] //= [<-].
case El: (nth_error args i) => [l0|] //= [<-].
case: (Hm i a0 l0 Ea El) => [Ho|[Hk ->]]; last by right; rw Hg.
by left; apply: H Ho; exact: nth_error_In El.
Qed.

Lemma otr_mask_intro kn kn' u m lb As las :
  sred Σ (tConst kn (Instance.of_level_instance u)) (tConst kn' (Instance.of_level_instance u)) -> masked_code (ccode Σ) kn' m lb -> As <> [] ->
  margs Σ m As las -> otr Σ (mkApps (tConst kn (Instance.of_level_instance u)) As) (Lapp (Lconst kn' u) las).
Proof. by move=> Hs Ec Hne [Hl Hm]; apply: o_mask Hs Ec Hne Hl Hm. Qed.

(** [simplify_app] on a constant: the default case. *)
Definition simp (F : nat) (s : sub) (a : lambda) : lambda :=
  match F with 0 => csubst s a | S F => simplify F s a end.

Lemma simplify_app_Lconst F sf kn u args :
  simplify_app F sf (Lconst kn u) args = mkLapp (Lconst kn u) (map (fun '(s, a) => simp F s a) args).
Proof. by case: F => [|[|F]]. Qed.

Lemma simp_Lint F s : simp F s (Lint 0) = Lint 0.
Proof. by case: F => [|[|F]]. Qed.

Lemma mkLapp_Lconst kn u las : las <> [] -> mkLapp (Lconst kn u) las = Lapp (Lconst kn u) las.
Proof. by case: las. Qed.

Section Step.
Context (F : nat) (IH : simp_ok F) (IHp : simp_ok (Nat.pred F)).

(** An abstraction [mkLlam ns lt] (the return type of a match, the body
    of a cofixpoint), given code [lt] for a term. *)
Lemma simplify_mkLlam_otr s σ ns lt T :
  compat s σ -> otr Σ T lt ->
  exists lt', simplify F s (mkLlam ns lt) = mkLlam ns lt' /\ otr Σ (inst (⇑^#|ns| σ) T) lt'.
Proof.
case: IH => [IH1 _]; case: IHp => [IHp1 _] Hs HT.
case: ns => [|na ns].
- exists (simplify F s lt); split => //.
  by rw inst_Upn0; apply: IH1 Hs HT.
- case: (Llam_dec lt) => [[ns2 [b2 Elt]]|Hnl].
  + subst lt.
    have -> : mkLlam (na :: ns) (Llam ns2 b2) = Llam ((na :: ns) ++ ns2) b2 by [].
    rw simplify_Llam mkLlam_app; eexists; split; first reflexivity.
    apply: otr_mkLlam; apply: otr_Llam_inst HT _ => T' HT'.
    have E : #|(na :: ns) ++ ns2| = #|ns2| + #|na :: ns| by rw length_app; lia.
    rw E inst_Upn_Upn; apply: IHp1 HT'.
    exact: compat_sliftn.
  + rw mkLlam_nonlam // simplify_Llam.
    exists (simplify (Nat.pred F) (sliftn #|na :: ns| s) lt); split => //.
    by apply: IHp1 HT; apply: compat_sliftn.
Qed.

Lemma simplify_S_otr s σ t l :
  compat s σ -> otr Σ t l -> otr Σ (inst σ t) (simplify (S F) s l).
Proof.
case: IH => [IH1 [IH2 _]]; case: IHp => [IHp1 _].
move=> Hs; case: l => [n|ns b|f args|tag|tag args|ci pt sc [cs bs]|so|ind uI|d c|na d b|c|init defs|p c|init defs|kn uC|i|kn op args|args def|kn uC op args] H /=.
- exact: otr_Lrel_inst H (Hs n).
- apply: otr_mkLlam; apply: otr_Llam_inst H _ => T HT.
  by apply: IH1 HT; apply: compat_sliftn.
- case/otr_Lapp_inv_gen: H => [[h [targs [Hr [Hne [Hh Ha]]]]]|
    [kn [kn' [uc [m [lb [targs [Hr [Ef [Hk [Ec [Hne Hm]]]]]]]]]]]].
  + apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps.
    exact: IH2 _ _ _ _ _ _ Hs Hh (argrel_map _ _ _ _ Ha Hs).
  + subst f; apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps /= simplify_app_Lconst map_map.
    have Hne' : args <> [] by case: Hm => Hl _; case: (args) Hl; case: (targs) Hne.
    rw mkLapp_Lconst; first by case: (args) Hne'.
    apply: otr_mask_intro Hk Ec _ _; first by case: (targs) Hne.
    apply: margs_inst Hm (simp_Lint _ _) _ => a T _ HT.
    case: (F) IHp1 => [|F'] /= IHp1'; [exact: csubst_otr Hs HT|exact: IHp1' Hs HT].
- exact: otr_Lint_inst H.
- apply: otr_Lmakeblock_inst H _.
  by apply/Forall_forall => a _ T HT; apply: IH1 Hs HT.
- apply: (otr_Lcase_inst _ _ _ _ _ _ _ _ _ (fun n => simplify F (sliftn n s)) H).
  + by move=> ns lt T -> HT; exact: simplify_mkLlam_otr.
  + by move=> T HT; apply: IH1 Hs HT.
  + by apply/Forall_forall => lb _ T HT; apply: IH1 Hs HT.
  + by apply/Forall_forall => q _ T HT; apply: IH1 HT; apply: compat_sliftn.
- exact: otr_Lsort_inst H.
- exact: otr_Lind_inst H.
- apply: (otr_Lprod_inst _ _ _ _ _ _ (fun n => simplify (Nat.pred F) (sliftn n s)) H).
  + by move=> T HT; apply: IH1 Hs HT.
  + move=> ns b ->; split; first by rw simplify_Llam.
    by move=> T HT; apply: IHp1 HT; apply: compat_sliftn.
- have [a [u [Ha [Hu [Hr Hlet]]]]] := otr_Llet_dec σ _ _ _ _ H.
  case: (can_subst _).
  + have Hd := IH1 _ _ _ _ Hs Ha.
    apply: o_red (Hr []) _; exact: IH1 _ _ _ _ (compat_scons _ _ _ _ Hd Hs) Hu.
  + apply: (Hlet []); first by apply: IH1 Hs Ha.
    by apply: IH1 Hu; apply: compat_slift.
- exact: otr_Lval_inst H.
- apply: (otr_Lfix_inst _ _ _ _ (simplify F s) (simplify F (sliftn #|defs| s)) H).
  apply/Forall_forall => d _; split => T HT; first by apply: IH1 Hs HT.
  by apply: IH1 HT; apply: compat_sliftn.
- apply: (otr_Lproj_inst _ _ _ _ (simplify F s) H).
  by move=> T HT; apply: IH1 Hs HT.
- apply: (otr_Lcofix_inst _ _ _ _ (simplify F s) (simplify F (sliftn #|defs| s)) H).
  apply/Forall_forall => d _; split => [T HT|ns x T -> HT]; first by apply: IH1 Hs HT.
  by apply: simplify_mkLlam_otr HT; apply: compat_sliftn.
- exact: otr_Lconst_inst H.
- exact: otr_Luint_inst H.
- apply: otr_Lprim_inst H _.
  by apply/Forall_forall => a _ T HT; apply: IH1 Hs HT.
- apply: otr_Lparray_inst H _ _; last by move=> T HT; apply: IH1 Hs HT.
  by apply/Forall_forall => a _ T HT; apply: IH1 Hs HT.
- apply: otr_Lcamlprim_inst H _.
  by apply/Forall_forall => a _ T HT; apply: IH1 Hs HT.
Qed.

Lemma simplify_app_S_otr sf σ t f args As :
  compat sf σ -> otr Σ t f -> Forall2 argrel As args ->
  otr Σ (mkApps (inst σ t) As) (simplify_app (S F) sf f args).
Proof.
case: IH => [IH1 [IH2 IH3]]; case: IHp => [IHp1 _] => Hs H HA.
have Hargs : Forall2 (otr Σ) As (map (fun '(s, a) => simplify F s a) args).
  by apply: argrel_otr HA _ => sa σa A0 a; apply: IH1.
have Hdef : forall f, otr Σ t f ->
    otr Σ (mkApps (inst σ t) As) (mkLapp (simplify F sf f) (map (fun '(s, a) => simplify F s a) args)).
  by move=> f' Hf; apply: otr_mkLapp Hargs; apply: IH1 Hs Hf.
case: f H => [n|ns b|f0 args0|tag|tag a0|ci pt sc brs|so|ind uI|d c|na d b|c|init defs|p c|init defs|kn uC|i|kn op a0|a0 d0|kn uC op a0] H /=;
  try exact: Hdef H.
- have Hn : otr Σ (inst σ t) (sf n) := otr_Lrel_inst _ _ _ _ H (Hs n).
  case E: (sf n) => [m|ns b|f' a'|tg|tg a'|ci pt sc brs|so|ind uI|d c|na d b|c|init defs|p c|init defs|kn uC|i|kn op a'|a' d'|kn uC op a'];
    rw E in Hn;
    try exact: otr_mkLapp Hn Hargs.
  have := IH3 sid ids (inst σ t) ns b args As compat_id (lstate_Llam _ _ _ Hn) HA.
  by rw subst_ids.
- exact: IH3 Hs (lstate_Llam _ _ _ H) HA.
- case/otr_Lapp_inv_gen: H => [[h [targs [Hr [Hne [Hh Ha]]]]]|
    [kn [kn' [uc [m [lb [targs [Hr [Ef [Hk [Ec [Hne Hm]]]]]]]]]]]].
  + apply: o_red (sred_mkApps_f _ _ _ As (sred_inst _ σ _ _ Hr)) _.
    rw inst_mkApps -mkApps_app.
    exact: IH2 _ _ _ _ _ _ Hs Hh (Forall2_app (argrel_map _ _ _ _ Ha Hs) HA).
  + subst f0; apply: o_red (sred_mkApps_f _ _ _ As (sred_inst _ σ _ _ Hr)) _.
    rw inst_mkApps -mkApps_app /= simplify_app_Lconst map_app map_map.
    have Hne' : args0 <> [] by case: Hm => Hl _; case: (args0) Hl; case: (targs) Hne.
    rw mkLapp_Lconst; first by case: (args0) Hne'.
    apply: otr_mask_intro Hk Ec _ _; first by case: (targs) Hne.
    have Hsimp : forall s σ' T a, compat s σ' -> otr Σ T a -> otr Σ (inst σ' T) (simp F s a).
      by case: (F) IHp1 => [|F'] /= IHp1' s σ' T a Hs' HT; [exact: csubst_otr Hs' HT|exact: IHp1' Hs' HT].
    apply: margs_app; last by apply: argrel_otr HA _ => sa σa A0 a; apply: Hsimp.
    by apply: margs_inst Hm (simp_Lint _ _) _ => a T _ HT; apply: Hsimp Hs HT.
- have [a [u [Ha [Hu [Hr Hlet]]]]] := otr_Llet_dec σ _ _ _ _ H.
  case: (can_subst _).
  + have Hd := IH1 _ _ _ _ Hs Ha.
    apply: o_red (Hr As) _; exact: IH2 _ _ _ _ _ _ (compat_scons _ _ _ _ Hd Hs) Hu HA.
  + apply: Hlet; first by apply: IH1 Hs Ha.
    by apply: IH2 Hu (argrel_shift _ _ HA); apply: compat_slift.
Qed.

Lemma reduce_lapp_S_otr sf σ t lids body args As :
  compat sf σ -> otr Σ t (lstate lids body) -> Forall2 argrel As args ->
  otr Σ (mkApps (inst σ t) As) (reduce_lapp (S F) sf lids body args).
Proof.
case: IH => [IH1 [IH2 IH3]] Hs H HA.
case: lids H => [|id lids] H.
- case: args HA => [|p args'] HA /=.
  + have -> : As = [] by inversion HA.
    exact: IH1 _ _ _ _ Hs H.
  + exact: IH2 _ _ _ _ _ _ Hs H HA.
- case: args HA => [|[sa a] args'] HA /=.
  + have -> : As = [] by inversion HA.
    by apply: otr_Llam_inst H _ => T HT; apply: IH1 HT; apply: compat_sliftn.
  + have [A [As' [-> [[σa [A0 [EA [Ha Hc]]]] HA']]]] :
      exists A As', As = A :: As' /\ argrel A (sa, a) /\ Forall2 argrel As' args'.
      by inversion HA; eauto.
    have Ha' : otr Σ A (simplify F sa a) by rw EA; apply: IH1 Hc Ha.
    have Hst := lstate_step _ _ _ _ H.
    case: (can_subst _).
    * rw app_cons_inst.
      exact: IH3 _ _ _ _ _ _ _ (compat_scons _ _ _ _ Ha' Hs) Hst HA'.
    * apply: o_let (sp_arg (inst σ t) [] A As') Ha' _.
      rw /letbody /= -app_up_inst.
      exact: IH3 _ _ _ _ _ _ _ (compat_slift _ _ Hs) Hst (argrel_shift _ _ HA').
Qed.

End Step.

Lemma simp_ok_all F : simp_ok F.
Proof.
apply: (lt_wf_ind F simp_ok) => -[|F'] IH; first exact: simp_ok_0.
have IHF := IH F' (Nat.lt_succ_diag_r F').
have IHp := IH (Nat.pred F') ltac:(lia).
split; [|split].
- by move=> *; apply: simplify_S_otr.
- by move=> *; apply: simplify_app_S_otr.
- by move=> *; apply: reduce_lapp_S_otr.
Qed.

Theorem simplify_otr F s σ t l :
  compat s σ -> otr Σ t l -> otr Σ (inst σ t) (simplify F s l).
Proof. exact: (proj1 (simp_ok_all F)). Qed.

(** ** [remove_let] *)

Theorem remove_let_otr l : forall s σ t,
  compat s σ -> otr Σ t l -> otr Σ (inst σ t) (remove_let s l).
Proof.
elim/lambda_ind_otr: l.
- by move=> n s σ t Hs H; apply: otr_Lrel_inst H _.
- move=> ns b IH s σ t Hs H; apply: otr_mkLlam; apply: otr_Llam_inst H _ => T HT.
  by apply: IH HT; apply: compat_sliftn.
- move=> f args IHf IHa s σ t Hs H; apply: otr_Lapp_inst H _ _ _ _.
  + by move=> T HT; apply: IHf.
  + by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
  + by move=> kn u ->.
  + by [].
- by move=> tag s σ t _; apply: otr_Lint_inst.
- move=> tag args IHa s σ t Hs H; apply: otr_Lmakeblock_inst H _.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs s σ t Hs H.
  apply: (otr_Lcase_inst _ _ _ _ _ _ _ _ _ (fun n => remove_let (sliftn n s)) H).
  + move=> ns lt T Ept HT; exists (remove_let (sliftn #|ns| s) lt); split.
    * by rw Ept (op_mkLlam remove_let remove_let_Llam).
    * by apply: (IHpt _ _ Ept) HT; apply: compat_sliftn.
  + by move=> T HT; apply: IHsc.
  + by apply: (Forall_impl IHcs) => a Ha T HT; apply: Ha.
  + by apply: (Forall_impl IHbs) => a Ha T HT; apply: Ha HT; apply: compat_sliftn.
- by move=> so s σ t _; apply: otr_Lsort_inst.
- by move=> ind u s σ t _; apply: otr_Lind_inst.
- move=> d c IHd IHc IHb s σ t Hs H.
  apply: (otr_Lprod_inst _ _ _ _ _ _ (fun n => remove_let (sliftn n s)) H).
  + by move=> T HT; apply: IHd.
  + move=> ns b Ec; split; first by rw Ec.
    by move=> T HT; apply: (IHb _ _ Ec) HT; apply: compat_sliftn.
- move=> na d b IHd IHb s σ t Hs H.
  have [a [u [Ha [Hu [Hr Hlet]]]]] := otr_Llet_dec σ _ _ _ _ H.
  rw /=; case: (_ && _).
  + have Hd := IHd _ _ _ Hs Ha.
    apply: o_red (Hr []) _; exact: IHb _ _ _ (compat_scons _ _ _ _ Hd Hs) Hu.
  + apply: (Hlet []); first by apply: IHd.
    by apply: IHb Hu; apply: compat_slift.
- by move=> c s σ t _; apply: otr_Lval_inst.
- move=> init defs IH s σ t Hs H.
  apply: (otr_Lfix_inst _ _ _ _ (remove_let s) (remove_let (sliftn #|defs| s)) H).
  apply: (Forall_impl IH) => d [Ht Hb]; split => T HT; first by apply: Ht.
  by apply: Hb HT; apply: compat_sliftn.
- move=> p c IHc s σ t Hs H; apply: (otr_Lproj_inst _ _ _ _ (remove_let s) H).
  by move=> T HT; apply: IHc.
- move=> init defs IH s σ t Hs H.
  apply: (otr_Lcofix_inst _ _ _ _ (remove_let s) (remove_let (sliftn #|defs| s)) H).
  apply: (Forall_impl IH) => d [Ht Hb]; split => [T HT|ns x T E HT]; first by apply: Ht.
  exists (remove_let (sliftn #|ns| (sliftn #|defs| s)) x); split.
  + by rw E (op_mkLlam remove_let remove_let_Llam).
  + by apply: (Hb _ _ E) HT; do 2 apply: compat_sliftn.
- by move=> kn u s σ t _; apply: otr_Lconst_inst.
- by move=> i s σ t _; apply: otr_Luint_inst.
- move=> kn op args IHa s σ t Hs H; apply: otr_Lprim_inst H _.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
- move=> args def IHa IHd s σ t Hs H; apply: otr_Lparray_inst H _ _; last by move=> T HT; apply: IHd.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
- move=> kn u op args IHa s σ t Hs H; apply: otr_Lcamlprim_inst H _.
  by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
Qed.

(** ** [lval_pass] *)

Lemma values_sval targs las cs :
  Forall2 (otr Σ) targs las -> map_option_out (map get_value las) = Some cs ->
  exists targs1, Forall2 (sred Σ) targs targs1 /\ Forall2 (sval_term Σ) targs1 cs.
Proof.
move=> H; elim: H cs => [|A la targs' las' HA _ IH] cs /=.
  by case=> <-; exists []; split; constructor.
case Ev: (get_value la) => [v|] //.
case Eo: (map_option_out (map get_value las')) => [vs|] // [<-].
have [targs1 [Hr Hs]] := IH _ Eo.
have [A1 [HrA HsA]] : exists A1, sred Σ A A1 /\ sval_term Σ A1 v.
{ case: la Ev HA => //= [tag|c|i] [<-].
  - move/otr_Lint_inv => [ind [c [u [pars [mib [oib [cdecl [Hr' [Hi [Hp Ha]]]]]]]]]].
    by eexists; split; [exact: Hr' | apply: sv_int Hi Hp Ha].
  - by move/otr_Lval_inv.
  - by move/otr_Luint_inv => Hr'; eexists; split; [exact: Hr' | apply: sv_uint]. }
by exists (A1 :: targs1); split; constructor.
Qed.

(** The new cases of [lval_pass_otr]. *)
Lemma lval_pass_otr_parray args def :
  Forall (fun a => (forall t, otr Σ t a -> otr Σ t (lval_pass a))) args -> (forall t, otr Σ t def -> otr Σ t (lval_pass def)) ->
  (forall t, otr Σ t (Lparray args def) -> otr Σ t (lval_pass (Lparray args def))).
Proof.
move=> IHa IHd t /otr_Lparray_inv [u [ty [d [l [Hr [Hlen [Hl Hd]]]]]]] /=.
apply: o_red Hr _; apply: o_parray Hlen _ (IHd _ Hd).
rw -(map_id l); apply: Forall2_map_Forall Hl _.
by apply: (Forall_impl IHa) => a Ha' T HT; apply: Ha'.
Qed.

Lemma lval_pass_otr_camlprim kn u op args :
  Forall (fun a => (forall t, otr Σ t a -> otr Σ t (lval_pass a))) args ->
  (forall t, otr Σ t (Lcamlprim kn u op args) -> otr Σ t (lval_pass (Lcamlprim kn u op args))).
Proof.
move=> IHa t /otr_Lcamlprim_inv [targs [Hr [Hop [Hl Ha]]]] /=.
apply: o_red Hr _; apply: o_camlprim Hop _ _; first exact: Hl.
rw -(map_id targs); apply: Forall2_map_Forall Ha _.
by apply: (Forall_impl IHa) => a Ha' T HT; apply: Ha'.
Qed.

Theorem lval_pass_otr l : forall t, otr Σ t l -> otr Σ t (lval_pass l).
Proof.
elim/lambda_ind_otr: l.
- by [].
- move=> ns b IH t Ht /=; have [Hn H] := otr_Llam_inv _ _ _ _ Ht.
  by apply: o_lam Hn (otr_Llam_like _ _ _ _ Ht) _; apply: IH.
- move=> f args IHf IHa t /otr_Lapp_inv_gen [[h [targs [Hr [Hne [Hh Ha]]]]]|
    [kn [kn' [uc [m [lb [targs [Hr [Ef [Hk [Ec [Hne Hm]]]]]]]]]]]] /=.
  + apply: o_red Hr _; apply: o_app Hne (IHf _ Hh) _.
    rw -(map_id targs); apply: Forall2_map_Forall Ha _.
    by apply: (Forall_impl IHa) => a Ha' T HT; apply: Ha'.
  + subst f; apply: o_red Hr _; apply: otr_mask_intro Hk Ec Hne _.
    have := margs_inst ids m targs args lval_pass Hm erefl.
    have -> : map (inst ids) targs = targs.
      by elim: (targs) => //= a l ->; rw subst_ids.
    apply => a T Ha HT; rw subst_ids.
    by move/Forall_forall: IHa => /(_ a Ha); apply.
- by [].
- move=> tag args IHa t
    /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hr [Hi [Hp [Hl [Hpos Ha]]]]]]]]]]]]] /=.
  have Ha' : Forall2 (otr Σ) targs (map lval_pass args).
    rw -(map_id targs); apply: Forall2_map_Forall Ha _.
    by apply: (Forall_impl IHa) => a Ha' T HT; apply: Ha'.
  apply: o_red Hr _; rw /as_value.
  case Eo: (map_option_out (map get_value (map lval_pass args))) => [cs|].
  + have [targs1 [Hr1 Hs1]] := values_sval _ _ _ Ha' Eo.
    apply: o_red (sred_mkApps _ _ _ (pars ++ targs) (pars ++ targs1) (sred_refl _ _) _) _.
      by apply: Forall2_app => //; apply: Forall2_sred_refl.
    apply: o_val; apply: sv_block Hi Hp _ _ Hs1.
    * by rw -(Forall2_length Hr1).
    * by rw -(Forall2_length Hr1).
  + exact: o_block Hi Hp Hl Hpos Ha'.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs t H.
  have := otr_Lcase_inst ids t ci pt sc cs bs (lval_pass pt) (lval_pass sc) (fun _ => lval_pass) H.
  rw subst_ids; apply.
  + move=> ns lt T Ept HT; exists (lval_pass lt); split.
    * by rw Ept lval_pass_mkLlam.
    * by rw inst_Upn_ids; apply: (IHpt _ _ Ept).
  + by move=> T HT; rw subst_ids; apply: IHsc.
  + by apply: (Forall_impl IHcs) => a Ha T HT; rw subst_ids; apply: Ha.
  + by apply: (Forall_impl IHbs) => a Ha T HT; rw inst_Upn_ids; apply: Ha.
- by [].
- by [].
- move=> d c IHd IHc IHb t /otr_Lprod_inv_body [na [A [B [ns [b [Hr [HA [Ec [Hn [HBl HB]]]]]]]]]].
  subst c; apply: o_red Hr _ => /=; apply: o_prod => //; first exact: IHd.
  exact: (IHb _ _ erefl _ HB).
- move=> na d b IHd IHb t /otr_Llet_inv [t1 [a [u [Hr [Hsp [Ha Hb]]]]]] /=.
  by apply: o_red Hr _; apply: o_let Hsp _ _; [apply: IHd | apply: IHb].
- by [].
- move=> init defs IH t /otr_Lfix_inv [mfix [Hr Hd]] /=.
  apply: o_red Hr _; apply: o_fix; rw -(map_id mfix); apply: Forall2_map_Forall Hd _.
  apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb] d [Er [HT HB]].
  by split => //; split; [apply: Ht | apply: Hb].
- move=> p c IHc t /otr_Lproj_inv [tc [Hr Hc]] /=.
  by apply: o_red Hr _; apply: o_proj; apply: IHc.
- move=> init defs IH t /otr_Lcofix_inv [mfix [Hr Hd]] /=.
  apply: o_red Hr _; apply: o_cofix; rw -(map_id mfix); apply: Forall2_map_Forall Hd _.
  apply: (Forall_impl IH) => -[ty bd] /= [Ht Hb] d [HT [[ns [x [E [Hn HB]]]] Hok]].
  split; [by apply: Ht | split => //].
  exists ns, (lval_pass x); split; first by rw E lval_pass_mkLlam.
  by split => //; apply: (Hb _ _ E).
- by [].
- by [].
- move=> kn op args IHa t /otr_Lprim_inv [targs [Hr [Hop [Hl Ha]]]] /=.
  apply: o_red Hr _; apply: o_prim Hop _ _; first exact: Hl.
  rw -(map_id targs); apply: Forall2_map_Forall Ha _.
  by apply: (Forall_impl IHa) => a Ha' T HT; apply: Ha'.
- exact: lval_pass_otr_parray.
- exact: lval_pass_otr_camlprim.
Qed.

(** ** The translation

    [lambda_of_term] gives code for the term it translates (moved here
    from Denote.v; proved by induction on the size of the term, which
    reaches the bodies of fixpoints). *)

End Passes.

(** The table of compiled bodies used by the translation: its aliases
    unfold to the constant they name, with any instance of the size of
    the universe context of the alias, which is also the size of the
    universe context of the constant named ([alias_ok]). [no_masks]: no compiled
    body has an unused parameter (the translation never erases an
    argument); it is a special case of [Denote.masks_ok], no longer a
    hypothesis of the theorems: the erasure is code ([o_mask]) and its
    evaluation is sound ([Denote.eval_sound_wt]). *)
Definition alias_ok (Σ : global_env) (CT : ctable) : Prop :=
  forall k k', CT k = Some (BCalias k') -> forall u, const_inst_size Σ k = Some #|u| ->
    sred Σ (tConst k u) (tConst k' u) /\ const_inst_size Σ k' = Some #|u|.

Definition no_masks (CT : ctable) : Prop :=
  forall k m lb, masked_code CT k m lb -> m = [].

Lemma mask_args_nil largs : mask_args [] largs = largs.
Proof.
have Hk i : mask_keep [] i = true by case: i.
have H l n : mapi_rec (fun i a => if mask_keep [] i then a else Some (Lint 0)) l n = l.
  by elim: l n => //= a l IH n; rw IH Hk.
exact: H.
Qed.

Section Lot.
(** The table [CT] the translation reads agrees with [ccode Σ] on the
    compiled bodies it has ([Hsub]): [ccode Σ] itself, or the table of the
    older constants of [Σ] (CtableSound.v). *)
Context (Σ : global_env) (CT : ctable) (Halias : alias_ok Σ CT)
  (Hsub : forall k m lb, masked_code CT k m lb -> masked_code (ccode Σ) k m lb).

Lemma get_alias_sred fuel kn kn' m u :
  get_alias CT fuel kn = Some (kn', m) -> const_inst_size Σ kn = Some #|u| ->
  sred Σ (tConst kn u) (tConst kn' u) /\
    (m = [] \/ exists lb, masked_code (ccode Σ) kn' m lb).
Proof.
elim: fuel kn => [|fuel IH] kn /=; case E: (CT kn) => [[m0 lb|k||nu m0 lb]|] // + Hn.
- by move=> [<- <-]; split; [apply: sred_refl | right; exists lb; apply: Hsub; left].
- by move=> [<- <-]; split; [apply: sred_refl | left].
- by move=> [<- <-]; split; [apply: sred_refl | right; exists lb; apply: Hsub; right; exists nu].
- by move=> [<- <-]; split; [apply: sred_refl | right; exists lb; apply: Hsub; left].
- have [Hs Hk] := Halias _ _ E u Hn.
  by move=> /IH /(_ Hk) [H Hm]; split => //; apply: sred_trans Hs H.
- by move=> [<- <-]; split; [apply: sred_refl | left].
- by move=> [<- <-]; split; [apply: sred_refl | right; exists lb; apply: Hsub; right; exists nu].
Qed.

Local Abbreviation lambda_of_term := (fun Σ => lambda_of_term Σ CT).
Local Abbreviation lambda_of_fixdefs := (fun Σ => lambda_of_fixdefs Σ CT).

(** The functions of a block of fixpoints. *)
Lemma lambda_of_fixdefs_otr mfix defs :
  (forall d, In d mfix ->
     (forall l, lambda_of_term Σ (dtype d) = Some l -> otr Σ (dtype d) l) /\
     (forall l, lambda_of_term Σ (dbody d) = Some l -> otr Σ (dbody d) l)) ->
  lambda_of_fixdefs Σ mfix = Some defs -> otr_defs Σ mfix defs.
Proof.
elim: mfix defs => [|d mfix IH] defs H /=; first by case=> <-; constructor.
case Et: (lambda_of_term Σ (dtype d)) => [lt|] //.
case Eb: (lambda_of_term Σ (dbody d)) => [lb|] //.
case Ed: (lambda_of_fixdefs Σ mfix) => [lds|] // [<-].
have [Ht Hb] := H d (or_introl erefl).
constructor; first by split => //; split; [apply: Ht | apply: Hb].
by apply: IH Ed => d' Hd'; apply: H; right.
Qed.

(** The cofixpoints of a block: the code of a body is the abstraction of
    the code of a term to which the body applied to variables reduces
    ([LiftL.cofix_body_view]). *)
Lemma lambda_of_cofixdefs_otr mfix defs :
  (forall d, In d mfix ->
     (forall l, lambda_of_term Σ (dtype d) = Some l -> otr Σ (dtype d) l) /\
     (forall u l, size u <= size (dbody d) + (prod_arity (dtype d) + prod_arity (dtype d)) ->
        insts_ok Σ u -> lambda_of_term Σ u = Some l -> otr Σ u l) /\
     insts_ok Σ (dbody d)) ->
  lambda_of_cofixdefs Σ CT mfix = Some defs -> otr_cofix_defs Σ mfix defs.
Proof.
elim: mfix defs => [|d mfix IH] defs H /=; first by case=> <-; constructor.
case Et: (Translate.lambda_of_term Σ CT (dtype d)) => [lt|] //.
case Eb: (lambda_of_cofix_body Σ CT (dbody d) (dtype d)) => [lb|] //.
case Ed: (lambda_of_cofixdefs Σ CT mfix) => [lds|] //.
case: ifP => // /andP [/Nat.leb_le Hle Hok] [<-].
have [Ht [Hb Hi]] := H d (or_introl erefl).
have [u [ns [x [Eu [El [Hn [Hr [Hs Hiu]]]]]]]] := cofix_body_view _ _ _ _ _ Eb Hle.
constructor; last by apply: IH Ed => d' Hd'; apply: H; right.
split; first exact: Ht.
split => //; exists ns, x; split => //; split => //.
by rw Hn; apply: o_red Hr _; apply: Hb Hs (Hiu Hi) Eu.
Qed.

(** The new cases of [lot_otr_size], given the induction hypothesis on
    smaller terms. *)
Lemma lot_otr_parray a ls ld :
  #|array_value a| <= max_length_nat ->
  map_option_out (map (lambda_of_term Σ) (array_value a)) = Some ls ->
  lambda_of_term Σ (array_default a) = Some ld ->
  insts_ok Σ (tPrim (primArray; primArrayModel a)) ->
  (forall u, size u < size (tPrim (primArray; primArrayModel a)) -> insts_ok Σ u ->
     forall l, lambda_of_term Σ u = Some l -> otr Σ u l) ->
  otr Σ (tPrim (primArray; primArrayModel a)) (Lparray ls ld).
Proof.
case: a => u ty d l /= Hlen El Ed /andP [Hil Hid]; rw /prim_size /= => IHs.
apply: (o_parray Σ u ty d l) => //; last by apply: IHs Hid _ Ed; lia.
apply: Forall2_In_impl (opt_list_map_Forall2 _ _ _ El) => a la Hin; apply: IHs.
  by have := In_list_size size _ _ Hin; lia.
by move/forallb_forall: Hil; apply.
Qed.

Lemma lot_otr_camlprim kn op lu args las :
  pt_op kn = None -> pt_arr_op kn = Some op ->
  Forall2 (fun a l => lambda_of_term Σ a = Some l) args las ->
  insts_ok Σ (mkApps (tConst kn (Instance.of_level_instance lu)) args) ->
  (forall args0 las0, list_size size args0 < size (mkApps (tConst kn (Instance.of_level_instance lu)) args) ->
     forallb (insts_ok Σ) args0 ->
     Forall2 (fun a l => lambda_of_term Σ a = Some l) args0 las0 -> Forall2 (otr Σ) args0 las0) ->
  otr Σ (mkApps (tConst kn (Instance.of_level_instance lu)) args) (lambda_of_camlprim kn lu op las).
Proof.
move=> _ Hop Eargs; rw insts_ok_mkApps => /andP [_ Hia] IHargs.
have Hargs : Forall2 (otr Σ) args las.
  by apply: (IHargs _ _ _ Hia Eargs); rw size_mkApps /=; lia.
have Hl := Forall2_length Hargs.
rw /lambda_of_camlprim.
case: (Nat.compare_spec #|las| (S (arr_nargs op))) => Hc.
- have Ha : #|args| = S (arr_nargs op) by lia.
  exact: o_camlprim Hop Ha Hargs.
- have He : otr Σ (tConst kn (Instance.of_level_instance lu))
              (expand_camlprim kn lu op (S (arr_nargs op))).
  { apply: o_lam; rw /= ?repeat_length.
    - lia.
    - by apply: (ll_camlprim Σ _ kn op _ [] Hop); rw /=; lia.
    - exact: (o_camlprim Σ kn op lu _ _ Hop (length_rels (S (arr_nargs op)))
                (Forall2_otr_rels Σ (S (arr_nargs op)))). }
  clear Eargs IHargs Hia; case: las Hl Hargs Hc => [|la las'] Hl Hargs Hc.
  + by case: args Hl Hargs => // _ _; exact: He.
  + case: args Hl Hargs => // a args' _ Hargs.
    have -> : mkLapp (expand_camlprim kn lu op (S (arr_nargs op))) (la :: las') =
              Lapp (expand_camlprim kn lu op (S (arr_nargs op))) (la :: las') by [].
    by apply: o_app.
- rw -(firstn_skipn (S (arr_nargs op)) args) mkApps_app.
  have Hne : skipn (S (arr_nargs op)) las <> [].
    by move=> E; have := length_skipn (S (arr_nargs op)) las; rw E /=; lia.
  have -> : mkLapp (Lcamlprim kn lu op (firstn (S (arr_nargs op)) las)) (skipn (S (arr_nargs op)) las) =
            Lapp (Lcamlprim kn lu op (firstn (S (arr_nargs op)) las)) (skipn (S (arr_nargs op)) las).
    by case: (skipn _ _) Hne.
  apply: o_app.
  + by move=> E; have := length_skipn (S (arr_nargs op)) args; rw E /=; lia.
  + apply: o_camlprim Hop _ (Forall2_firstn _ _ _ _ Hargs).
    by rw length_firstn; lia.
  + exact: Forall2_skipn Hargs.
Qed.

(** By induction on the size of the term. *)

Lemma lot_otr_size n : forall t l, size t < n -> insts_ok Σ t ->
  lambda_of_term Σ t = Some l -> otr Σ t l.
Proof.
elim: n => [|n IH] t l Hs; first lia.
have IHs : forall u, size u < size t -> insts_ok Σ u ->
    forall l, lambda_of_term Σ u = Some l -> otr Σ u l.
  by move=> u Hu Hi l'; apply: IH => //; lia.
have IHargs : forall args las, list_size size args < size t -> forallb (insts_ok Σ) args ->
    Forall2 (fun a l => lambda_of_term Σ a = Some l) args las -> Forall2 (otr Σ) args las.
  move=> args las Ha Hi; apply: Forall2_In_impl => a la Hin; apply: IHs.
    by have := In_list_size size _ _ Hin; lia.
  by move/forallb_forall: Hi; apply.
move=> Hi /lot_specP Hsp; case: t l / Hsp Hi IHs IHargs {Hs IH}.
- by move=> n0 _ _ _; apply: o_rel.
- move=> na A t1 ids b E /= /andP [_ Hi] IHs _; apply: otr_lam_cons.
  by apply: (IHs _ _ Hi _ E); rw /=; lia.
- move=> na A t1 b E _ /= /andP [_ Hi] IHs _; apply: otr_lam_one.
  by apply: (IHs _ _ Hi _ E); rw /=; lia.
- move=> h args lf las _ _ _ Hne Eh Eargs; rw insts_ok_mkApps => /andP [Hih Hia] IHs IHargs.
  apply: o_app => //.
  + apply: (IHs _ _ Hih _ Eh); rw size_mkApps.
    by case: (args) Hne => [|a args'] // _ /=; have := size_pos a; lia.
  + by apply: (IHargs _ _ _ Hia Eargs); rw size_mkApps; have := size_pos h; lia.
- move=> ind c u pars mib oib cdecl tag Hi Hle Hpos _ _ _.
  apply: o_lam; rw repeat_length //; last exact: otr_expand Hi Hle.
  by apply: ll_ctor Hi _; lia.
- move=> ind c u pars args mib oib cdecl tag las Hi Hp Ha Eargs.
  rw insts_ok_mkApps forallb_app => /andP [_ /andP [_ Hia]] _ IHargs.
  rw mkApps_app; apply: o_app.
  + by case: (args) Ha => //= ; lia.
  + apply: o_lam; rw repeat_length; first lia.
      by apply: ll_ctor Hi _; lia.
    have := otr_expand Σ ind c u pars mib oib cdecl tag Hi ltac:(lia).
    by rw Hp Nat.sub_diag.
  + by apply: (IHargs _ _ _ Hia Eargs); rw size_mkApps list_size_app /=; lia.
- by move=> ind c u pars mib oib cdecl tag Hi Hp Ha _ _ _; apply: o_int Hi Hp Ha.
- move=> ind c u pars args mib oib cdecl tag las Hi Hp Ha Hpos Eargs.
  rw insts_ok_mkApps forallb_app => /andP [_ /andP [_ Hia]] _ IHargs.
  apply: o_block Hi Hp Ha Hpos _.
  by apply: (IHargs _ _ _ Hia Eargs); rw size_mkApps list_size_app /=; lia.
- move=> ci p c brs pt lc mib oib cs bs Ec Ei Hnpar Ep Ebr /= /andP [/andP [Hir Hic] Hib] IHs _.
  move: Ep; rw /lambda_of_pred; case: ifP => // Hass.
  case Elt: (lambda_of_term Σ (preturn p)) => [lt|] // [<-].
  have Hlt : otr Σ (preturn p) lt by apply: (IHs _ _ Hir _ Elt); rw /= /predicate_size; lia.
  have [lbs Elbs] := branches_Some _ _ _ _ _ Ebr.
  rw Elbs in Ebr.
  apply: (o_case _ _ _ _ _ _ mib oib lt _ lbs) => //.
  + by apply: (IHs _ _ Hic _ Ec); rw /=; lia.
  + by rw List.length_rev length_map.
  + apply: Forall2_In_impl (Forall2_map_Some _ _ _ Elbs) => br lb Hin E.
    have Hb : insts_ok Σ (bbody br) by move/forallb_forall: Hib; apply.
    apply: (IHs _ _ Hb _ E); have := In_list_size (branch_size size) _ _ Hin.
    have : size (bbody br) <= branch_size size br by rw /branch_size; lia.
    by rw /=; lia.
- by move=> s _ _ _; apply: o_sort.
- by move=> ind lu _ _ _; apply: o_ind.
- move=> na A B ld lc EA EB /= /andP [HiA HiB] IHs _; apply: o_prod => //.
  + by apply: (IHs _ _ HiA _ EA); rw /=; lia.
  + exact: ll_zero.
  + by rw /= lift0_p; apply: (IHs _ _ HiB _ EB); rw /=; lia.
- move=> na d A b ld lb Ed Eb /= /andP [/andP [Hid _] Hib] IHs _; apply: otr_letin.
  + by apply: (IHs _ _ Hid _ Ed); rw /=; lia.
  + by apply: (IHs _ _ Hib _ Eb); rw /=; lia.
- move=> mfix i defs Ed /= Hif IHs _; apply: o_fix; apply: lambda_of_fixdefs_otr Ed => d Hd.
  have /andP [Hit Hib] : insts_ok Σ (dtype d) && insts_ok Σ (dbody d).
    by move/forallb_forall: Hif; apply.
  have := In_list_size (def_size size) _ _ Hd.
  have : size (dtype d) + size (dbody d) <= def_size size d by [].
  move=> ? ?; split => l' E; [apply: (IHs _ _ Hit _ E) | apply: (IHs _ _ Hib _ E)];
    rw /= /mfixpoint_size; lia.
- move=> p c lc Ec /= Hic IHs _; apply: o_proj.
  by apply: (IHs _ _ Hic _ Ec); rw /=; lia.
- move=> mfix i defs Ed /= Hif IHs _; apply: o_cofix; apply: lambda_of_cofixdefs_otr Ed => d Hd.
  have /andP [Hit Hib] : insts_ok Σ (dtype d) && insts_ok Σ (dbody d).
    by move/forallb_forall: Hif; apply.
  have := In_list_size (def_size size) _ _ Hd.
  have : size (dtype d) + size (dbody d) <= def_size size d by [].
  have := prod_arity_size (dtype d).
  move=> ? ? ?; split; first by move=> l' E; apply: (IHs _ _ Hit _ E); rw /= /mfixpoint_size; lia.
  by split => // u l' Hu Hiu E; apply: (IHs _ _ Hiu _ E); rw /= /mfixpoint_size; lia.
- by move=> i _ _ _; apply: o_uint.
- move=> kn op args las Hop Eargs; rw insts_ok_mkApps => /andP [_ Hia] _ IHargs.
  have Hargs : Forall2 (otr Σ) args las.
    by apply: (IHargs _ _ _ Hia Eargs); rw size_mkApps /=; lia.
  have Hl := Forall2_length Hargs.
  rw /lambda_of_prim.
  case: (Nat.compare_spec #|las| (prim_arity op)) => Hc.
  + have Ha : #|args| = prim_arity op by lia.
    exact: o_prim Hop Ha Hargs.
  + (* too few arguments: the eta-expansion [expand_prim] *)
    have He : otr Σ (tConst kn []) (expand_prim kn op (prim_arity op)).
    { apply: o_lam; rw /= ?repeat_length.
      - lia.
      - by apply: (ll_prim Σ _ kn op [] Hop); rw /prim_arity /=; lia.
      - have H := o_prim Σ kn op _ _ Hop (length_rels (prim_arity op)) (Forall2_otr_rels Σ (prim_arity op)).
        exact: H. }
    clear Eargs IHargs Hia. case: las Hl Hargs Hc => [|la las'] Hl Hargs Hc.
    * by case: args Hl Hargs => // _ _; exact: He.
    * case: args Hl Hargs => // a args' _ Hargs.
      have -> : mkLapp (expand_prim kn op (prim_arity op)) (la :: las') =
                Lapp (expand_prim kn op (prim_arity op)) (la :: las') by [].
      by apply: o_app.
  + (* too many arguments: the operation, applied to the rest *)
    rw -(firstn_skipn (prim_arity op) args) mkApps_app.
    have Hne : skipn (prim_arity op) las <> [].
      by move=> E; have := length_skipn (prim_arity op) las; rw E /=; lia.
    have -> : mkLapp (Lprim kn op (firstn (prim_arity op) las)) (skipn (prim_arity op) las) =
              Lapp (Lprim kn op (firstn (prim_arity op) las)) (skipn (prim_arity op) las).
      by case: (skipn _ _) Hne.
    apply: o_app.
    * by move=> E; have := length_skipn (prim_arity op) args; rw E /=; lia.
    * apply: o_prim Hop _ (Forall2_firstn _ _ _ _ Hargs).
      by rw length_firstn; lia.
    * exact: Forall2_skipn Hargs.
- by move=> a' ls ld Hl Ea Ed Hi IHs _; apply: lot_otr_parray.
- by move=> kn op lu args las Hn Ho Ha Hi _ IHargs; apply: lot_otr_camlprim Hn Ho Ha Hi IHargs.
- move=> kn lu args kn' mask las _ _ Ea Eargs; rw insts_ok_mkApps => /andP [/= En Hia] IHs IHargs.
  have En' : const_inst_size Σ kn = Some #|Instance.of_level_instance lu|.
    by move: En; case: const_inst_size => // sz /Nat.eqb_spec ->.
  have [Hs Hm] := get_alias_sred _ _ _ _ (Instance.of_level_instance lu) Ea En'.
  have Hc : otr Σ (tConst kn (Instance.of_level_instance lu)) (Lconst kn' lu)
    by apply: o_red Hs (o_const _ _ lu).
  case: Hm => [Em|[lb Ec]].
  + subst mask; move: Eargs; rw mask_args_nil => /opt_list_map_Forall2 Eargs.
    case: las Eargs => [|la las] Eargs.
    * by inversion Eargs; subst; exact: Hc.
    * apply: o_app => //; first by inversion Eargs.
      by apply: (IHargs _ _ _ Hia Eargs); rw size_mkApps /=; lia.
  + have HF : Forall2 (fun a b => a = Some b) (mask_args mask (map (lambda_of_term Σ) args)) las.
      by move: Eargs; rw -{1}(map_id (mask_args _ _)) => /opt_list_map_Forall2.
    have Hlen : #|args| = #|las|.
      by rw -(Forall2_length HF) /mask_args mapi_length length_map.
    case: las Hlen HF Eargs => [|la las] Hlen HF Eargs.
    * by case: (args) Hlen => // _; exact: Hc.
    * have Hne : args <> [] by case: (args) Hlen.
      apply: (otr_mask_intro Σ _ _ lu _ _ _ _ Hs Ec Hne); split => // i a l Ha Hl.
      have [x [Hx Ex]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hl HF.
      move: Hx; rw /mask_args nth_error_mapi nth_error_map Ha /= => -[Hx]; rw -Hx in Ex.
      case: (mask_keep mask i) Ex => Ex; [left|by right; split => //; case: Ex].
      have Hia' : insts_ok Σ a by move/forallb_forall: Hia; apply; exact: nth_error_In Ha.
      apply: (IHs _ _ Hia' _ Ex); rw size_mkApps /=.
      have := In_list_size size _ _ (nth_error_In _ _ Ha); lia.
Qed.

Lemma lot_otr t l : insts_ok Σ t -> lambda_of_term Σ t = Some l -> otr Σ t l.
Proof. exact: lot_otr_size (Nat.lt_succ_diag_r (size t)). Qed.

(** ** The code the VM runs *)

Theorem vm_lambda_otr t l : insts_ok Σ t -> vm_lambda_of_term Σ CT t = Some l -> otr Σ t l.
Proof.
move=> Hi; rw /vm_lambda_of_term; case E: (Translate.lambda_of_term Σ CT t) => [l0|] //= [<-].
have H := lval_pass_otr Σ _ _ (lot_otr t l0 Hi E).
have := simplify_otr Σ (vm_fuel (lval_pass l0)) _ _ _ _ (compat_id Σ) H.
rw subst_ids => /(remove_let_otr Σ _ _ _ _ (compat_id Σ)).
by rw subst_ids.
Qed.

End Lot.

(** ** The instances of a typed term ([insts_ok])

    Typing gives the size of the instance of every constant
    ([consistent_instance_ext]), in any system of [typing_gen]. *)

Section InstsTyping.
Context {cf : checker_flags} (cmp : global_env_ext -> context -> term -> term -> Type)
  (Σ : global_env_ext) (wfΣ : wf Σ).

Lemma typing_gen_insts_ok Γ t T : Σ ;;; Γ |-[cmp] t : T -> insts_ok Σ t.
Proof.
move=> ht.
refine (snd (typing_gen_ind_fixed cmp Σ (fun _ t _ => insts_ok Σ t)
  (fun _ j => lift_wfb_term (insts_ok Σ) j) (fun _ => True)
  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ t T ht)).
- move=> Γ' j [Htm [s [[_ Hty] _]]].
  rw /lift_wfb_term Hty andbT.
  by case: (j_term j) Htm => //= tm [_ ->].
- by [].
- by [].
- by [].
- by move=> Γ' _ na A B s1 s2 _ _; rw /lift_wfb_term /= => -> _ ->.
- by move=> Γ' _ na A b bty _ _; rw /lift_wfb_term /= => -> _ ->.
- by move=> Γ' _ na b B b' B' _ _; rw /lift_wfb_term /= => /andP [-> ->] _ ->.
- by move=> Γ' _ t0 na A B u s _ _ _ _ ht0 _ hu /=; rw ht0 hu.
- move=> Γ' _ cst u decl _ Hd Hc /=.
  have := declared_constant_to_gen (wfΣ := wfΣ) Hd.
  rw /declared_constant_gen /const_inst_size => ->.
  by rw (consistent_instance_length Hc) Nat.eqb_refl.
- by [].
- by [].
- move=> Γ' _ ci p c brs indices ps mdecl idecl isdecl _ _ _ predctx _ _ _ _ hret _ _ _ _ _ hc _
    ptm _ hbrs /=.
  rw hret hc /=.
  by elim: hbrs => //= i cdecl br cdecls brs' [_ [_ [[_ hb] _]]] _ ->; rw hb.
- by move=> Γ' _ p c u mdecl idecl cdecl pdecl isdecl args _ _ hc _.
- move=> Γ' _ mfix n decl types _ _ _ _ a0 _ b _ /=.
  elim: (All_mix a0 b) => //= d l [ht' hb] _ ->.
  by move: ht' hb; rw /on_def_type /on_def_body /lift_wfb_term /= => -> /andP [-> _].
- move=> Γ' _ mfix n decl types _ _ _ _ a0 _ b _ /=.
  elim: (All_mix a0 b) => //= d l [ht' hb] _ ->.
  by move: ht' hb; rw /on_def_type /on_def_body /lift_wfb_term /= => -> /andP [-> _].
- move=> Γ' _ p _ _ _ _ _ _ _ [] //= a _ _ hd hv; rw hd andbT.
  by elim: hv => //= x l -> _ ->.
- by [].
Qed.

End InstsTyping.

Lemma typing_insts_ok {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) Γ t T :
  Σ ;;; Γ |- t : T -> insts_ok Σ t.
Proof. by move=> /(@typing_typing_gen _ _ wfΣ); exact: typing_gen_insts_ok. Qed.

Lemma typing_x_insts_ok `{R : rew_rules} {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ)
    Γ t T :
  Σ ;;; Γ |-x t : T -> insts_ok Σ t.
Proof. exact: typing_gen_insts_ok. Qed.

(** The main theorems type the instance [subst σ 0 t] of the term. *)
Lemma typing_subst_insts_ok {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) Γ σ t T :
  Σ ;;; Γ |- subst σ 0 t : T -> insts_ok Σ t.
Proof. by move=> /(typing_insts_ok _ wfΣ) /insts_ok_subst_inv. Qed.

(** ** Soundness of evaluation of the translation (Denote.v) *)

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).

Context (Hcc : ccode_sound Σ) (Halias : alias_ok Σ (ccode Σ)) (Hmk : masks_ok Σ).
Context (HPT : prim_table_wf Σ).
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v):
    the source term is typed by MetaRocq, evaluation keeps it typed in
    the extended system. *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Context {CB : ctors_bounded Σ}.

Theorem eval_sound ρ l v t σ T :
  eval (ccode Σ) ρ l v -> lambda_of_term Σ (ccode Σ) t = Some l -> Forall2 (denote Σ) ρ σ ->
  Σ ;;; Γ |- subst σ 0 t : T ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote Σ v t'.
Proof.
move=> He El Hρ HT.
have Hl := lot_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ HT) El.
by apply: (eval_sound_otr Σ wfΣ Γ Hcc Hmk HPT) He Hl Hρ (typing_typing_x _ _ _ _ HT).
Qed.

End Sound.

End PrimTable.
