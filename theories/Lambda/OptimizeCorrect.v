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
      for the term.

    The substitutions of the passes ([sub]) are related to the
    substitutions of the sigma calculus of MetaRocq by [compat s σ]: the
    lambda term [s i] is code for the term [σ i]. Then a pass run under [s]
    on code for [t] gives code for [inst σ t]. *)

From Stdlib Require Import List PeanoNat Lia Wf_nat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICTyping PCUICSize.
From VMC.Lambda Require Import Syntax Translate Eval Optimize Otr Ctable Denote.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.
Local Open Scope sigma_scope.

(** ** Sigma calculus (more in Otr.v) *)

Lemma inst_lift1_cons σ a x : inst (a ⋅ σ) (lift0 1 x) = inst σ x.
Proof. by rw lift1_inst_shift inst_assoc. Qed.

(** The body of [o_let]: the application with the argument [a] replaced by
    the variable [tRel 0]. *)
Definition letbody (h : term) (pre post : list term) : term :=
  mkApps (lift0 1 h) (map (lift0 1) pre ++ tRel 0 :: map (lift0 1) post).

Lemma let_inst σ a h pre post :
  inst (a ⋅ σ) (letbody h pre post) = mkApps (inst σ h) (map (inst σ) pre ++ a :: map (inst σ) post).
Proof.
rw /letbody inst_mkApps inst_lift1_cons map_app /= !map_map.
by f_equal; f_equal; [|f_equal]; apply: map_ext => x; apply: inst_lift1_cons.
Qed.

Lemma let_up σ h pre post :
  inst (⇑ σ) (letbody h pre post) =
  letbody (inst σ h) (map (inst σ) pre) (map (inst σ) post).
Proof.
rw /letbody inst_mkApps map_app /= !map_map lift1_inst.
by f_equal; f_equal; [|f_equal]; apply: map_ext => x; rw lift1_inst.
Qed.

Lemma letbody_app h pre post As :
  letbody h pre (post ++ As) = mkApps (letbody h pre post) (map (lift0 1) As).
Proof. by rw /letbody -mkApps_app map_app -app_assoc. Qed.

Lemma app_cons_inst σ A t As :
  mkApps (inst σ t) (A :: As) = mkApps (inst (A ⋅ σ) (tApp (lift0 1 t) (tRel 0))) As.
Proof. by rw /= inst_lift1_cons. Qed.

Lemma app_up_inst σ t :
  inst (⇑ σ) (tApp (lift0 1 t) (tRel 0)) = tApp (lift0 1 (inst σ t)) (tRel 0).
Proof. by rw /= lift1_inst. Qed.

(** ** Lambda terms *)

Lemma mkLlam_app a b x : mkLlam (a ++ b) x = mkLlam a (mkLlam b x).
Proof.
case: a => [|na a] //; case: b => [|nb b]; first by rw app_nil_r.
by case: x => //= *; rw -app_assoc.
Qed.

Lemma mkLlam_Llam ns x : ns <> [] -> exists ns' b, mkLlam ns x = Llam ns' b.
Proof. by case: ns => // na ns _; case: x => /=; eauto. Qed.

Lemma Llam_dec (l : lambda) : (exists ns b, l = Llam ns b) \/ (forall ns b, l <> Llam ns b).
Proof. by case: l; eauto; right. Qed.

Lemma mkLlam_nonlam ns x : ns <> [] -> (forall ns' b, x <> Llam ns' b) -> mkLlam ns x = Llam ns x.
Proof.
case: ns => // na ns _; case: x => //= ns' b H.
by case: (H ns' b).
Qed.

Lemma sliftn_add m n s : sliftn (m + n) s = sliftn m (sliftn n s).
Proof. exact: Nat.iter_add. Qed.

Lemma sliftn_S n s : sliftn (S n) s = slift (sliftn n s).
Proof. by []. Qed.

(** An operation that, like a substitution, pushes its substitution under
    an abstraction with [mkLlam] commutes with [mkLlam]. *)
Lemma op_mkLlam (op : sub -> lambda -> lambda) :
  (forall s ns b, op s (Llam ns b) = mkLlam ns (op (sliftn #|ns| s) b)) ->
  forall s ns lt, op s (mkLlam ns lt) = mkLlam ns (op (sliftn #|ns| s) lt).
Proof.
move=> Hop s [|na ns] lt //.
case: (Llam_dec lt) => [[ns2 [b ->]]|Hnl].
- have -> : mkLlam (na :: ns) (Llam ns2 b) = Llam ((na :: ns) ++ ns2) b by [].
  rw Hop Hop mkLlam_app length_app -sliftn_add.
  by rw Nat.add_comm.
- by rw mkLlam_nonlam // Hop.
Qed.

Lemma csubst_Llam s ns b : csubst s (Llam ns b) = mkLlam ns (csubst (sliftn #|ns| s) b).
Proof. by []. Qed.

Lemma remove_let_Llam s ns b :
  remove_let s (Llam ns b) = mkLlam ns (remove_let (sliftn #|ns| s) b).
Proof. by []. Qed.

Lemma simplify_Llam F s ns b :
  simplify F s (Llam ns b) = mkLlam ns (simplify (Nat.pred F) (sliftn #|ns| s) b).
Proof. by case: F. Qed.

Lemma lval_pass_nonlam l :
  (forall ns b, l <> Llam ns b) -> forall ns b, lval_pass l <> Llam ns b.
Proof.
case: l => [n|ns b|f a|t|tag args|ci pt sc [cs bs]|s|ind|d c|na d b|c|init defs|p c|kn] H ns' b' //=.
- by case: (H ns b).
- by case: (as_value tag (map lval_pass args)).
Qed.

Lemma lval_pass_mkLlam ns lt : lval_pass (mkLlam ns lt) = mkLlam ns (lval_pass lt).
Proof.
case: ns => [|na ns] //; case: (Llam_dec lt) => [[ns2 [b ->]]|Hnl] //.
by rw mkLlam_nonlam // mkLlam_nonlam //; apply: lval_pass_nonlam.
Qed.

(** An induction principle on lambda terms where the case of a match only
    needs the body of its return-type code [mkLlam ns lt] (which is not a
    subterm when [lt] is an abstraction). *)
Lemma mkLlam_P (P : lambda -> Prop) :
  (forall ns b, P b -> P (Llam ns b)) ->
  forall ns lt, P (mkLlam ns lt) -> (forall ns' b, mkLlam ns lt = Llam ns' b -> P b) -> P lt.
Proof.
move=> Hlam [|na ns] lt H1 H2 //.
case: (Llam_dec lt) => [[ns2 [b E]]|Hnl].
- by subst lt; apply: Hlam; apply: (H2 _ _ erefl).
- by apply: (H2 (na :: ns)); rw mkLlam_nonlam.
Qed.

Lemma lambda_ind_otr (P : lambda -> Prop) :
  (forall n, P (Lrel n)) ->
  (forall ns b, P b -> P (Llam ns b)) ->
  (forall f args, P f -> Forall P args -> P (Lapp f args)) ->
  (forall tag, P (Lint tag)) ->
  (forall tag args, Forall P args -> P (Lmakeblock tag args)) ->
  (forall ci pt sc brs, (forall ns lt, pt = mkLlam ns lt -> P lt) -> P sc ->
     Forall P (constant_branches brs) ->
     Forall (fun p => P p.2) (nonconstant_branches brs) -> P (Lcase ci pt sc brs)) ->
  (forall s, P (Lsort s)) ->
  (forall ind, P (Lind ind)) ->
  (forall d c, P d -> P c -> (forall ns b, c = Llam ns b -> P b) -> P (Lprod d c)) ->
  (forall na d b, P d -> P b -> P (Llet na d b)) ->
  (forall c, P (Lval c)) ->
  (forall init defs, Forall (fun d => P (lf_type d) /\ P (lf_body d)) defs -> P (Lfix init defs)) ->
  (forall p c, P c -> P (Lproj p c)) ->
  (forall kn, P (Lconst kn)) ->
  forall t, P t.
Proof.
move=> Hrel Hlam Happ Hint Hmb Hcase Hsort Hind Hprod Hlet Hval Hfix Hproj Hconst.
suff H : forall l, P l /\ forall ns b, l = Llam ns b -> P b by move=> l; case: (H l).
have Hf : forall l, Forall (fun l => P l /\ forall ns b, l = Llam ns b -> P b) l -> Forall P l.
  by move=> l H; apply: (Forall_impl H (fun _ => proj1)).
elim/lambda_ind_all.
- by move=> n; split => // ? ? E.
- by move=> ns b [IHb _]; split => [|? ? [_ <-]] //; apply: Hlam.
- by move=> f args [IHf _] /Hf IH; split => [|? ? E] //; apply: Happ.
- by move=> tag; split => // ? ? E.
- by move=> tag args /Hf IH; split => [|? ? E] //; apply: Hmb.
- move=> ci pt sc brs [IHpt IHpt'] [IHsc _] /Hf IHc IHb; split => [|? ? E] //.
  apply: Hcase => //.
  + by move=> ns lt E; subst pt; apply: mkLlam_P Hlam _ _ IHpt IHpt'.
  + by apply: (Forall_impl IHb (fun _ => proj1)).
- by move=> s; split => // ? ? E.
- by move=> ind; split => // ? ? E.
- by move=> d c [IHd _] [IHc IHc']; split => [|? ? E] //; apply: Hprod.
- by move=> na d b [IHd _] [IHb _]; split => [|? ? E] //; apply: Hlet.
- by move=> c; split => // ? ? E.
- move=> init defs IH; split => [|? ? E] //; apply: Hfix.
  by apply: (Forall_impl IH) => d [[? _] [? _]].
- by move=> p c [IHc _]; split => [|? ? E] //; apply: Hproj.
- by move=> kn; split => // ? ? E.
Qed.

Lemma map_ext_F {A B} (f g : A -> B) l : Forall (fun x => f x = g x) l -> map f l = map g l.
Proof. by elim=> //= x l' -> _ ->. Qed.

Lemma Forall2_map2 {A B A' B'} (R : A -> B -> Prop) (R' : A' -> B' -> Prop) φ g xs ys :
  Forall2 R xs ys -> Forall (fun y => forall x, R x y -> R' (φ x) (g y)) ys ->
  Forall2 R' (map φ xs) (map g ys).
Proof.
elim=> [|x y xs' ys' Hxy _ IH] Hg /=; first by constructor.
by case/Forall_cons_iff: Hg => Hy Hg; constructor; [apply: Hy | apply: IH].
Qed.

Lemma inst_up n σ t : inst (up n σ) t = inst (⇑^n σ) t.
Proof. exact: (inst_ext _ _ up_Upn t). Qed.

Lemma inst_Upn0 σ t : inst (⇑^0 σ) t = inst σ t.
Proof. exact: (inst_ext _ _ (Upn_0 σ) t). Qed.

Lemma inst_Upn1 σ t : inst (⇑^1 σ) t = inst (⇑ σ) t.
Proof. exact: (inst_ext _ _ (Upn_1 σ) t). Qed.

Lemma inst_Upn_Upn m n σ t : inst (⇑^m (⇑^n σ)) t = inst (⇑^(m + n) σ) t.
Proof. exact: (inst_ext _ _ (fun i => esym (Upn_Upn m n σ i)) t). Qed.

(** The branches of a match, rebuilt after a pass on the branch bodies. *)
Lemma lob_map ctors brs lbs cs bs (f : branch term -> branch term) (g : nat -> lambda -> lambda)
    (R Q : branch term -> lambda -> Prop) :
  (forall br, bcontext (f br) = bcontext br) ->
  Forall2 R brs lbs ->
  Forall (fun lb => forall br, R br lb -> #|bcontext br| = 0 -> Q (f br) (g 0 lb)) cs ->
  Forall (fun p => forall br, R br p.2 -> #|bcontext br| = #|p.1| -> Q (f br) (g #|p.1| p.2)) bs ->
  lambda_of_branches ctors brs (map Some lbs) = Some (cs, bs) ->
  exists lbs', Forall2 Q (map f brs) lbs' /\
    lambda_of_branches ctors (map f brs) (map Some lbs') =
      Some (map (g 0) cs, map (fun '(ids, b) => (ids, g #|ids| b)) bs).
Proof.
move=> Hf HR; elim: HR ctors cs bs => [|br lb brs' lbs' Hbr _ IH] [|cdecl ctors] cs bs Hc Hb //= E.
- by case: E => <- <-; exists [].
- move: E; case Hcond: (is_assumption_context _ && _) => //.
  case E: (lambda_of_branches ctors brs' (map Some lbs')) => [[cs' bs']|] //.
  have Hlen : #|bcontext br| = cstr_arity cdecl by case/andP: Hcond => _ /Nat.eqb_eq.
  case: Nat.eqb_spec => Ha [? ?]; subst cs bs.
  + case/Forall_cons_iff: Hc => Hlb Hc.
    have [lbs'' [HQ E']] := IH _ _ _ Hc Hb E.
    exists (g 0 lb :: lbs''); split; first by constructor => //; apply: (Hlb _ Hbr); lia.
    by rw /= Hf Hcond E'.
  + case/Forall_cons_iff: Hb => Hlb Hb.
    have [lbs'' [HQ E']] := IH _ _ _ Hc Hb E.
    have Hl : #|List.rev (map decl_name (bcontext br))| = #|bcontext br|.
      by rw List.length_rev length_map.
    exists (g #|bcontext br| lb :: lbs''); split.
    * by constructor => //; rw -Hl; apply: (Hlb _ Hbr); rw /= Hl.
    * by rw /= Hf Hcond E' Hl.
Qed.

Section Passes.
Context (Σ : global_env).

(** ** Generic lemmas: code for an instance *)

Lemma otr_mkLlam t ns b : otr Σ t (Llam ns b) -> otr Σ t (mkLlam ns b).
Proof.
move=> H; have [Hn H1] := otr_Llam_inv _ _ _ _ H.
case: ns Hn H H1 => [|na ns] Hn H H1; first by move: Hn => /=; lia.
case: (Llam_dec b) => [[ns2 [b2 E]]|Hnl]; last by rw mkLlam_nonlam.
subst b; have -> : mkLlam (na :: ns) (Llam ns2 b2) = Llam ((na :: ns) ++ ns2) b2 by [].
have [Hn2 H2] := otr_Llam_inv _ _ _ _ H1.
apply: o_lam; first by rw length_app; lia.
  by rw length_app; apply: ll_app (otr_Llam_like _ _ _ _ H) (otr_Llam_like _ _ _ _ H1).
have := mkApps_lift_rels t #|na :: ns| (#|na :: ns| + #|ns2|) ltac:(lia).
have -> : #|na :: ns| + #|ns2| - #|na :: ns| = #|ns2| by lia.
by rw length_app => <-.
Qed.

Lemma otr_mkLapp h f args las :
  otr Σ h f -> Forall2 (otr Σ) args las -> otr Σ (mkApps h args) (mkLapp f las).
Proof.
move=> Hf Ha; case: las Ha => [|la las] Ha.
  by have -> : args = [] by inversion Ha.
have Hne : args <> [] by inversion Ha.
have [[f' [a' Ef]]|Hna] : (exists f' a', f = Lapp f' a') \/ (forall f' a', f <> Lapp f' a').
  by case: f {Hf}; eauto; right.
- subst f; move/otr_Lapp_inv: Hf => [h' [targs [Hr [Hne' [Hh Hargs]]]]].
  apply: o_red (sred_mkApps_f _ _ _ args Hr) _; rw -mkApps_app /=.
  apply: o_app Hh _; first by case: (targs) Hne'.
  exact: Forall2_app.
- have -> : mkLapp f (la :: las) = Lapp f (la :: las).
    by case: f Hna {Hf} => // f' a' H; case: (H f' a').
  exact: o_app.
Qed.

Lemma sval_term_inst σ t c : sval_term Σ t c -> sval_term Σ (inst σ t) c.
Proof.
elim/sconst_ind_all: c t => [tag|tag cs IH] t H; inversion H; subst.
- rw inst_mkApps /=; apply: sv_int; eauto; by rw length_map.
- rw inst_mkApps map_app /=; apply: sv_block; eauto; rw ?length_map //.
  match goal with H : Forall2 _ _ _ |- _ => elim: H IH => [|a c0 l l' Ha _ IHl] IH end.
  + constructor.
  + by case/Forall_cons_iff: IH => IHa IH; constructor; [apply: IHa|apply: IHl].
Qed.

Lemma otr_Lint_inst σ t tag : otr Σ t (Lint tag) -> otr Σ (inst σ t) (Lint tag).
Proof.
move/otr_Lint_inv => [ind [c [u [pars [mib [oib [cdecl [Hr [Hi [Hp Ha]]]]]]]]]].
apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps /=.
by apply: o_int Hi _ Ha; rw length_map.
Qed.

Lemma otr_Lval_inst σ t c : otr Σ t (Lval c) -> otr Σ (inst σ t) (Lval c).
Proof.
move/otr_Lval_inv => [t1 [Hr Hs]]; apply: o_red (sred_inst _ σ _ _ Hr) _.
by apply: o_val; apply: sval_term_inst.
Qed.

Lemma otr_Lsort_inst σ t s : otr Σ t (Lsort s) -> otr Σ (inst σ t) (Lsort s).
Proof. by move/otr_Lsort_inv => Hr; apply: o_red (sred_inst _ σ _ _ Hr) _; apply: o_sort. Qed.

Lemma otr_Lind_inst σ t ind : otr Σ t (Lind ind) -> otr Σ (inst σ t) (Lind ind).
Proof. by move/otr_Lind_inv => Hr; apply: o_red (sred_inst _ σ _ _ Hr) _; apply: o_ind. Qed.

Lemma otr_Lconst_inst σ t kn : otr Σ t (Lconst kn) -> otr Σ (inst σ t) (Lconst kn).
Proof. by move/otr_Lconst_inv => Hr; apply: o_red (sred_inst _ σ _ _ Hr) _; apply: o_const. Qed.

Lemma otr_Lrel_inst σ t n l : otr Σ t (Lrel n) -> otr Σ (σ n) l -> otr Σ (inst σ t) l.
Proof. by move/otr_Lrel_inv => Hr; apply: o_red (sred_inst _ σ _ _ Hr). Qed.

Lemma otr_Llam_inst σ t ns b b' :
  otr Σ t (Llam ns b) -> (forall T, otr Σ T b -> otr Σ (inst (⇑^#|ns| σ) T) b') ->
  otr Σ (inst σ t) (Llam ns b').
Proof.
move=> Ht Hb; have [Hn H] := otr_Llam_inv _ _ _ _ Ht; apply: o_lam => //.
  exact: lam_like_inst (otr_Llam_like _ _ _ _ Ht).
by rw mkApps_lift_inst; apply: Hb.
Qed.

Lemma otr_Lapp_inst σ t f args f' g :
  otr Σ t (Lapp f args) -> (forall T, otr Σ T f -> otr Σ (inst σ T) f') ->
  Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) (g a)) args ->
  otr Σ (inst σ t) (mkLapp f' (map g args)).
Proof.
move/otr_Lapp_inv => [h [targs [Hr [Hne [Hh Ha]]]]] Hf Hg.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps.
by apply: otr_mkLapp; [apply: Hf | apply: Forall2_map2 Ha Hg].
Qed.

Lemma otr_Lmakeblock_inst σ t tag args g :
  otr Σ t (Lmakeblock tag args) ->
  Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) (g a)) args ->
  otr Σ (inst σ t) (Lmakeblock tag (map g args)).
Proof.
move/otr_Lmakeblock_inv => [ind [c [u [pars [targs [mib [oib [cdecl [Hr [Hi [Hp [Ha [Hpos Hargs]]]]]]]]]]]]] Hg.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps map_app /=.
apply: o_block Hi _ _ _ _; rw ?length_map //.
exact: Forall2_map2 Hargs Hg.
Qed.

(** The codomain of a product, given by its body under [ns] binders. *)
Lemma otr_prod_body_mkLlam B ns x :
  0 < #|ns| -> lam_like Σ (#|ns| - 1) B ->
  otr Σ (mkApps (lift0 (#|ns| - 1) B) (rels (#|ns| - 1))) x ->
  exists ns' b', mkLlam ns x = Llam ns' b' /\ 0 < #|ns'| /\ lam_like Σ (#|ns'| - 1) B /\
    otr Σ (mkApps (lift0 (#|ns'| - 1) B) (rels (#|ns'| - 1))) b'.
Proof.
case: ns => [|na ns] /= Hn HB Hx; first lia.
case: (Llam_dec x) => [[ns2 [b2 E]]|Hnl].
- subst x; exists ((na :: ns) ++ ns2), b2; split => //.
  have [Hn2 H2] := otr_Llam_inv _ _ _ _ Hx.
  split; first by rw length_app /=; lia.
  split.
    have -> : #|(na :: ns) ++ ns2| - 1 = #|ns| - 0 + #|ns2| by rw length_app /=; lia.
    exact: ll_app HB (otr_Llam_like _ _ _ _ Hx).
  have := mkApps_lift_rels B (#|ns| - 0) (#|ns| - 0 + #|ns2|) ltac:(lia).
  rw (_ : #|ns| - 0 + #|ns2| - (#|ns| - 0) = #|ns2|); first lia.
  move=> E; move: H2; rw E => H2.
  have E2 : #|(na :: ns) ++ ns2| - 1 = #|ns| - 0 + #|ns2| by rw length_app /=; lia.
  by rw E2.
- exists (na :: ns), x; split; [|split => //].
  by case: x Hnl Hx => //= ns' b' /(_ ns' b').
Qed.

Lemma otr_Lprod_inst σ t d c d' c' (g : nat -> lambda -> lambda) :
  otr Σ t (Lprod d c) -> (forall T, otr Σ T d -> otr Σ (inst σ T) d') ->
  (forall ns b, c = Llam ns b ->
     c' = mkLlam ns (g #|ns| b) /\
     forall T, otr Σ T b -> otr Σ (inst (⇑^#|ns| σ) T) (g #|ns| b)) ->
  otr Σ (inst σ t) (Lprod d' c').
Proof.
move/otr_Lprod_inv_body => [na [A [B [ns [b [Hr [HA [Ec [Hn [HBl HB]]]]]]]]]] Hd Hc.
have [Ec' Hg] := Hc _ _ Ec.
have HB' : otr Σ (mkApps (lift0 (#|ns| - 1) (inst (⇑ σ) B)) (rels (#|ns| - 1))) (g #|ns| b).
  rw -inst_Upn1 mkApps_lift_inst inst_Upn_Upn.
  by rw (_ : #|ns| - 1 + 1 = #|ns|); [lia | apply: Hg].
have [ns' [b' [E' [Hn' [HBl' HB'']]]]] :=
  otr_prod_body_mkLlam _ _ _ Hn (lam_like_inst _ _ _ _ HBl) HB'.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw Ec' E' /=.
apply: o_prod => //; first exact: Hd.
all: by rw inst_up inst_Upn1.
Qed.

Lemma otr_Llet_dec σ t na d b : otr Σ t (Llet na d b) ->
  exists a u, otr Σ a d /\ otr Σ u b /\
    (forall As, sred Σ (mkApps (inst σ t) As) (mkApps (inst (inst σ a ⋅ σ) u) As)) /\
    (forall As na' d' b', otr Σ (inst σ a) d' ->
       otr Σ (mkApps (inst (⇑ σ) u) (map (lift0 1) As)) b' ->
       otr Σ (mkApps (inst σ t) As) (Llet na' d' b')).
Proof.
move/otr_Llet_inv => [h [pre [a [post [Hr [Ha Hb]]]]]].
exists a, (letbody h pre post); split => //; split => //; split.
- move=> As; apply: sred_mkApps_f; rw let_inst.
  by have := sred_inst _ σ _ _ Hr; rw inst_mkApps map_app.
- move=> As na' d' b' Hd Hb'.
  apply: o_red (sred_mkApps_f _ _ _ As (sred_inst _ σ _ _ Hr)) _.
  rw inst_mkApps map_app /= -mkApps_app -app_assoc /=.
  apply: o_let Hd _.
  by move: Hb'; rw let_up -letbody_app.
Qed.

Lemma otr_Lcase_inst σ t ci pt sc cs bs pt' sc' (g : nat -> lambda -> lambda) :
  otr Σ t (Lcase ci pt sc (mk_lam_branches cs bs)) ->
  (forall ns lt T, pt = mkLlam ns lt -> otr Σ T lt ->
     exists lt', pt' = mkLlam ns lt' /\ otr Σ (inst (⇑^#|ns| σ) T) lt') ->
  (forall T, otr Σ T sc -> otr Σ (inst σ T) sc') ->
  Forall (fun lb => forall T, otr Σ T lb -> otr Σ (inst σ T) (g 0 lb)) cs ->
  Forall (fun p => forall T, otr Σ T p.2 -> otr Σ (inst (⇑^#|p.1| σ) T) (g #|p.1| p.2)) bs ->
  otr Σ (inst σ t)
    (Lcase ci pt' sc' (mk_lam_branches (map (g 0) cs) (map (fun '(ids, b) => (ids, g #|ids| b)) bs))).
Proof.
move/otr_Lcase_inv => [p [c [brs [mib [oib [lt [ns [lbs [cs0 [bs0
  [Hr [Hc [Hl [Hnp [Hass [Hlt [Hns [Ept [Hbrs [Hlob Eb]]]]]]]]]]]]]]]]]]]] Hpt Hsc Hcs Hbs.
case: Eb => ? ?; subst cs0 bs0.
have [lt' [Ept' Hlt']] := Hpt _ _ _ Ept Hlt.
have Hcs' : Forall (fun lb => forall br, otr Σ (bbody br) lb -> #|bcontext br| = 0 ->
    otr Σ (bbody (map_branch_shift inst up σ br)) (g 0 lb)) cs.
  apply: (Forall_impl Hcs) => lb H br Hb Hn /=.
  by rw inst_up Hn inst_Upn0; apply: H.
have Hbs' : Forall (fun p => forall br, otr Σ (bbody br) p.2 -> #|bcontext br| = #|p.1| ->
    otr Σ (bbody (map_branch_shift inst up σ br)) (g #|p.1| p.2)) bs.
  apply: (Forall_impl Hbs) => q H br Hb Hn /=.
  by rw inst_up Hn; apply: H.
have [lbs' [HQ Hlob']] := lob_map _ _ _ _ _ (map_branch_shift inst up σ) g
  (fun br lb => otr Σ (bbody br) lb) (fun br lb => otr Σ (bbody br) lb) (fun br => erefl)
  Hbrs Hcs' Hbs' Hlob.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw /= Ept'.
apply: (o_case _ _ _ _ _ _ mib oib lt' ns lbs') => //.
- exact: Hsc.
- by rw /= inst_up -Hns.
Qed.

Lemma otr_Lfix_inst σ t i defs (gt gb : lambda -> lambda) :
  otr Σ t (Lfix i defs) ->
  Forall (fun d => (forall T, otr Σ T (lf_type d) -> otr Σ (inst σ T) (gt (lf_type d))) /\
                   (forall T, otr Σ T (lf_body d) ->
                      otr Σ (inst (⇑^#|defs| σ) T) (gb (lf_body d)))) defs ->
  otr Σ (inst σ t) (Lfix i (map (fun '(mk_lfixdef r ty bd) => mk_lfixdef r (gt ty) (gb bd)) defs)).
Proof.
move/otr_Lfix_inv => [mfix [Hr Hd]] Hg.
have Hl : #|mfix| = #|defs| := Forall2_length Hd.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw /=; apply: o_fix.
apply: Forall2_map2 Hd _; apply: (Forall_impl Hg) => -[r ty bd] /= [Ht Hb] d [Er [HT HB]].
by split => //; split; [apply: Ht | rw inst_up Hl; apply: Hb].
Qed.

Lemma otr_Lproj_inst σ t p c (g : lambda -> lambda) :
  otr Σ t (Lproj p c) -> (forall T, otr Σ T c -> otr Σ (inst σ T) (g c)) ->
  otr Σ (inst σ t) (Lproj p (g c)).
Proof.
move/otr_Lproj_inv => [tc [Hr Hc]] Hg.
by apply: o_red (sred_inst _ σ _ _ Hr) _; rw /=; apply: o_proj; apply: Hg.
Qed.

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
  by apply: map_ext_F; apply: (Forall_impl IHa) => a Ha; apply: Ha.
- by [].
- move=> tag args IHa k n s H /=; f_equal.
  by apply: map_ext_F; apply: (Forall_impl IHa) => a Ha; apply: Ha.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs k n s H.
  rw (IHpt k n s H) (IHsc k n s H); f_equal; f_equal.
  + by apply: map_ext_F; apply: (Forall_impl IHcs) => a Ha; apply: Ha.
  + apply: map_ext_F; apply: (Forall_impl IHbs) => -[ids b] /= Hb; f_equal.
    by apply: Hb; apply: sliftn_lift_spec.
- by [].
- by [].
- by move=> d c IHd IHc k n s H /=; rw (IHd k n s H) (IHc k n s H).
- move=> na d b IHd IHb k n s H /=; rw (IHd k n s H) (IHb k (S n) (slift s)) //.
  exact: (sliftn_lift_spec k n s H 1).
- by [].
- move=> init defs IH k n s H /=; f_equal.
  apply: map_ext_F; apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb].
  rw (Ht k n s H) (Hb k (#|defs| + n) (sliftn #|defs| s)) //.
  exact: sliftn_lift_spec.
- by move=> p c IHc k n s H /=; rw (IHc k n s H).
- by [].
Qed.

Lemma csubst_otr_gen l : forall s σ t, csg s σ -> otr Σ t l -> otr Σ (inst σ t) (csubst s l).
Proof.
elim/lambda_ind_otr: l.
- by move=> n s σ t Hs H; apply: otr_Lrel_inst H _; apply: csg_compat.
- move=> ns b IH s σ t Hs H; apply: otr_mkLlam; apply: otr_Llam_inst H _ => T HT.
  by apply: IH HT; apply: csg_up.
- move=> f args IHf IHa s σ t Hs H; apply: otr_Lapp_inst H _ _.
  + by move=> T HT; apply: IHf.
  + by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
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
- by move=> ind s σ t _; apply: otr_Lind_inst.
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
- by move=> kn s σ t _; apply: otr_Lconst_inst.
Qed.

Lemma lift_otr k t l : otr Σ t l -> otr Σ (lift0 k t) (lift_lam k 0 l).
Proof.
move=> H; have Hs : forall i, (fun i => Lrel (k + i)) i = Lrel (if 0 <=? i then k + i else i) by [].
rw (lift_lam_csubst l k 0 _ Hs) lift0_inst.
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
  exact: (mkApps_lift_rels t 1 (S (S #|lids|)) ltac:(lia)).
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

Section Step.
Context (F : nat) (IH : simp_ok F) (IHp : simp_ok (Nat.pred F)).

Lemma simplify_S_otr s σ t l :
  compat s σ -> otr Σ t l -> otr Σ (inst σ t) (simplify (S F) s l).
Proof.
case: IH => [IH1 [IH2 _]]; case: IHp => [IHp1 _].
move=> Hs; case: l => [n|ns b|f args|tag|tag args|ci pt sc [cs bs]|so|ind|d c|na d b|c|init defs|p c|kn] H /=.
- exact: otr_Lrel_inst H (Hs n).
- apply: otr_mkLlam; apply: otr_Llam_inst H _ => T HT.
  by apply: IH1 HT; apply: compat_sliftn.
- move/otr_Lapp_inv: H => [h [targs [Hr [Hne [Hh Ha]]]]].
  apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps.
  exact: IH2 _ _ _ _ _ _ Hs Hh (argrel_map _ _ _ _ Ha Hs).
- exact: otr_Lint_inst H.
- apply: otr_Lmakeblock_inst H _.
  by apply/Forall_forall => a _ T HT; apply: IH1 Hs HT.
- apply: (otr_Lcase_inst _ _ _ _ _ _ _ _ _ (fun n => simplify F (sliftn n s)) H).
  + move=> [|na ns] lt T -> HT.
    * exists (simplify F s lt); split => //.
      by rw inst_Upn0; apply: IH1 Hs HT.
    * case: (Llam_dec lt) => [[ns2 [b2 Elt]]|Hnl].
      -- subst lt.
        have -> : mkLlam (na :: ns) (Llam ns2 b2) = Llam ((na :: ns) ++ ns2) b2 by [].
        rw simplify_Llam mkLlam_app; eexists; split; first reflexivity.
        apply: otr_mkLlam; apply: otr_Llam_inst HT _ => T' HT'.
        have E : #|(na :: ns) ++ ns2| = #|ns2| + #|na :: ns| by rw length_app; lia.
        rw E inst_Upn_Upn; apply: IHp1 HT'.
        exact: compat_sliftn.
      -- rw mkLlam_nonlam // simplify_Llam.
        exists (simplify (Nat.pred F) (sliftn #|na :: ns| s) lt); split => //.
        by apply: IHp1 HT; apply: compat_sliftn.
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
- exact: otr_Lconst_inst H.
Qed.

Lemma simplify_app_S_otr sf σ t f args As :
  compat sf σ -> otr Σ t f -> Forall2 argrel As args ->
  otr Σ (mkApps (inst σ t) As) (simplify_app (S F) sf f args).
Proof.
case: IH => [IH1 [IH2 IH3]] Hs H HA.
have Hargs : Forall2 (otr Σ) As (map (fun '(s, a) => simplify F s a) args).
  by apply: argrel_otr HA _ => sa σa A0 a; apply: IH1.
have Hdef : forall f, otr Σ t f ->
    otr Σ (mkApps (inst σ t) As) (mkLapp (simplify F sf f) (map (fun '(s, a) => simplify F s a) args)).
  by move=> f' Hf; apply: otr_mkLapp Hargs; apply: IH1 Hs Hf.
case: f H => [n|ns b|f0 args0|tag|tag a0|ci pt sc brs|so|ind|d c|na d b|c|init defs|p c|kn] H /=;
  try exact: Hdef H.
- have Hn : otr Σ (inst σ t) (sf n) := otr_Lrel_inst _ _ _ _ H (Hs n).
  case E: (sf n) => [m|ns b|f' a'|tg|tg a'|ci pt sc brs|so|ind|d c|na d b|c|init defs|p c|kn];
    rw E in Hn;
    try exact: otr_mkLapp Hn Hargs.
  have := IH3 sid ids (inst σ t) ns b args As compat_id (lstate_Llam _ _ _ Hn) HA.
  by rw subst_ids.
- exact: IH3 Hs (lstate_Llam _ _ _ H) HA.
- move/otr_Lapp_inv: H => [h [targs [Hr [Hne [Hh Ha]]]]].
  apply: o_red (sred_mkApps_f _ _ _ As (sred_inst _ σ _ _ Hr)) _.
  rw inst_mkApps -mkApps_app.
  exact: IH2 _ _ _ _ _ _ Hs Hh (Forall2_app (argrel_map _ _ _ _ Ha Hs) HA).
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
    * apply: (o_let _ (inst σ t) [] A As'); first exact: Ha'.
      rw /= -app_up_inst.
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
- move=> f args IHf IHa s σ t Hs H; apply: otr_Lapp_inst H _ _.
  + by move=> T HT; apply: IHf.
  + by apply: (Forall_impl IHa) => a Ha T HT; apply: Ha.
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
- by move=> ind s σ t _; apply: otr_Lind_inst.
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
- by move=> kn s σ t _; apply: otr_Lconst_inst.
Qed.

(** ** [lval_pass] *)

Lemma values_sval targs las cs :
  Forall2 (otr Σ) targs las -> opt_list (map get_value las) = Some cs ->
  exists targs1, Forall2 (sred Σ) targs targs1 /\ Forall2 (sval_term Σ) targs1 cs.
Proof.
move=> H; elim: H cs => [|A la targs' las' HA _ IH] cs /=.
  by case=> <-; exists []; split; constructor.
case Ev: (get_value la) => [v|] //.
case Eo: (opt_list (map get_value las')) => [vs|] // [<-].
have [targs1 [Hr Hs]] := IH _ Eo.
have [A1 [HrA HsA]] : exists A1, sred Σ A A1 /\ sval_term Σ A1 v.
{ case: la Ev HA => //= [tag|c] [<-].
  - move/otr_Lint_inv => [ind [c [u [pars [mib [oib [cdecl [Hr' [Hi [Hp Ha]]]]]]]]]].
    by eexists; split; [exact: Hr' | apply: sv_int Hi Hp Ha].
  - by move/otr_Lval_inv. }
by exists (A1 :: targs1); split; constructor.
Qed.

Theorem lval_pass_otr l : forall t, otr Σ t l -> otr Σ t (lval_pass l).
Proof.
elim/lambda_ind_otr: l.
- by [].
- move=> ns b IH t Ht /=; have [Hn H] := otr_Llam_inv _ _ _ _ Ht.
  by apply: o_lam Hn (otr_Llam_like _ _ _ _ Ht) _; apply: IH.
- move=> f args IHf IHa t /otr_Lapp_inv [h [targs [Hr [Hne [Hh Ha]]]]] /=.
  apply: o_red Hr _; apply: o_app Hne (IHf _ Hh) _.
  rw -(map_id targs); apply: Forall2_map2 Ha _.
  by apply: (Forall_impl IHa) => a Ha' T HT; apply: Ha'.
- by [].
- move=> tag args IHa t
    /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hr [Hi [Hp [Hl [Hpos Ha]]]]]]]]]]]]] /=.
  have Ha' : Forall2 (otr Σ) targs (map lval_pass args).
    rw -(map_id targs); apply: Forall2_map2 Ha _.
    by apply: (Forall_impl IHa) => a Ha' T HT; apply: Ha'.
  apply: o_red Hr _; rw /as_value.
  case Eo: (opt_list (map get_value (map lval_pass args))) => [cs|].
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
- move=> na d b IHd IHb t /otr_Llet_inv [h [pre [a [post [Hr [Ha Hb]]]]]] /=.
  by apply: o_red Hr _; apply: o_let; [apply: IHd | apply: IHb].
- by [].
- move=> init defs IH t /otr_Lfix_inv [mfix [Hr Hd]] /=.
  apply: o_red Hr _; apply: o_fix; rw -(map_id mfix); apply: Forall2_map2 Hd _.
  apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb] d [Er [HT HB]].
  by split => //; split; [apply: Ht | apply: Hb].
- move=> p c IHc t /otr_Lproj_inv [tc [Hr Hc]] /=.
  by apply: o_red Hr _; apply: o_proj; apply: IHc.
- by [].
Qed.

(** ** The translation

    [lambda_of_term] gives code for the term it translates (moved here
    from Denote.v; proved by induction on the size of the term, which
    reaches the bodies of fixpoints). *)

Lemma In_list_size {A} (f : A -> nat) x l : In x l -> f x <= list_size f l.
Proof. by elim: l => //= y l IH [<-|/IH]; lia. Qed.

Lemma size_pos t : 0 < size t.
Proof. by case: t => *; rw /=; lia. Qed.

Lemma Forall2_In_impl {A B} (R R' : A -> B -> Prop) xs ys :
  (forall x y, In x xs -> R x y -> R' x y) -> Forall2 R xs ys -> Forall2 R' xs ys.
Proof.
move=> H HR; elim: HR H => [|x y xs' ys' Hxy _ IH] H; constructor.
- by apply: H => //; left.
- by apply: IH => x' y' Hi; apply: H; right.
Qed.

End Passes.

(** The table of compiled bodies used by the translation: its aliases
    unfold to the constant they name ([alias_ok]), and no constant has an
    unused parameter ([no_masks]: the mask of every compiled body is
    empty, so the translation never erases an argument). [no_masks] is a
    hypothesis of the theorems on constants (PLAN.md, trusted base): the
    dummy [Lint 0] genlambda puts in place of an erased argument is code
    for no term ([otr]), and the soundness argument (the body never reads
    it) is not formalised. *)
Definition alias_ok (Σ : global_env) (CT : ctable) : Prop :=
  forall k k', CT k = Some (BCalias k') -> sred Σ (tConst k []) (tConst k' []).

Definition no_masks (CT : ctable) : Prop :=
  forall k m lb, CT k = Some (BCdefined m lb) -> m = [].

Lemma mask_args_nil largs : mask_args [] largs = largs.
Proof.
have Hk i : mask_keep [] i = true by case: i.
have H l n : mapi_rec (fun i a => if mask_keep [] i then a else Some (Lint 0)) l n = l.
  by elim: l n => //= a l IH n; rw IH Hk.
exact: H.
Qed.

Section Lot.
Context (Σ : global_env) (CT : ctable) (Halias : alias_ok Σ CT) (Hnm : no_masks CT).

Lemma get_alias_sred fuel kn kn' m :
  get_alias CT fuel kn = Some (kn', m) -> sred Σ (tConst kn []) (tConst kn' []) /\ m = [].
Proof.
elim: fuel kn => [|fuel IH] kn /=; case E: (CT kn) => [[m0 lb|k|]|] //.
- by move=> [<- <-]; split; [apply: sred_refl | apply: Hnm E].
- by move=> [<- <-]; split; [apply: sred_refl | ].
- by move=> [<- <-]; split; [apply: sred_refl | apply: Hnm E].
- by move=> /IH [H ->]; split => //; apply: sred_trans (Halias _ _ E) H.
- by move=> [<- <-]; split; [apply: sred_refl | ].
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

(** By induction on the size of the term. *)

Lemma lot_otr_size n : forall t l, size t < n -> lambda_of_term Σ t = Some l -> otr Σ t l.
Proof.
elim: n => [|n IH] t l Hs; first lia.
have IHs : forall u, size u < size t -> forall l, lambda_of_term Σ u = Some l -> otr Σ u l.
  by move=> u Hu l'; apply: IH; lia.
have IHargs : forall args las, list_size size args < size t ->
    Forall2 (fun a l => lambda_of_term Σ a = Some l) args las -> Forall2 (otr Σ) args las.
  move=> args las Ha; apply: Forall2_In_impl => a la Hin; apply: IHs.
  by have := In_list_size size _ _ Hin; lia.
move/lot_specP => Hsp; case: t l / Hsp IHs IHargs {Hs IH}.
- by move=> n0 _ _; apply: o_rel.
- move=> na A t1 ids b E IHs _; apply: otr_lam_cons; apply: IHs E; rw /=; lia.
- move=> na A t1 b E _ IHs _; apply: otr_lam_one; apply: IHs E; rw /=; lia.
- move=> h args lf las _ _ _ Hne Eh Eargs IHs IHargs; apply: o_app => //.
  + apply: IHs Eh; rw size_mkApps.
    by case: (args) Hne => [|a args'] // _ /=; have := size_pos a; lia.
  + by apply: IHargs Eargs; rw size_mkApps; have := size_pos h; lia.
- move=> ind c u pars mib oib cdecl tag Hi Hle Hpos _ _.
  apply: o_lam; rw repeat_length //; last exact: otr_expand Hi Hle.
  by apply: ll_ctor Hi _; lia.
- move=> ind c u pars args mib oib cdecl tag las Hi Hp Ha Eargs _ IHargs.
  rw mkApps_app; apply: o_app.
  + by case: (args) Ha => //= ; lia.
  + apply: o_lam; rw repeat_length; first lia.
      by apply: ll_ctor Hi _; lia.
    have := otr_expand Σ ind c u pars mib oib cdecl tag Hi ltac:(lia).
    by rw Hp Nat.sub_diag.
  + by apply: IHargs Eargs; rw size_mkApps list_size_app /=; lia.
- by move=> ind c u pars mib oib cdecl tag Hi Hp Ha _ _; apply: o_int Hi Hp Ha.
- move=> ind c u pars args mib oib cdecl tag las Hi Hp Ha Hpos Eargs _ IHargs.
  apply: o_block Hi Hp Ha Hpos _.
  by apply: IHargs Eargs; rw size_mkApps list_size_app /=; lia.
- move=> ci p c brs pt lc mib oib cs bs Ec Ei Hnpar Ep Ebr IHs _.
  move: Ep; rw /lambda_of_pred; case: ifP => // Hass.
  case Elt: (lambda_of_term Σ (preturn p)) => [lt|] // [<-].
  have Hlt : otr Σ (preturn p) lt by apply: IHs Elt; rw /= /predicate_size; lia.
  have [lbs Elbs] := branches_Some _ _ _ _ _ Ebr.
  rw Elbs in Ebr.
  apply: (o_case _ _ _ _ _ _ mib oib lt _ lbs) => //.
  + by apply: IHs Ec; rw /=; lia.
  + by rw List.length_rev length_map.
  + apply: Forall2_In_impl (Forall2_map_Some _ _ _ Elbs) => br lb Hin E.
    apply: IHs E; have := In_list_size (branch_size size) _ _ Hin.
    have : size (bbody br) <= branch_size size br by rw /branch_size; lia.
    by rw /=; lia.
- by move=> s _ _; apply: o_sort.
- by move=> ind _ _; apply: o_ind.
- move=> na A B ld lc EA EB IHs _; apply: o_prod => //.
  + by apply: IHs EA; rw /=; lia.
  + exact: ll_zero.
  + by rw /= lift0_p; apply: IHs EB; rw /=; lia.
- move=> mfix i defs Ed IHs _; apply: o_fix; apply: lambda_of_fixdefs_otr Ed => d Hd.
  have := In_list_size (def_size size) _ _ Hd.
  have : size (dtype d) + size (dbody d) <= def_size size d by [].
  by move=> ? ?; split => l' E; apply: IHs E; rw /= /mfixpoint_size; lia.
- move=> p c lc Ec IHs _; apply: o_proj.
  by apply: IHs Ec; rw /=; lia.
- move=> kn args kn' mask las Ea Eargs _ IHargs.
  have [Hs Em] := get_alias_sred _ _ _ _ Ea; subst mask.
  move: Eargs; rw mask_args_nil => /opt_list_map_Forall2 Eargs.
  have Hc : otr Σ (tConst kn []) (Lconst kn') by apply: o_red Hs (o_const _ _).
  case: las Eargs => [|la las] Eargs.
  + by inversion Eargs; subst; exact: Hc.
  + apply: o_app => //; first by inversion Eargs.
    by apply: IHargs Eargs; rw size_mkApps /=; lia.
Qed.

Lemma lot_otr t l : lambda_of_term Σ t = Some l -> otr Σ t l.
Proof. exact: lot_otr_size (Nat.lt_succ_diag_r (size t)). Qed.

(** ** The code the VM runs *)

Theorem vm_lambda_otr t l : vm_lambda_of_term Σ CT t = Some l -> otr Σ t l.
Proof.
rw /vm_lambda_of_term; case E: (Translate.lambda_of_term Σ CT t) => [l0|] //= [<-].
have H := lval_pass_otr Σ _ _ (lot_otr t l0 E).
have := simplify_otr Σ (vm_fuel (lval_pass l0)) _ _ _ _ (compat_id Σ) H.
rw subst_ids => /(remove_let_otr Σ _ _ _ _ (compat_id Σ)).
by rw subst_ids.
Qed.

End Lot.

(** ** Soundness of evaluation of the translation (Denote.v) *)

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).

Context (Hcc : ccode_sound Σ) (Halias : alias_ok Σ (ccode Σ)) (Hnm : no_masks (ccode Σ)).

Theorem eval_sound ρ l v t σ T :
  eval (ccode Σ) ρ l v -> lambda_of_term Σ (ccode Σ) t = Some l -> Forall2 (denote Σ) ρ σ ->
  Σ ;;; Γ |- subst σ 0 t : T ->
  exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote Σ v t'.
Proof. by move=> He /(lot_otr _ _ Halias Hnm) Hl; apply: (eval_sound_otr Σ wfΣ Γ Hcc) He Hl. Qed.

End Sound.
