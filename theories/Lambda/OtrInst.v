(** * L1: code for an instance of a term

    Generic facts on [otr] (Otr.v) under the instantiation of the term by a
    substitution of the sigma calculus ([inst]): the inversions [otr_*_inst]
    by the shape of the code, used by the passes of the VM compiler
    (OptimizeCorrect.v), and [otr_inst_occ]: code in which some variables
    do not occur is code for any instance of its term that changes only
    those variables (genlambda's erasure of unused parameters, Denote.v).
    Split from OptimizeCorrect.v so that Denote.v can use them. *)

From Stdlib Require Import List PeanoNat Lia Wf_nat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICTyping PCUICSize.
From VMC.Lambda Require Import Syntax Translate Eval Optimize Otr Ctable LiftL.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.
Local Open Scope sigma_scope.
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require Import ArrOps PrimRed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Sigma calculus (more in Otr.v) *)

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
case: l => [n|ns b|f a|t|tag args|ci pt sc [cs bs]|s|ind uI|d c|na d b|c|init defs|p c|init defs|kn uC|i|kn op args|args def|kn uC op args] H ns' b' //=.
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
  (forall ind u, P (Lind ind u)) ->
  (forall d c, P d -> P c -> (forall ns b, c = Llam ns b -> P b) -> P (Lprod d c)) ->
  (forall na d b, P d -> P b -> P (Llet na d b)) ->
  (forall c, P (Lval c)) ->
  (forall init defs, Forall (fun d => P (lf_type d) /\ P (lf_body d)) defs -> P (Lfix init defs)) ->
  (forall p c, P c -> P (Lproj p c)) ->
  (forall init defs, Forall (fun d => P d.1 /\ forall ns x, d.2 = mkLlam ns x -> P x) defs ->
     P (Lcofix init defs)) ->
  (forall kn u, P (Lconst kn u)) ->
  (forall i, P (Luint i)) ->
  (forall kn op args, Forall P args -> P (Lprim kn op args)) ->
  (forall args def, Forall P args -> P def -> P (Lparray args def)) ->
  (forall kn u op args, Forall P args -> P (Lcamlprim kn u op args)) ->
  forall t, P t.
Proof.
move=> Hrel Hlam Happ Hint Hmb Hcase Hsort Hind Hprod Hlet Hval Hfix Hproj Hcofix Hconst Huint Hprim
  Hparr Hcaml.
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
- by move=> ind u; split => // ? ? E.
- by move=> d c [IHd _] [IHc IHc']; split => [|? ? E] //; apply: Hprod.
- by move=> na d b [IHd _] [IHb _]; split => [|? ? E] //; apply: Hlet.
- by move=> c; split => // ? ? E.
- move=> init defs IH; split => [|? ? E] //; apply: Hfix.
  by apply: (Forall_impl IH) => d [[? _] [? _]].
- by move=> p c [IHc _]; split => [|? ? E] //; apply: Hproj.
- move=> init defs IH; split => [|? ? E] //; apply: Hcofix.
  apply: (Forall_impl IH) => d [[H1 _] [H2 H2']]; split => // ns x E.
  by rw E in H2 H2'; apply: mkLlam_P Hlam _ _ H2 H2'.
- by move=> kn u; split => // ? ? E.
- by move=> i; split => // ? ? E.
- by move=> kn op args /Hf IH; split => [|? ? E] //; apply: Hprim.
- by move=> args def /Hf IH [IHd _]; split => [|? ? E] //; apply: Hparr.
- by move=> kn u op args /Hf IH; split => [|? ? E] //; apply: Hcaml.
Qed.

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

(** ** [let_split] (the terms with an [Llet] as code) *)

Lemma let_split_inst σ t a u :
  let_split t a u -> let_split (inst σ t) (inst σ a) (inst (⇑ σ) u).
Proof.
case=> {t a u} [h pre a post|na a A b args].
- by rw let_up inst_mkApps map_app; exact: sp_arg.
- rw !inst_mkApps /= inst_up inst_Upn1 map_map.
  have -> : map (fun x => inst (⇑ σ) (lift0 1 x)) args = map (lift0 1) (map (inst σ) args).
    by rw map_map; apply: map_ext => x; rw lift1_inst.
  exact: sp_letin.
Qed.

Lemma let_split_app t a u As :
  let_split t a u -> let_split (mkApps t As) a (mkApps u (map (lift0 1) As)).
Proof.
case=> {t a u} [h pre a post|na a A b args].
- by rw -mkApps_app -letbody_app -app_assoc; exact: sp_arg.
- by rw -!mkApps_app -map_app; exact: sp_letin.
Qed.

Lemma let_split_sred Σ σ t a u :
  let_split t a u -> sred Σ (inst σ t) (inst (inst σ a ⋅ σ) u).
Proof.
case=> {t a u} [h pre a post|na a A b args].
- by rw let_inst inst_mkApps map_app; exact: sred_refl.
- have E : map (inst (inst σ a ⋅ σ)) (map (lift0 1) args) = map (inst σ) args.
    by rw map_map; apply: map_ext => x; exact: inst_lift1_cons.
  rw !inst_mkApps /= E; apply: sred_mkApps_f; rw -subst10_inst_up.
  exact: sred_zeta.
Qed.

Section Passes.
Context {Σ : global_env}.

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
have := mkApps_lift_rels_add t #|na :: ns| (#|na :: ns| + #|ns2|) ltac:(lia).
have -> : #|na :: ns| + #|ns2| - #|na :: ns| = #|ns2| by lia.
by rw length_app => <-.
Qed.

(** A masked application followed by more arguments. *)
Lemma margs_app m a1 l1 a2 l2 :
  margs Σ m a1 l1 -> Forall2 (otr Σ) a2 l2 -> margs Σ m (a1 ++ a2) (l1 ++ l2).
Proof.
move=> [Hlen H] H2; split; first by rw !length_app Hlen (Forall2_length H2).
move=> i a l; case: (Nat.ltb_spec i #|a1|) => Hi.
- rw !nth_error_app1 -?Hlen //; exact: H.
- rw !nth_error_app2 -?Hlen // => Ha Hl; left.
  exact: Forall2_nth_error H2 Ha Hl.
Qed.

Lemma otr_mkLapp h f args las :
  otr Σ h f -> Forall2 (otr Σ) args las -> otr Σ (mkApps h args) (mkLapp f las).
Proof.
move=> Hf Ha; case: las Ha => [|la las] Ha.
  by have -> : args = [] by inversion Ha.
have Hne : args <> [] by inversion Ha.
have [[f' [a' Ef]]|Hna] : (exists f' a', f = Lapp f' a') \/ (forall f' a', f <> Lapp f' a').
  by case: f {Hf}; eauto; right.
- subst f; case/otr_Lapp_inv_gen: Hf => [[h' [targs [Hr [Hne' [Hh Hargs]]]]]|
    [kn [kn' [uc [m [lb [targs [Hr [Ef [Hs [Ec [Hne' Hm]]]]]]]]]]]].
  + apply: o_red (sred_mkApps_f _ _ _ args Hr) _; rw -mkApps_app /=.
    apply: o_app Hh _; first by case: (targs) Hne'.
    exact: Forall2_app.
  + subst f'; apply: o_red (sred_mkApps_f _ _ _ args Hr) _; rw -mkApps_app /=.
    have [Hl Hm'] := margs_app _ _ _ _ _ Hm Ha.
    apply: o_mask Hs Ec _ Hl Hm'; first by case: (targs) Hne'.
- have -> : mkLapp f (la :: las) = Lapp f (la :: las).
    by case: f Hna {Hf} => // f' a' H; case: (H f' a').
  exact: o_app.
Qed.

Lemma sval_term_inst σ t c : sval_term Σ t c -> sval_term Σ (inst σ t) c.
Proof.
elim/sconst_ind_all: c t => [tag|tag cs IH|i] t H; inversion H; subst; last exact: sv_uint.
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

Lemma otr_Lind_inst σ t ind u : otr Σ t (Lind ind u) -> otr Σ (inst σ t) (Lind ind u).
Proof. by move/otr_Lind_inv => Hr; apply: o_red (sred_inst _ σ _ _ Hr) _; apply: o_ind. Qed.

Lemma otr_Lconst_inst σ t kn u : otr Σ t (Lconst kn u) -> otr Σ (inst σ t) (Lconst kn u).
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
  (forall kn u, f = Lconst kn u -> f' = Lconst kn u) -> g (Lint 0) = Lint 0 ->
  otr Σ (inst σ t) (mkLapp f' (map g args)).
Proof.
case/otr_Lapp_inv_gen => [[h [targs [Hr [Hne [Hh Ha]]]]]|
  [kn [kn' [u [m [lb [targs [Hr [Ef [Hs [Ec [Hne [Hlen Hm]]]]]]]]]]]]] Hf Hg Hc Hd.
- apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps.
  by apply: otr_mkLapp; [apply: Hf | apply: Forall2_map_Forall Ha Hg].
- apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps (Hc _ _ Ef) /=.
  have Hne' : map g args <> [].
    by case: (args) Hlen; case: (targs) Hne => //= ? ? ? [].
  have -> : mkLapp (Lconst kn' u) (map g args) = Lapp (Lconst kn' u) (map g args).
    by case: (map g args) Hne'.
  apply: o_mask (sred_inst _ σ _ _ Hs) Ec _ _ _ => //.
  + by case: (targs) Hne.
  + by rw !length_map.
  + move=> i a l; rw !nth_error_map.
    case Ea: (nth_error targs i) => [a0|] //= [<-].
    case El: (nth_error args i) => [l0|] //= [<-].
    case: (Hm i a0 l0 Ea El) => [Ho|[Hk ->]]; last by right.
    left; move/Forall_forall: Hg; apply => //; exact: nth_error_In El.
Qed.

Lemma otr_Luint_inst σ t i : otr Σ t (Luint i) -> otr Σ (inst σ t) (Luint i).
Proof. by move/otr_Luint_inv => Hr; apply: o_red (sred_inst _ σ _ _ Hr) _; exact: o_uint. Qed.

Lemma otr_Lprim_inst σ t kn op args g :
  otr Σ t (Lprim kn op args) ->
  Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) (g a)) args ->
  otr Σ (inst σ t) (Lprim kn op (map g args)).
Proof.
move/otr_Lprim_inv => [targs [Hr [Hop [Hl Hargs]]]] Hg.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps /=.
apply: o_prim Hop _ _; first by rw length_map.
exact: Forall2_map_Forall Hargs Hg.
Qed.

Lemma otr_Lparray_inv t ls ld : otr Σ t (Lparray ls ld) ->
  exists u ty d l, sred Σ t (arr_lit u ty d l) /\ #|l| <= max_length_nat /\
    Forall2 (otr Σ) l ls /\ otr Σ d ld.
Proof.
move=> H; remember (Lparray ls ld) as l0 eqn:E; induction H; try discriminate.
- have [u [ty [d [l1 [Hr Hrest]]]]] := IHotr E.
  by exists u, ty, d, l1; split => //; apply: sred_trans H Hr.
- case: E => ? ?; subst; exists u, ty, d, l; by split => //; exact: sred_refl.
Qed.

Lemma otr_Lcamlprim_inv t kn u op ls : otr Σ t (Lcamlprim kn u op ls) ->
  exists args, sred Σ t (mkApps (tConst kn (Instance.of_level_instance u)) args) /\
    pt_arr_op kn = Some op /\ #|args| = S (arr_nargs op) /\ Forall2 (otr Σ) args ls.
Proof.
move=> H; remember (Lcamlprim kn u op ls) as l eqn:E; induction H; try discriminate.
- have [args [Hr Hrest]] := IHotr E.
  by exists args; split => //; apply: sred_trans H Hr.
- case: E => ? ? ? ?; subst; exists args; by split => //; exact: sred_refl.
Qed.

Lemma otr_Lparray_inst σ t args def g gd :
  otr Σ t (Lparray args def) ->
  Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) (g a)) args ->
  (forall T, otr Σ T def -> otr Σ (inst σ T) gd) ->
  otr Σ (inst σ t) (Lparray (map g args) gd).
Proof.
move/otr_Lparray_inv => [u [ty [d [l [Hr [Hlen [Hl Hd]]]]]]] Hg Hgd.
apply: o_red (sred_inst _ σ _ _ Hr) _.
apply: (o_parray Σ u (inst σ ty) (inst σ d) (map (inst σ) l)); first by rw length_map.
  exact: Forall2_map_Forall Hl Hg.
exact: Hgd.
Qed.

Lemma otr_Lcamlprim_inst σ t kn u op args g :
  otr Σ t (Lcamlprim kn u op args) ->
  Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) (g a)) args ->
  otr Σ (inst σ t) (Lcamlprim kn u op (map g args)).
Proof.
move/otr_Lcamlprim_inv => [targs [Hr [Hop [Hl Hargs]]]] Hg.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps /=.
apply: o_camlprim Hop _ _; first by rw length_map.
exact: Forall2_map_Forall Hargs Hg.
Qed.

Lemma otr_Lmakeblock_inst σ t tag args g :
  otr Σ t (Lmakeblock tag args) ->
  Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) (g a)) args ->
  otr Σ (inst σ t) (Lmakeblock tag (map g args)).
Proof.
move/otr_Lmakeblock_inv => [ind [c [u [pars [targs [mib [oib [cdecl [Hr [Hi [Hp [Ha [Hpos Hargs]]]]]]]]]]]]] Hg.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps map_app /=.
apply: o_block Hi _ _ _ _; rw ?length_map //.
exact: Forall2_map_Forall Hargs Hg.
Qed.

(** The code of the body of a cofixpoint ([cofix_body_code]) is code for
    the eta-expansion of the body along its type. *)
Lemma otr_eta_prod T t ns x :
  #|ns| = prod_arity T -> otr Σ (mkApps (lift0 #|ns| t) (rels #|ns|)) x ->
  otr Σ (eta_prod T t) (mkLlam ns x).
Proof.
case: ns => [|na ns] Hn Hx.
- by rw eta_prod_0 //; move: Hx; rw /= lift0_id.
- apply: otr_mkLlam; apply: o_lam; first by rw /=; lia.
  + by rw Hn; apply: lam_like_eta_prod.
  + by apply: o_red (sred_eta_prod _ T t _ _) Hx; rw Hn.
Qed.

Lemma cofix_body_code_eta T d l :
  prod_arity T = prod_arity (dtype d) -> cofix_body_code (otr Σ) d l ->
  otr Σ (eta_prod T (dbody d)) l.
Proof. by move=> HT [ns [x [-> [Hn Hx]]]]; apply: otr_eta_prod Hx; rw HT. Qed.

(** What evaluation reads: under the binders of the code of the body, at
    least as many as the type has products, code for the body applied to
    their variables. *)
Lemma cofix_body_code_decompose d l ids b :
  cofix_body_code (otr Σ) d l -> decompose_Llam l = (ids, b) ->
  prod_arity (dtype d) <= #|ids| /\ otr Σ (mkApps (lift0 #|ids| (dbody d)) (rels #|ids|)) b.
Proof.
move=> [ns [x [-> [<- Hx]]]].
case: ns Hx => [|na ns] Hx.
- move=> E; split; first by rw /=; lia.
  by move: Hx; rw /= lift0_id => Hx; apply: otr_decompose_inv Hx E.
- case: (Llam_dec x) => [[ns2 [b2 E]]|Hnl].
  + subst x => -[Ei <-].
    have El : #|ids| = #|na :: ns| + #|ns2| by rw -Ei /= length_app.
    have [Hn2 H2] := otr_Llam_inv _ _ _ _ Hx.
    split; first by rw El; lia.
    have E := mkApps_lift_rels_add (dbody d) #|na :: ns| (#|na :: ns| + #|ns2|) ltac:(lia).
    rw (_ : #|na :: ns| + #|ns2| - #|na :: ns| = #|ns2|) in E; first lia.
    by rw El -E.
  + by rw mkLlam_nonlam // => -[<- <-].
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
  have := mkApps_lift_rels_add B (#|ns| - 0) (#|ns| - 0 + #|ns2|) ltac:(lia).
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
move/otr_Llet_inv => [t1 [a [u [Hr [Hsp [Ha Hb]]]]]].
exists a, u; split => //; split => //; split.
- move=> As; apply: sred_mkApps_f.
  exact: sred_trans (sred_inst _ σ _ _ Hr) (let_split_sred _ _ _ _ _ Hsp).
- move=> As na' d' b' Hd Hb'.
  apply: o_red (sred_mkApps_f _ _ _ As (sred_inst _ σ _ _ Hr)) _.
  exact: o_let (let_split_app _ _ _ As (let_split_inst σ _ _ _ Hsp)) Hd Hb'.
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
apply: Forall2_map_Forall Hd _; apply: (Forall_impl Hg) => -[r ty bd] /= [Ht Hb] d [Er [HT HB]].
by split => //; split; [apply: Ht | rw inst_up Hl; apply: Hb].
Qed.

Lemma otr_Lproj_inst σ t p c (g : lambda -> lambda) :
  otr Σ t (Lproj p c) -> (forall T, otr Σ T c -> otr Σ (inst σ T) (g c)) ->
  otr Σ (inst σ t) (Lproj p (g c)).
Proof.
move/otr_Lproj_inv => [tc [Hr Hc]] Hg.
by apply: o_red (sred_inst _ σ _ _ Hr) _; rw /=; apply: o_proj; apply: Hg.
Qed.

Lemma cofix_rarg_ok_inst σ1 σ2 d :
  cofix_rarg_ok d -> cofix_rarg_ok (map_def (inst σ1) (inst σ2) d).
Proof.
by rw /cofix_rarg_ok /= => /andP [Hp Hr]; rw prod_ind_inst // prod_arity_inst.
Qed.

(** The cofixpoints of a block: the code of a body is an abstraction
    [mkLlam ns x] ([cofix_body_code]), as the return type of a match
    ([otr_Lcase_inst]). *)
Lemma otr_Lcofix_inst σ t i defs (gt gb : lambda -> lambda) :
  otr Σ t (Lcofix i defs) ->
  Forall (fun d => (forall T, otr Σ T d.1 -> otr Σ (inst σ T) (gt d.1)) /\
                   (forall ns x T, d.2 = mkLlam ns x -> otr Σ T x ->
                      exists x', gb d.2 = mkLlam ns x' /\
                        otr Σ (inst (⇑^#|ns| (⇑^#|defs| σ)) T) x')) defs ->
  otr Σ (inst σ t) (Lcofix i (map (fun '(ty, bd) => (gt ty, gb bd)) defs)).
Proof.
move/otr_Lcofix_inv => [mfix [Hr Hd]] Hg.
have Hl : #|mfix| = #|defs| := Forall2_length Hd.
apply: o_red (sred_inst _ σ _ _ Hr) _; rw /=; apply: o_cofix.
apply: Forall2_map_Forall Hd _; apply: (Forall_impl Hg) => -[ty bd] /= [Ht Hb] d
  [HT [[ns [x [E [Hn HB]]]] Hok]].
split; first exact: Ht.
split; last exact: cofix_rarg_ok_inst.
have [x' [E' Hx']] := Hb _ _ _ E HB.
exists ns, x'; split => //; split.
  by move/andP: Hok => [Hp _]; rw /= prod_arity_inst.
by rw /= inst_up Hl mkApps_lift_inst.
Qed.

Lemma otr_Lcofix_inst_id σ t i defs :
  otr Σ t (Lcofix i defs) ->
  Forall (fun d => (forall T, otr Σ T d.1 -> otr Σ (inst σ T) d.1) /\
                   (forall ns x T, d.2 = mkLlam ns x -> otr Σ T x ->
                      otr Σ (inst (⇑^#|ns| (⇑^#|defs| σ)) T) x)) defs ->
  otr Σ (inst σ t) (Lcofix i defs).
Proof.
move=> H Hg; have := otr_Lcofix_inst σ t i defs id id H.
have E : map (fun '(ty, bd) => (id ty, id bd)) defs = defs.
  by elim: (defs) => //= -[ty bd] l ->.
rw E; apply; apply: (Forall_impl Hg) => d [Ht Hb]; split => // ns x T Ed HT.
by exists x; split => //; apply: Hb HT.
Qed.

Lemma otr_Lfix_inst_id σ t i defs :
  otr Σ t (Lfix i defs) ->
  Forall (fun d => (forall T, otr Σ T (lf_type d) -> otr Σ (inst σ T) (lf_type d)) /\
                   (forall T, otr Σ T (lf_body d) -> otr Σ (inst (⇑^#|defs| σ) T) (lf_body d))) defs ->
  otr Σ (inst σ t) (Lfix i defs).
Proof.
move=> H Hg; have := otr_Lfix_inst σ t i defs id id H Hg.
have E : map (fun '(mk_lfixdef r ty bd) => mk_lfixdef r (id ty) (id bd)) defs = defs.
  by elim: (defs) => //= -[r ty bd] l ->.
by rw E.
Qed.

(** ** Code for the instance by a substitution of the unused variables

    Generalises [otr_inst_closed] from the variables above a bound to any
    set [P] of variables containing those that occur in the code: code
    for [t] is code for [inst σ t] when [σ] is the identity on [P]. Used
    for genlambda's erasure of unused parameters: a parameter that does
    not occur in the body may be instantiated by anything. *)
Definition shiftP (n : nat) (P : nat -> Prop) (i : nat) : Prop := i < n \/ P (i - n).

Definition occ (P : nat -> Prop) (l : lambda) : Prop := forall i, occurs i l -> P i.

Definition idp (P : nat -> Prop) (σ : nat -> term) : Prop :=
  forall m i, shiftP m P i -> (⇑^m σ) i = tRel i.

Lemma idp_up n P σ : idp P σ -> idp (shiftP n P) (⇑^n σ).
Proof.
move=> H m i Hi; rw -Upn_Upn; apply: H.
case: Hi => [Hi|[Hi|Hi]]; [left; lia|left; lia|right].
by rw (_ : i - (m + n) = i - m - n) //; lia.
Qed.

Lemma occ_Llam P ids b : occ P (Llam ids b) -> occ (shiftP #|ids| P) b.
Proof.
move=> H i Hi; rw /shiftP; case: (Nat.ltb_spec i #|ids|) => Hn; [by left|right].
by apply: H; rw /= (_ : #|ids| + (i - #|ids|) = i) //; lia.
Qed.

Lemma occurs_mkLlam k ns lt : occurs k (mkLlam ns lt) = occurs (#|ns| + k) lt.
Proof.
case: ns => [|na ns] //=; case: lt => //= ns' b; rw length_app /=.
by rw (_ : #|ns| + #|ns'| + k = #|ns'| + S (#|ns| + k) - 1); [lia|rw -Nat.add_succ_r; f_equal; lia].
Qed.

Lemma occ_mkLlam P ns lt : occ P (mkLlam ns lt) -> occ (shiftP #|ns| P) lt.
Proof.
move=> H i Hi; rw /shiftP; case: (Nat.ltb_spec i #|ns|) => Hn; [by left|right].
by apply: H; rw occurs_mkLlam (_ : #|ns| + (i - #|ns|) = i) //; lia.
Qed.

Lemma occ_list P (l : list lambda) :
  (forall i, existsb (occurs i) l -> P i) -> Forall (occ P) l.
Proof.
move=> H; apply/Forall_forall => a Ha i Hi; apply: H.
by apply/existsb_exists; exists a.
Qed.

(** Code in which only variables of [P] occur is code for the instance of
    its term by any substitution that is the identity on [P]. *)
(** The new cases of [otr_inst_occ]. *)
Lemma otr_inst_occ_parray args def :
  Forall (fun a => forall P σ t, idp P σ -> occ P a -> otr Σ t a -> otr Σ (inst σ t) a) args ->
  (forall P σ t, idp P σ -> occ P def -> otr Σ t def -> otr Σ (inst σ t) def) ->
  forall P σ t, idp P σ -> occ P (Lparray args def) -> otr Σ t (Lparray args def) ->
  otr Σ (inst σ t) (Lparray args def).
Proof.
move=> IHa IHd P σ t Hσ Ho H; rw -(map_id args); apply: otr_Lparray_inst H _ _.
  have Hoa : Forall (occ P) args by apply: occ_list => i Hi; apply: Ho; rw /= Hi.
  by apply: (Forall_and_impl _ _ _ _ IHa Hoa) => a Ha' Hc T HT; exact: Ha' P σ T Hσ Hc HT.
have Hod : occ P def by move=> i Hi; apply: Ho; rw /= Hi orbT.
by move=> T HT; exact: IHd P σ T Hσ Hod HT.
Qed.

Lemma otr_inst_occ_camlprim kn u op args :
  Forall (fun a => forall P σ t, idp P σ -> occ P a -> otr Σ t a -> otr Σ (inst σ t) a) args ->
  forall P σ t, idp P σ -> occ P (Lcamlprim kn u op args) -> otr Σ t (Lcamlprim kn u op args) ->
  otr Σ (inst σ t) (Lcamlprim kn u op args).
Proof.
move=> IHa P σ t Hσ Ho H; rw -(map_id args); apply: otr_Lcamlprim_inst H _.
have Hoa : Forall (occ P) args by apply: occ_list => i Hi; apply: Ho.
by apply: (Forall_and_impl _ _ _ _ IHa Hoa) => a Ha' Hc T HT; exact: Ha' P σ T Hσ Hc HT.
Qed.

Lemma otr_inst_occ l : forall P σ t, idp P σ -> occ P l -> otr Σ t l -> otr Σ (inst σ t) l.
Proof.
elim/lambda_ind_otr: l.
- move=> n P σ t Hσ Ho H; apply: otr_Lrel_inst H _.
  have Hn : shiftP 0 P n by right; rw Nat.sub_0_r; apply: Ho; rw /= Nat.eqb_refl.
  by have := Hσ 0 n Hn; rw (Upn_0 σ n) => ->; apply: o_rel.
- move=> ns b IH P σ t Hσ Ho H; apply: otr_Llam_inst H _ => T HT.
  exact: (IH _ _ T (idp_up _ _ _ Hσ) (occ_Llam _ _ _ Ho)) HT.
- move=> f args IHf IHa P σ t Hσ Ho.
  have Hoa : Forall (occ P) args by apply: occ_list => i Hi; apply: Ho; rw /= Hi orbT.
  have IHa' : Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) a) args.
    by apply: (Forall_and_impl _ _ _ _ IHa Hoa) => a Ha' Hc T HT; exact: Ha' P σ T Hσ Hc HT.
  case/otr_Lapp_inv_gen => [[h [targs [Hr [Hne [Hh Hargs]]]]]|
    [kn [kn' [uc [m [lb [targs [Hr [Ef [Hs [Ec [Hne [Hlen Hm]]]]]]]]]]]]].
  + apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps.
    apply: o_app; [by move=> E; apply: Hne; case: (targs) E | |].
      have Hof : occ P f by move=> i Hi; apply: Ho; rw /= Hi.
      exact: IHf P σ h Hσ Hof Hh.
    rw -(map_id args); apply: Forall2_map_Forall Hargs _; exact: IHa'.
  + subst f; apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps /=.
    apply: o_mask (sred_inst _ σ _ _ Hs) Ec _ _ _.
    * by case: (targs) Hne.
    * by rw length_map.
    * move=> i a l; rw nth_error_map.
      case Ea: (nth_error targs i) => [a0|] //= [<-] El.
      case: (Hm i a0 l Ea El) => [Hol|Hd]; last by right.
      left; move/Forall_forall: IHa'; apply => //; exact: nth_error_In El.
- by move=> tag P σ t _ _; apply: otr_Lint_inst.
- move=> tag args IHa P σ t Hσ Ho H.
  rw -(map_id args); apply: otr_Lmakeblock_inst H _.
  have Hoa : Forall (occ P) args by apply: occ_list => i Hi; apply: Ho.
  by apply: (Forall_and_impl _ _ _ _ IHa Hoa) => a Ha' Hc T HT; exact: Ha' P σ T Hσ Hc HT.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs P σ t Hσ Ho H.
  have Hpt : occ P pt by move=> i Hi; apply: Ho; rw /= Hi.
  have Hsc : occ P sc by move=> i Hi; apply: Ho; rw /= Hi orbT.
  have Hcs : Forall (occ P) cs by apply: occ_list => i Hi; apply: Ho; rw /= Hi !orbT.
  have Hbs : Forall (fun '(ids, b) => occ (shiftP #|ids| P) b) bs.
    apply/Forall_forall => -[ids b] Hin j Hj; rw /shiftP.
    case: (Nat.ltb_spec j #|ids|) => Hn; [by left|right]; apply: Ho; rw /=; apply/orP; right.
    apply/existsb_exists; exists (ids, b); split => //.
    by rw (_ : #|ids| + (j - #|ids|) = j) //; lia.
  have E : Lcase ci pt sc (mk_lam_branches cs bs) =
           Lcase ci pt sc (mk_lam_branches (map ((fun _ x => x) 0) cs)
             (map (fun '(ids, b) => (ids, (fun _ x => x) #|ids| b)) bs)).
    rw map_id; do 3 f_equal; rw -{1}(map_id bs); apply: map_ext => -[ids b] //.
  rw E; apply: (otr_Lcase_inst _ _ _ _ _ _ _ _ _ (fun _ x => x) H).
  + move=> ns lt T Ept HT; exists lt; split => //.
    apply: (IHpt _ _ Ept _ _ T (idp_up _ _ _ Hσ)) HT.
    by apply: occ_mkLlam; rw -Ept.
  + by move=> T HT; exact: IHsc P σ T Hσ Hsc HT.
  + by apply: (Forall_and_impl _ _ _ _ IHcs Hcs) => a Ha' Hc T HT; exact: Ha' P σ T Hσ Hc HT.
  + apply: (Forall_and_impl _ _ _ _ IHbs Hbs) => -[ids b] /= Ha' Hc T HT.
    exact: (Ha' _ _ T (idp_up _ _ _ Hσ)) Hc HT.
- by move=> so P σ t _ _; apply: otr_Lsort_inst.
- by move=> ind u P σ t _ _; apply: otr_Lind_inst.
- move=> d c IHd IHc IHb P σ t Hσ Ho
    /otr_Lprod_inv_body [na [A [B [ns [b [Hr [HA [Ec [Hn [HBl HB]]]]]]]]]]; subst c.
  apply: o_red (sred_inst _ σ _ _ Hr) _; rw /=.
  have Hod : occ P d by move=> i Hi; apply: Ho; rw /= Hi.
  apply: o_prod => //; first exact: IHd P σ A Hσ Hod HA.
    exact: lam_like_inst.
  have Hob : occ (shiftP #|ns| P) b.
    by apply: occ_Llam => i Hi; apply: Ho; apply/orP; right.
  have := IHb _ _ erefl _ _ _ (idp_up _ _ _ Hσ) Hob HB.
  have E : inst (⇑^#|ns| σ) (mkApps (lift0 (#|ns| - 1) B) (rels (#|ns| - 1))) =
           mkApps (lift0 (#|ns| - 1) (inst (up 1 σ) B)) (rels (#|ns| - 1)).
    rw mkApps_lift_inst; apply: inst_ext => i.
    rw (Upn_ext (#|ns| - 1) _ _ (@up_Upn 1 σ) i) -Upn_Upn.
    by rw (_ : #|ns| - 1 + 1 = #|ns|) //; lia.
  by rw E.
- move=> na d b IHd IHb P σ t Hσ Ho H.
  have [a [u [Ha [Hu [_ Hlet]]]]] := otr_Llet_dec σ _ _ _ _ H.
  have Hod : occ P d by move=> i Hi; apply: Ho; rw /= Hi.
  apply: (Hlet []); first exact: IHd P σ a Hσ Hod Ha.
  rw /= -inst_Upn1; apply: (IHb _ _ u (idp_up 1 _ _ Hσ)) Hu.
  move=> i Hi; rw /shiftP; case: (Nat.ltb_spec i 1) => Hn; [by left|right].
  by apply: Ho; rw /= (_ : S (i - 1) = i) ?Hi ?orbT //; lia.
- by move=> c P σ t _ _; apply: otr_Lval_inst.
- move=> init defs IH P σ t Hσ Ho H.
  apply: otr_Lfix_inst_id H _.
  have Hod : Forall (fun d => occ P (lf_type d) /\ occ (shiftP #|defs| P) (lf_body d)) defs.
    apply/Forall_forall => d Hd; split => j Hj.
      by apply: Ho; rw /=; apply/existsb_exists; exists d; rw Hj.
    rw /shiftP; case: (Nat.ltb_spec j #|defs|) => Hn; [by left|right].
    apply: Ho; rw /=; apply/existsb_exists; exists d; split => //.
    by rw (_ : #|defs| + (j - #|defs|) = j) ?Hj ?orbT //; lia.
  apply: (Forall_and_impl _ _ _ _ IH Hod) => -[r ty bd] /= [Ht Hb] [Hot Hob].
  split => T HT; first exact: Ht P σ T Hσ Hot HT.
  exact: (Hb _ _ T (idp_up _ _ _ Hσ)) Hob HT.
- move=> p c IHc P σ t Hσ Ho H.
  exact: (otr_Lproj_inst σ t p c id H (fun T HT => IHc P σ T Hσ Ho HT)).
- move=> init defs IH P σ t Hσ Ho H.
  apply: otr_Lcofix_inst_id H _.
  have Hod : Forall (fun d => occ P d.1 /\ occ (shiftP #|defs| P) d.2) defs.
    apply/Forall_forall => -[ty bd] Hd; split => j Hj.
      by apply: Ho; rw /=; apply/existsb_exists; exists (ty, bd); rw Hj.
    rw /shiftP; case: (Nat.ltb_spec j #|defs|) => Hn; [by left|right].
    apply: Ho; rw /=; apply/existsb_exists; exists (ty, bd); split => //.
    by rw (_ : #|defs| + (j - #|defs|) = j) ?Hj ?orbT //; lia.
  apply: (Forall_and_impl _ _ _ _ IH Hod) => -[ty bd] /= [Ht Hb] [Hot Hob].
  split => [T HT|ns x T E HT]; first exact: Ht P σ T Hσ Hot HT.
  rw E in Hob.
  exact: (Hb _ _ E _ _ T (idp_up _ _ _ (idp_up _ _ _ Hσ)) (occ_mkLlam _ _ _ Hob) HT).
- by move=> kn u P σ t _ _; apply: otr_Lconst_inst.
- by move=> i P σ t _ _; apply: otr_Luint_inst.
- move=> kn op args IHa P σ t Hσ Ho H.
  rw -(map_id args); apply: otr_Lprim_inst H _.
  have Hoa : Forall (occ P) args by apply: occ_list => i Hi; apply: Ho.
  by apply: (Forall_and_impl _ _ _ _ IHa Hoa) => a Ha' Hc T HT; exact: Ha' P σ T Hσ Hc HT.
- by move=> args def IHa IHd; exact: otr_inst_occ_parray.
- by move=> kn u op args IHa; exact: otr_inst_occ_camlprim.
Qed.

End Passes.

End PrimTable.
