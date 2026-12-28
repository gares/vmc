(** * L1: soundness of the table of compiled bodies ([ccode], Ctable.v)

    In a well-formed environment [Σ]:
    - [ccode_alias_ok]: an alias unfolds, by delta reduction, to the
      constant it names, with any instance of the size of its universe
      context ([alias_ok], OptimizeCorrect.v); the size is also the one of
      the constant named, since the body of the alias is typed
      ([alias_body_size]);
    - [ccode_soundness]: the code of a compiled body is code ([otr]) for the
      body of its constant, which the empty universe instance leaves
      unchanged when it is monomorphic; a universe-polymorphic body
      ([BCdefined_poly nu]) has [nu] universe variables
      ([ccode_poly_soundness]; [ccode_sound], Denote.v);
    - [ccode_consts]: a compiled body names only constants that evaluate
      ([consts_ok], Ctable.v), as does the code the VM runs for any term
      ([vm_lambda_consts]: [get_alias] returns such names, and the
      optimisation passes introduce no constant).
    Both follow the construction of the table, from the oldest declaration
    to the newest: a body is translated with the table of the older
    constants, which by induction already has these properties; names are
    fresh ([wf Σ]), so a constant of an older part of the environment is
    the constant [lookup_env] finds in [Σ]. *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect PCUICReduction PCUICTyping
  PCUICSize PCUICUnivSubst PCUICInversion PCUICWeakeningEnvTyp.
From VMC.Lambda  Require Import Syntax Translate Optimize Ctable Otr LiftL Denote OtrInst OptimizeCorrect.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.
From VMC.Spec Require Import PrimOps PrimRed.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From VMC.Util Require Import PcuicUniv.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** Fresh names, as a proposition. *)
Inductive fresh_decls : global_declarations -> Prop :=
| fd_nil : fresh_decls []
| fd_cons kn d g : fresh_decls g -> Forall (fun g0 => g0.1 <> kn) g -> fresh_decls ((kn, d) :: g).

Lemma wf_fresh_decls {cf : checker_flags} (Σ : global_env) : wf Σ -> fresh_decls (declarations Σ).
Proof.
move=> [_ H]; elim: H => [|g kn d _ IH Hd]; first exact: fd_nil.
apply: fd_cons IH _; exact: kn_fresh Hd.
Qed.

Lemma fresh_decls_app pre rest : fresh_decls (pre ++ rest) -> fresh_decls rest.
Proof. by elim: pre => //= -[kn d] pre IH H; inversion H; subst; apply: IH. Qed.

Lemma lookup_global_fresh l k d :
  lookup_global l k = Some d -> Forall (fun g0 => g0.1 <> k) l -> False.
Proof.
elim: l => [|[kn d0] l IH] //= + /Forall_cons_iff [/= Hne Hl].
case: (eqb_spec k kn) => [E|_]; first by subst; case: Hne.
by move=> /IH; apply.
Qed.

Lemma lookup_global_cons_eq kn d l : lookup_global ((kn, d) :: l) kn = Some d.
Proof. by cbn [lookup_global fst]; case: (eqb_spec kn kn). Qed.

(** A name declared in [rest] is not declared in [pre]. *)
Lemma fresh_decls_notin pre rest k d :
  fresh_decls (pre ++ rest) -> lookup_global rest k = Some d ->
  forall d', ~ In (k, d') pre.
Proof.
elim: pre => [|[kn d0] pre IH] H Hl d' //=.
move: H => /= H; inversion H as [|? ? ? Hf' Hfr]; subst.
move=> [E|Hin].
- case: E => ? ?; subst kn d0.
  move: Hfr => /Forall_app [_ Hr].
  exact: (lookup_global_fresh _ _ _ Hl Hr).
- exact: IH Hf' Hl d' Hin.
Qed.

Lemma lookup_global_app_notin pre rest k :
  (forall d', ~ In (k, d') pre) -> lookup_global (pre ++ rest) k = lookup_global rest k.
Proof.
elim: pre => [|[kn d0] pre IH] H //=.
case: (eqb_spec k kn) => [E|_]; last by apply: IH => d' Hin; apply: (H d'); right.
by subst kn; case: (H d0); left.
Qed.

(** [ccode_decls] finds what [lookup_global] finds. *)
Lemma ccode_decls_lookup Σ decls k bc :
  ccode_decls Σ decls k = Some bc ->
  exists pre cb rest, decls = pre ++ (k, ConstantDecl cb) :: rest /\
    lookup_global decls k = Some (ConstantDecl cb) /\
    bc = compile_constant_body Σ (ccode_decls Σ rest) cb.
Proof.
elim: decls => [|[kn [cb|mib]] decls IH] //=.
- case: (eqb_spec k kn) => [->|Hne].
  + by move=> [<-]; exists [], cb, decls.
  + move=> /IH [pre [cb' [rest [-> [Hl ->]]]]].
    by exists ((kn, ConstantDecl cb) :: pre), cb', rest.
- case: (eqb_spec k kn) => // Hne.
  move=> /IH [pre [cb' [rest [-> [Hl ->]]]]].
  by exists ((kn, InductiveDecl mib) :: pre), cb', rest.
Qed.

(** An entry of the table of an older part of the environment is an
    entry of the table of the whole. *)
Lemma ccode_decls_app Σ pre rest k bc :
  fresh_decls (pre ++ rest) -> ccode_decls Σ rest k = Some bc ->
  ccode_decls Σ (pre ++ rest) k = Some bc.
Proof.
move=> Hf E; have [pre' [cb [rest' [Er [Hl _]]]]] := ccode_decls_lookup _ _ _ _ E.
have Hn := fresh_decls_notin _ _ _ _ Hf Hl.
elim: pre Hf Hn => [|[kn d] pre IH] Hf Hn //=.
have Hk : k <> kn by move=> Ek; subst kn; apply: (Hn d); left.
move: Hf => /= Hf; inversion Hf as [|? ? ? Hf' _]; subst.
have IH' := IH Hf' (fun d' Hin => Hn d' (or_intror Hin)).
by case: d {Hf Hn} => [cb'|mib] /=; case: (eqb_spec k kn) => [/Hk []|_].
Qed.

Section Sound.
Context {cf : checker_flags} (Σ : global_env) (wfΣ : wf Σ).

Let Hfresh := wf_fresh_decls Σ wfΣ.

Lemma declared_const_inst_size kn cb : declared_constant Σ kn cb ->
  const_inst_size Σ kn = Some #|abstract_instance (cst_universes cb)|.
Proof.
move=> Hd; have := declared_constant_to_gen (wfΣ := wfΣ) Hd.
by rw /const_inst_size /declared_constant_gen => ->.
Qed.

(** The body of an alias is typed: the constant it names has a universe
    context of the size of the identity instance. *)
Lemma alias_body_size kn cb k1 : declared_constant Σ kn cb ->
  cst_body cb = Some (tConst k1 (Instance.of_level_instance (abstract_instance (cst_universes cb)))) ->
  const_inst_size Σ k1 = Some #|abstract_instance (cst_universes cb)|.
Proof.
move=> Hd Eb; have := on_declared_constant wfΣ Hd; rw /on_constant_decl Eb /= => H.
have /= Ht := H.1.
have [decl' [_ [Hd' [Hc _]]]] := @inversion_Const _ (Σ, cst_universes cb) wfΣ _ _ _ _ Ht.
have := consistent_instance_length Hc.
rw /Instance.of_level_instance length_map => ->.
exact: declared_const_inst_size.
Qed.

(** The body of a constant is typed: its instances have the size of their
    universe context. *)
Lemma body_insts_ok kn cb b : declared_constant Σ kn cb -> cst_body cb = Some b -> insts_ok Σ b.
Proof.
move=> Hd Eb; have := on_declared_constant wfΣ Hd; rw /on_constant_decl Eb /= => H.
exact: (typing_insts_ok (Σ, cst_universes cb) wfΣ _ _ _ H.1).
Qed.

(** The invariant, for every older part [rest] of the environment. *)
Lemma ccode_inv pre rest : declarations Σ = pre ++ rest ->
  alias_ok Σ (ccode_decls Σ rest) /\
  (forall k m lb, ccode_decls Σ rest k = Some (BCdefined m lb) ->
     exists decl b, declared_constant Σ k decl /\ cst_body decl = Some b /\
       subst_instance [] b = b /\ otr Σ b lb) /\
  (forall k nu m lb, ccode_decls Σ rest k = Some (BCdefined_poly nu m lb) ->
     exists decl b names cstrs, declared_constant Σ k decl /\ cst_body decl = Some b /\
       cst_universes decl = Polymorphic_ctx (names, cstrs) /\ #|names| = nu /\ otr Σ b lb).
Proof.
elim: rest pre => [|[kn d] rest IH] pre Edecl; first by split.
have Hf : fresh_decls (pre ++ (kn, d) :: rest) by rw -Edecl.
have [IHa [IHd IHp]] := IH (pre ++ [(kn, d)]) ltac:(by rw Edecl -app_assoc).
(* the constant [kn] is the one [Σ] declares *)
have Hdecl : forall cb, d = ConstantDecl cb -> declared_constant Σ kn cb.
  move=> cb Ed; rw /declared_constant Edecl -Ed.
  by apply/in_or_app; right; left.
(* the table of the older constants is part of the whole one *)
have Hsub : forall k bc, ccode_decls Σ rest k = Some bc -> ccode Σ k = Some bc.
  move=> k bc E; rw /ccode Edecl; apply: ccode_decls_app => //.
  have [pre' [cb' [rest' [_ [Hl _]]]]] := ccode_decls_lookup _ _ _ _ E.
  have Hk : k <> kn.
    move=> Ek; subst k.
    have := fresh_decls_app _ _ Hf => Hf'; inversion Hf' as [|? ? ? _ Hfr]; subst.
    exact: lookup_global_fresh Hl Hfr.
  by case: d {Hdecl Hf Edecl} => [cb|mib] /=; case: (eqb_spec k kn) => [/Hk []|_].
split; [|split].
- move=> k k'; case: d Hdecl Hsub {Edecl Hf} => [cb|mib] Hdecl Hsub /=;
    case: (eqb_spec k kn) => [->|_]; try exact: IHa; last by [].
  move=> [/compile_constant_body_alias [k1 [Eb ->]]] u Hu; have Hd := Hdecl cb erefl.
  rw (declared_const_inst_size _ _ Hd) in Hu; case: Hu => Hu.
  have Hs : sred Σ (tConst kn u) (tConst k1 u).
    move=> Γ τ; constructor; apply: red1_red.
    have := @red_delta Σ Γ _ _ _ Hd u Eb.
    have -> : subst_instance u (tConst k1 (Instance.of_level_instance (abstract_instance (cst_universes cb)))) =
              tConst k1 u by rw -{2}(subst_instance_abstract u (cst_universes cb)).
    by [].
  have Hk1 : const_inst_size Σ k1 = Some #|u| by rw -Hu; exact: alias_body_size Hd Eb.
  case E1: (ccode_decls Σ rest k1) => [[m lb|k2||nu m lb]|] //.
  have [Hs' Hk2] := IHa _ _ E1 u Hk1.
  by split => //; exact: sred_trans Hs Hs'.
- move=> k m lb; case: d Hdecl Hsub {Edecl Hf} => [cb|mib] Hdecl Hsub /=;
    case: (eqb_spec k kn) => [->|_]; try exact: IHd; last by [].
  move=> [/compile_constant_body_defined [b [_ [Eb [Hcl [Ev _]]]]]].
  have Hd := Hdecl cb erefl.
  exists cb, b; do 2 split => //; split; first exact: closedu_subst_instance.
  exact: (vm_lambda_otr _ _ IHa (fun k m lb => masked_code_sub _ _ k m lb Hsub) _ _
    (body_insts_ok _ _ _ Hd Eb) Ev).
- move=> k nu m lb; case: d Hdecl Hsub {Edecl Hf} => [cb|mib] Hdecl Hsub /=;
    case: (eqb_spec k kn) => [->|_]; try exact: IHp; last by [].
  move=> [/compile_constant_body_poly [b [En [Hpos [Eb [Ev _]]]]]].
  have Hd := Hdecl cb erefl.
  have [names [cstrs [Eu Hn]]] := length_abstract_instance_poly (cst_universes cb) ltac:(lia).
  exists cb, b, names, cstrs; do 4 (split; first by [|lia]).
  exact: (vm_lambda_otr _ _ IHa (fun k m lb => masked_code_sub _ _ k m lb Hsub) _ _
    (body_insts_ok _ _ _ Hd Eb) Ev).
Qed.

Theorem ccode_alias_ok : alias_ok Σ (ccode Σ).
Proof. by have [H _] := ccode_inv [] (declarations Σ) erefl; exact: H. Qed.

(** The compiled bodies of the universe-polymorphic constants. *)
Lemma ccode_poly_soundness kn nu m lb : ccode Σ kn = Some (BCdefined_poly nu m lb) ->
  exists decl b names cstrs, declared_constant Σ kn decl /\ cst_body decl = Some b /\
    cst_universes decl = Polymorphic_ctx (names, cstrs) /\ #|names| = nu /\ otr Σ b lb.
Proof. by have [_ [_ H]] := ccode_inv [] (declarations Σ) erefl; exact: H. Qed.

Theorem ccode_soundness : ccode_sound Σ.
Proof.
split; last exact: ccode_poly_soundness.
by have [_ [H _]] := ccode_inv [] (declarations Σ) erefl; exact: H.
Qed.

End Sound.

(** ** The code names only constants that evaluate *)

(** The constants of the table of primitive operations have no body
    ([prim_table_wf]): their code is [BCconstant]. *)
Lemma ccode_decls_nobody Σ decls kn cb :
  lookup_global decls kn = Some (ConstantDecl cb) -> cst_body cb = None ->
  ccode_decls Σ decls kn = Some BCconstant.
Proof.
elim: decls => [|[k d] decls IH] //= Hl Hb.
case: d Hl => [cb'|mib] /=; case: (kn == k) => //.
- by move=> [->]; rw /compile_constant_body Hb; case: cst_universes.
- by move/IH; apply.
- by move/IH; apply.
Qed.

Lemma prim_const_ok_ccode {cf : checker_flags} (Σ : global_env) {wfΣ : wf Σ} :
  prim_table_wf Σ -> forall kn op, pt_op kn = Some op -> prim_const_ok (ccode Σ) kn.
Proof.
move=> HT kn op Hop; have [kint [cb [_ [Hd [Hb _]]]]] := @ptw_op _ Σ HT _ _ Hop.
have Hd' : lookup_global (declarations Σ) kn = Some (ConstantDecl cb)
  by exact: (declared_constant_to_gen (wfΣ := wfΣ) Hd).
by rw /prim_const_ok /ccode (ccode_decls_nobody _ _ _ _ Hd' Hb).
Qed.

Lemma arr_const_ok_ccode {cf : checker_flags} (Σ : global_env) {wfΣ : wf Σ} :
  prim_table_wf Σ -> forall kn op, pt_arr_op kn = Some op -> prim_const_ok (ccode Σ) kn.
Proof.
move=> HT kn op Hop; have [kint [cb [_ [Hd [Hb _]]]]] := @ptw_arr_op _ Σ HT _ _ Hop.
have Hd' : lookup_global (declarations Σ) kn = Some (ConstantDecl cb)
  by exact: (declared_constant_to_gen (wfΣ := wfΣ) Hd).
by rw /prim_const_ok /ccode (ccode_decls_nobody _ _ _ _ Hd' Hb).
Qed.

(** The translation uses the table [CT]; the constants it names evaluate
    in any larger table [CTo] (for a compiled body: [CT] is the table of
    the older constants, [CTo] the whole [ccode Σ]). *)
Section Consts.
Context (CT CTo : ctable) (Hsub : forall k bc, CT k = Some bc -> CTo k = Some bc).
Local Abbreviation ok := (consts_ok CTo).
(** The constants of the table of primitive operations are [BCconstant]
    in [CTo] ([prim_const_ok_ccode] for [ccode Σ]). *)
Context (Hprim : forall kn op, pt_op kn = Some op -> prim_const_ok CTo kn).
Context (Harr : forall kn op, pt_arr_op kn = Some op -> prim_const_ok CTo kn).

(** A substitution whose range names only constants that evaluate. *)
Definition sok (s : sub) : Prop := forall i, ok (s i).

Lemma ok_mkLlam ids l : ok (mkLlam ids l) = ok l.
Proof. by case: ids => // id ids; case: l. Qed.

Lemma ok_mkLapp f args : ok (mkLapp f args) = ok f && forallb ok args.
Proof.
case: args => [|a args] /=; first by rw andbT.
by case: f => //= f' a'; rw forallb_app andbA.
Qed.

Lemma ok_Lrels n : forallb ok (Lrels n).
Proof. by elim: n. Qed.

Lemma ok_expand_body tag a : ok (expand_body tag a).
Proof. by case: a => //= a; rw ok_Lrels. Qed.

(** Lifting keeps the constants. *)
Lemma ok_lift l : forall k n, ok l -> ok (lift_lam k n l).
Proof.
elim/lambda_ind_all: l => /=.
- by move=> i k n _; case: (n <=? i).
- by move=> ids b IH k n Hb; rw ok_mkLlam; apply: IH.
- move=> f args IHf IHa k n /andP [Hf Ha]; rw ok_mkLapp IHf //=.
  apply: forallb_map_Forall; apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _.
  by move=> x Hx Hx'; apply: Hx.
- by [].
- move=> tag args IHa k n Ha; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs k n /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  rw IHpt // IHsc //=; apply/andP; split.
  + apply: forallb_map_Forall; apply: Forall_and_impl IHcs (proj2 (forallb_Forall _ _) Hcs) _.
    by move=> x Hx Hx'; apply: Hx.
  + apply: forallb_map_Forall.
    apply: Forall_and_impl IHbs (proj2 (forallb_Forall _ _) Hbs) _ => -[ids b] /= Hx Hx'.
    exact: Hx.
- by [].
- by [].
- by move=> d c IHd IHc k n /andP [Hd Hc]; rw IHd // IHc.
- by move=> na d b IHd IHb k n /andP [Hd Hb]; rw IHd // IHb.
- by [].
- move=> init defs IH k n Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[r ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb.
- by move=> p c IH k n Hc; apply: IH.
- move=> init defs IH k n Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb.
- by [].
- by [].
- move=> kn op args IHa k n /andP [-> Ha] /=; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> args def IHa IHd k n /andP [Ha Hd]; rw IHd // andbT; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> kn u op args IHa k n /andP [-> Ha] /=; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
Qed.

Lemma sok_sid : sok sid.
Proof. by []. Qed.

Lemma sok_scons a s : ok a -> sok s -> sok (scons a s).
Proof. by move=> Ha Hs [|i] /=. Qed.

Lemma sok_slift s : sok s -> sok (slift s).
Proof. by move=> Hs [|i] //=; apply: ok_lift. Qed.

Lemma sok_sliftn n s : sok s -> sok (sliftn n s).
Proof. by move=> Hs; elim: n => //= n IH; apply: sok_slift. Qed.

Lemma sok_sshift s : sok s -> sok (sshift s).
Proof. by move=> Hs i; apply: ok_lift. Qed.

(** Substitution keeps the constants of the term and of the range. *)
Lemma ok_csubst l : forall s, sok s -> ok l -> ok (csubst s l).
Proof.
elim/lambda_ind_all: l => /=.
- by move=> i s Hs _.
- by move=> ids b IH s Hs Hb; rw ok_mkLlam; apply: IH => //; apply: sok_sliftn.
- move=> f args IHf IHa s Hs /andP [Hf Ha]; rw ok_mkLapp IHf //=.
  apply: forallb_map_Forall; apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _.
  by move=> x Hx Hx'; apply: Hx.
- by [].
- move=> tag args IHa s Hs Ha; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs s Hs /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  rw IHpt // IHsc //=; apply/andP; split.
  + apply: forallb_map_Forall; apply: Forall_and_impl IHcs (proj2 (forallb_Forall _ _) Hcs) _.
    by move=> x Hx Hx'; apply: Hx.
  + apply: forallb_map_Forall.
    apply: Forall_and_impl IHbs (proj2 (forallb_Forall _ _) Hbs) _ => -[ids b] /= Hx Hx'.
    by apply: Hx => //; apply: sok_sliftn.
- by [].
- by [].
- by move=> d c IHd IHc s Hs /andP [Hd Hc]; rw IHd // IHc.
- move=> na d b IHd IHb s Hs /andP [Hd Hb]; rw IHd // IHb //.
  exact: sok_slift.
- by [].
- move=> init defs IH s Hs Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[r ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb //; apply: sok_sliftn.
- by move=> p c IH s Hs Hc; apply: IH.
- move=> init defs IH s Hs Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb //; apply: sok_sliftn.
- by [].
- by [].
- move=> kn op args IHa s Hs /andP [-> Ha] /=; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> args def IHa IHd s Hs /andP [Ha Hd]; rw IHd // andbT; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> kn u op args IHa s Hs /andP [-> Ha] /=; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
Qed.

Lemma ok_remove_let l : forall s, sok s -> ok l -> ok (remove_let s l).
Proof.
elim/lambda_ind_all: l => /=.
- by move=> i s Hs _.
- by move=> ids b IH s Hs Hb; rw ok_mkLlam; apply: IH => //; apply: sok_sliftn.
- move=> f args IHf IHa s Hs /andP [Hf Ha]; rw ok_mkLapp IHf //=.
  apply: forallb_map_Forall; apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _.
  by move=> x Hx Hx'; apply: Hx.
- by [].
- move=> tag args IHa s Hs Ha; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs s Hs /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  rw IHpt // IHsc //=; apply/andP; split.
  + apply: forallb_map_Forall; apply: Forall_and_impl IHcs (proj2 (forallb_Forall _ _) Hcs) _.
    by move=> x Hx Hx'; apply: Hx.
  + apply: forallb_map_Forall.
    apply: Forall_and_impl IHbs (proj2 (forallb_Forall _ _) Hbs) _ => -[ids b] /= Hx Hx'.
    by apply: Hx => //; apply: sok_sliftn.
- by [].
- by [].
- by move=> d c IHd IHc s Hs /andP [Hd Hc]; rw IHd // IHc.
- move=> na d b IHd IHb s Hs /andP [Hd Hb].
  have Hd' := IHd s Hs Hd.
  case: (_ && _); first by apply: IHb => //; apply: sok_scons.
  by rw /= Hd' IHb //; apply: sok_slift.
- by [].
- move=> init defs IH s Hs Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[r ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb //; apply: sok_sliftn.
- by move=> p c IH s Hs Hc; apply: IH.
- move=> init defs IH s Hs Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb //; apply: sok_sliftn.
- by [].
- by [].
- move=> kn op args IHa s Hs /andP [-> Ha] /=; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> args def IHa IHd s Hs /andP [Ha Hd]; rw IHd // andbT; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> kn u op args IHa s Hs /andP [-> Ha] /=; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
Qed.

Lemma ok_lval_pass l : ok l -> ok (lval_pass l).
Proof.
elim/lambda_ind_all: l => /=.
- by [].
- by move=> ids b IH Hb; apply: IH.
- move=> f args IHf IHa /andP [Hf Ha]; rw IHf //=.
  apply: forallb_map_Forall; apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _.
  by move=> x Hx Hx'; apply: Hx.
- by [].
- move=> tag args IHa Ha; case: as_value => [c|] //=.
  apply: forallb_map_Forall; apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _.
  by move=> x Hx Hx'; apply: Hx.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  rw IHpt // IHsc //=; apply/andP; split.
  + apply: forallb_map_Forall; apply: Forall_and_impl IHcs (proj2 (forallb_Forall _ _) Hcs) _.
    by move=> x Hx Hx'; apply: Hx.
  + apply: forallb_map_Forall.
    apply: Forall_and_impl IHbs (proj2 (forallb_Forall _ _) Hbs) _ => -[ids b] /= Hx Hx'.
    exact: Hx.
- by [].
- by [].
- by move=> d c IHd IHc /andP [Hd Hc]; rw IHd // IHc.
- by move=> na d b IHd IHb /andP [Hd Hb]; rw IHd // IHb.
- by [].
- move=> init defs IH Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[r ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb.
- by move=> p c IH Hc; apply: IH.
- move=> init defs IH Hd; apply: forallb_map_Forall.
  apply: Forall_and_impl IH (proj2 (forallb_Forall _ _) Hd) _ => -[ty bd] /= [Ht Hb] /andP [Ht' Hb'].
  by rw Ht // Hb.
- by [].
- by [].
- move=> kn op args IHa /andP [-> Ha] /=.
  apply: forallb_map_Forall; apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _.
  by move=> x Hx Hx'; apply: Hx.
- move=> args def IHa IHd /andP [Ha Hd]; rw IHd // andbT; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
- move=> kn u op args IHa /andP [-> Ha] /=; apply: forallb_map_Forall.
  by apply: Forall_and_impl IHa (proj2 (forallb_Forall _ _) Ha) _ => x Hx Hx'; apply: Hx.
Qed.

(** [simplify], with its mutual functions, by induction on the fuel. *)
Definition aok (args : sargs) : Prop := forall s a, In (s, a) args -> sok s /\ ok a.

Definition simp_cok (F : nat) : Prop :=
  (forall s l, sok s -> ok l -> ok (simplify F s l)) /\
  (forall sf f args, sok sf -> ok f -> aok args -> ok (simplify_app F sf f args)) /\
  (forall sf lids body args, sok sf -> ok body -> aok args ->
     ok (reduce_lapp F sf lids body args)).

Lemma aok_pair s args : sok s -> forallb ok args -> aok (map (pair s) args).
Proof.
move=> Hs Ha s' a /in_map_iff [x [[<- <-] Hx]]; split => //.
exact: (proj1 (forallb_forall _ _) Ha x Hx).
Qed.

Lemma aok_cons s a args : aok ((s, a) :: args) -> (sok s /\ ok a) /\ aok args.
Proof. by move=> H; split; [apply: H; left | move=> s' a' Hin; apply: H; right]. Qed.

Lemma aok_shift args : aok args -> aok (shift_args args).
Proof.
move=> H s a /in_map_iff [[s0 a0] [[<- <-] Hin]].
by have [Hs Ha] := H _ _ Hin; split => //; apply: sok_sshift.
Qed.

Lemma aok_app a1 a2 : aok a1 -> aok a2 -> aok (a1 ++ a2).
Proof. by move=> H1 H2 s a Hin; case: (in_app_or _ _ _ Hin) => H; [exact: H1 H | exact: H2 H]. Qed.

Lemma ok_map_args (g : sub -> lambda -> lambda) args :
  (forall s a, sok s -> ok a -> ok (g s a)) -> aok args ->
  forallb ok (map (fun '(s, a) => g s a) args).
Proof.
move=> Hg H; apply/forallb_forall => x /in_map_iff [[s a] [<- Hin]].
by have [Hs Ha] := H _ _ Hin; apply: Hg.
Qed.

Lemma simp_cok_0 : simp_cok 0.
Proof.
split; [|split].
- by move=> s l Hs Hl; apply: ok_csubst.
- move=> sf f args Hs Hf Ha /=; rw ok_mkLapp ok_csubst //=.
  by apply: ok_map_args Ha => s a; apply: ok_csubst.
- move=> sf lids body args Hs Hb Ha /=.
  have Hm : ok (mkLlam lids body) by rw ok_mkLlam.
  rw ok_mkLapp (ok_csubst _ _ Hs Hm) /=.
  by apply: ok_map_args Ha => s a; apply: ok_csubst.
Qed.

Lemma simp_cok_S F : simp_cok F -> simp_cok (S F).
Proof.
move=> [IH1 [IH2 IH3]]; split; [|split].
- move=> s [i|ids b|f args|tag|tag args|ci pt sc [cs bs]|so|ind uI|d c|na d b|v|init defs|p c|init defs|kn uC|i|kn op args|args def|kn uC op args] Hs
    /= Hl //.
  + by rw ok_mkLlam; apply: IH1 => //; apply: sok_sliftn.
  + by move: Hl => /andP [Hf Ha]; apply: IH2 => //; apply: aok_pair.
  + by apply: forallb_map_Forall; apply: (forallb_Forall' _ _ _ Hl) => x; apply: IH1.
  + move: Hl => /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
    rw IH1 // IH1 //=; apply/andP; split.
    * by apply: forallb_map_Forall; apply: (forallb_Forall' _ _ _ Hcs) => x; apply: IH1.
    * apply: forallb_map_Forall.
      apply: (forallb_Forall' _ _ _ Hbs) => -[ids b] /= Hb.
      by apply: IH1 => //; apply: sok_sliftn.
  + by move: Hl => /andP [Hd Hc]; rw IH1 // IH1.
  + move: Hl => /andP [Hd Hb]; have Hd' := IH1 _ _ Hs Hd.
    case: can_subst; first by apply: IH1 => //; apply: sok_scons.
    by rw /= Hd' IH1 //; apply: sok_slift.
  + apply: forallb_map_Forall.
    apply: (forallb_Forall' _ _ _ Hl) => -[r ty bd] /= /andP [Ht Hb].
    by rw IH1 // IH1 //; apply: sok_sliftn.
  + by apply: IH1.
  + apply: forallb_map_Forall.
    apply: (forallb_Forall' _ _ _ Hl) => -[ty bd] /= /andP [Ht Hb].
    by rw IH1 // IH1 //; apply: sok_sliftn.
  + move: Hl => /andP [-> Ha] /=.
    by apply: forallb_map_Forall; apply: (forallb_Forall' _ _ _ Ha) => x; apply: IH1.
  + move: Hl => /andP [Ha Hd]; rw IH1 // andbT.
    by apply: forallb_map_Forall; apply: (forallb_Forall' _ _ _ Ha) => x; apply: IH1.
  + move: Hl => /andP [-> Ha] /=.
    by apply: forallb_map_Forall; apply: (forallb_Forall' _ _ _ Ha) => x; apply: IH1.
- move=> sf f args Hs Hf Ha.
  have Hdef : ok (mkLapp (simplify F sf f) (map (fun '(s, a) => simplify F s a) args)).
    by rw ok_mkLapp IH1 //=; apply: ok_map_args Ha => s a; apply: IH1.
  case: f Hf Hdef => [i|ids b|f' a'|tag|tag a'|ci pt sc brs|so|ind uI|d c|na d b|v|init defs|p c|init defs|kn uC|i|kn op a'|a' d'|kn uC op a']
    Hf Hdef; try exact: Hdef.
  + rw /=; have := Hs i; case: (sf i) => //= *;
      try (rw ok_mkLapp; apply/andP; split => //; by apply: ok_map_args Ha => s a; apply: IH1).
    by apply: IH3 => //; apply: sok_sid.
  + by apply: IH3.
  + move: Hf => /= /andP [Hf' Ha']; apply: IH2 => //.
    by apply: aok_app => //; apply: aok_pair.
  + move: Hf => /= /andP [Hd Hb]; have Hd' := IH1 _ _ Hs Hd.
    case: can_subst; first by apply: IH2 => //; apply: sok_scons.
    rw /= Hd' IH2 //; first exact: sok_slift.
    exact: aok_shift.
- move=> sf [|id lids] body [|[sa a] args] Hs Hb Ha /=.
  + by apply: IH1.
  + by apply: IH2.
  + apply: IH1 => //.
    by first [apply: sok_sliftn | apply: sok_slift; apply: sok_sliftn].
  + have [[Hsa Ha'] Hargs] := aok_cons _ _ _ Ha.
    have Ha'' := IH1 _ _ Hsa Ha'.
    case: can_subst; first by apply: IH3 => //; apply: sok_scons.
    rw /= Ha'' IH3 //; first exact: sok_slift.
    exact: aok_shift.
Qed.

Lemma simp_cok_all F : simp_cok F.
Proof. by elim: F => [|F IH]; [exact: simp_cok_0 | exact: simp_cok_S]. Qed.

(** [get_alias] returns a constant that evaluates. *)
Lemma get_alias_const_ok fuel kn kn' m :
  get_alias CT fuel kn = Some (kn', m) -> const_ok CTo kn'.
Proof.
elim: fuel kn => [|fuel IH] kn /=; case E: (CT kn) => [[m0 lb|k||nu m0 lb]|] //.
5: by move/IH.
all: by move=> [<- _]; rw /const_ok (Hsub _ _ E).
Qed.

Lemma opt_list_ok xs las :
  Forall (fun o => forall l, o = Some l -> ok l) xs -> map_option_out xs = Some las -> forallb ok las.
Proof.
elim: xs las => [|o xs IH] las H /=; first by case=> <-.
case: o H => [l|] // /Forall_cons_iff [Hl Hxs].
case E: (map_option_out xs) => [ls|] // [<-] /=.
by rw (Hl _ erefl) (IH _ Hxs E).
Qed.

Lemma Forall_mask_args (P : option lambda -> Prop) mask largs :
  P (Some (Lint 0)) -> Forall P largs -> Forall P (mask_args mask largs).
Proof.
move=> H0 H; rw /mask_args /mapi.
have Hg : forall n, Forall P (mapi_rec (fun i a => if mask_keep mask i then a else Some (Lint 0))
                               largs n).
  by elim: H => //= x l Hx _ IH n; constructor; [case: mask_keep | apply: IH].
exact: Hg.
Qed.

Lemma lob_ok ctors brs lbs cs bs :
  lambda_of_branches ctors brs (map Some lbs) = Some (cs, bs) -> forallb ok lbs ->
  forallb ok cs && forallb (fun '(_, b) => ok b) bs.
Proof.
elim: ctors brs lbs cs bs => [|cd ctors IH] [|br brs] [|lb lbs] cs bs //=; first by case=> <- <-.
case: ifP => // _.
case E: (lambda_of_branches ctors brs (map Some lbs)) => [[cs' bs']|] // + /andP [Hlb Hlbs].
have /andP [H1 H2] := IH _ _ _ _ E Hlbs.
by case: (_ =? 0) => -[<- <-] /=; rw Hlb H1 H2.
Qed.

Lemma ok_lambda_of_prim kn op las :
  prim_const_ok CTo kn -> forallb ok las -> ok (lambda_of_prim kn op las).
Proof.
move=> Hk Hl; rw /lambda_of_prim; case: Nat.compare.
- by rw /= Hk.
- rw ok_mkLapp /= Hk Hl; by case: op.
- rw ok_mkLapp /= Hk /=.
  by move: Hl; rw -{1}(firstn_skipn (prim_arity op) las) forallb_app.
Qed.

Lemma ok_lambda_of_camlprim kn lu op las :
  prim_const_ok CTo kn -> forallb ok las -> ok (lambda_of_camlprim kn lu op las).
Proof.
move=> Hk Hl; rw /lambda_of_camlprim; case: Nat.compare.
- by rw /= Hk.
- rw ok_mkLapp /= Hk Hl; by case: op.
- rw ok_mkLapp /= Hk /=.
  by move: Hl; rw -{1}(firstn_skipn (S (ArrOps.arr_nargs op)) las) forallb_app.
Qed.

(** The translation, by induction on the size of the term. *)
Lemma lot_consts_size Σ n : forall t l, size t < n -> lambda_of_term Σ CT t = Some l -> ok l.
Proof.
elim: n => [|n IH] t l Hs; first lia.
have IHs : forall u, size u < size t -> forall l, lambda_of_term Σ CT u = Some l -> ok l.
  by move=> u Hu l'; apply: IH; lia.
have IHargs : forall args las, list_size size args < size t ->
    Forall2 (fun a l => lambda_of_term Σ CT a = Some l) args las -> forallb ok las.
  move=> args las Ha H; apply/forallb_forall => l0 Hin.
  have [a [Hina Ea]] : exists a, In a args /\ lambda_of_term Σ CT a = Some l0.
  { elim: H Hin {Ha} => //= a l' args' las' Ea' _ IHf [<-|/IHf [a' [Ha' E']]].
    + by exists a; split => //; left.
    + by exists a'; split => //; right. }
  apply: IHs Ea; have := In_list_size size _ _ Hina; lia.
move/lot_specP => Hsp; case: t l / Hsp IHs IHargs {Hs IH}.
- by [].
- move=> na A t1 ids b E IHs _.
  by have /= := IHs t1 ltac:(rw /=; lia) _ E.
- by move=> na A t1 b E _ IHs _ /=; apply: IHs E; rw /=; lia.
- move=> h args lf las _ _ _ Hne Eh Eargs IHs IHargs /=; apply/andP; split.
  + apply: IHs Eh; rw size_mkApps.
    by case: (args) Hne => [|a args'] // _ /=; have := size_pos a; lia.
  + by apply: IHargs Eargs; rw size_mkApps; have := size_pos h; lia.
- by move=> ind c u pars mib oib cdecl tag _ _ _ _ _ /=; apply: ok_expand_body.
- move=> ind c u pars args mib oib cdecl tag las Hi Hp Ha Eargs _ IHargs /=.
  rw ok_expand_body /=.
  by apply: IHargs Eargs; rw size_mkApps list_size_app /=; lia.
- by [].
- move=> ind c u pars args mib oib cdecl tag las Hi Hp Ha Hpos Eargs _ IHargs /=.
  by apply: IHargs Eargs; rw size_mkApps list_size_app /=; lia.
- move=> ci p c brs pt lc mib oib cs bs Ec Ei Hnpar Ep Ebr IHs _ /=.
  move: Ep; rw /lambda_of_pred; case: ifP => // Hass.
  case Elt: (lambda_of_term Σ CT (preturn p)) => [lt|] // [<-].
  have Hlt : ok lt by apply: IHs Elt; rw /= /predicate_size; lia.
  have Hlc : ok lc by apply: IHs Ec; rw /=; lia.
  rw ok_mkLlam Hlt Hlc /=.
  have [lbs Elbs] := branches_Some _ _ _ _ _ Ebr.
  rw Elbs in Ebr.
  apply: lob_ok Ebr _.
  apply/forallb_forall => lb Hin.
  have := Forall2_map_Some _ _ _ Elbs => HF.
  have [br [Hbr Eb]] : exists br, In br brs /\ lambda_of_term Σ CT (bbody br) = Some lb.
  { elim: HF Hin {Elbs} => //= br' lb' brs' lbs' E' _ IHf [<-|/IHf [b0 [Hb0 E0]]].
    + by exists br'; split => //; left.
    + by exists b0; split => //; right. }
  apply: IHs Eb; have := In_list_size (branch_size size) _ _ Hbr.
  have : size (bbody br) <= branch_size size br by rw /branch_size; lia.
  by rw /=; lia.
- by [].
- by [].
- move=> na A B ld lc EA EB IHs _ /=.
  have HA : ok ld by apply: IHs EA; rw /=; lia.
  by rw HA /=; apply: IHs EB; rw /=; lia.
- move=> na d A b ld lb Ed Eb IHs _ /=.
  have Hd : ok ld by apply: IHs Ed; rw /=; lia.
  by rw Hd /=; apply: IHs Eb; rw /=; lia.
- move=> mfix i defs Ed IHs _ /=.
  have H : forall mfix' defs', (forall d, In d mfix' -> In d mfix) ->
      lambda_of_fixdefs Σ CT mfix' = Some defs' ->
      forallb (fun '(mk_lfixdef _ ty bd) => ok ty && ok bd) defs'.
    elim=> [|d mfix' IHm] defs' Hin /=; first by case=> <-.
    case Et: (lambda_of_term Σ CT (dtype d)) => [lt|] //.
    case Eb: (lambda_of_term Σ CT (dbody d)) => [lb|] //.
    case Em: (lambda_of_fixdefs Σ CT mfix') => [lds|] // [<-] /=.
    have Hd := In_list_size (def_size size) _ _ (Hin d (or_introl erefl)).
    have : size (dtype d) + size (dbody d) <= def_size size d by [].
    move=> Hsz.
    have Ht : ok lt by apply: IHs Et; rw /= /mfixpoint_size; lia.
    have Hb : ok lb by apply: IHs Eb; rw /= /mfixpoint_size; lia.
    rw Ht Hb /=.
    by apply: IHm Em => d' Hd'; apply: Hin; right.
  exact: H Ed.
- by move=> p c lc Ec IHs _ /=; apply: IHs Ec; rw /=; lia.
- move=> mfix i defs Ed IHs _ /=.
  have H : forall mfix' defs', (forall d, In d mfix' -> In d mfix) ->
      lambda_of_cofixdefs Σ CT mfix' = Some defs' ->
      forallb (fun '(ty, bd) => ok ty && ok bd) defs'.
    elim=> [|d mfix' IHm] defs' Hin /=; first by case=> <-.
    case Et: (lambda_of_term Σ CT (dtype d)) => [lt|] //.
    case Eb: (lambda_of_cofix_body Σ CT (dbody d) (dtype d)) => [lb|] //.
    case Em: (lambda_of_cofixdefs Σ CT mfix') => [lds|] //.
    case: ifP => // /andP [/Nat.leb_le Hle _] [<-] /=.
    have Hd := In_list_size (def_size size) _ _ (Hin d (or_introl erefl)).
    have : size (dtype d) + size (dbody d) <= def_size size d by [].
    move=> Hsz.
    have Ht : ok lt by apply: IHs Et; rw /= /mfixpoint_size; lia.
    have [u [ns [x [Eu [El [_ [_ [Hs _]]]]]]]] := cofix_body_view _ _ _ _ _ Eb Hle.
    have Hpa := prod_arity_size (dtype d).
    have Hb : ok lb by rw El ok_mkLlam; apply: IHs Eu; rw /= /mfixpoint_size; lia.
    rw Ht Hb /=.
    by apply: IHm Em => d' Hd'; apply: Hin; right.
  exact: H Ed.
- by [].
- move=> kn op args las Hop Eargs _ IHargs.
  apply: ok_lambda_of_prim; first exact: Hprim Hop.
  by apply: IHargs Eargs; rw size_mkApps /=; lia.
- move=> a ls ld Hl Ea Ed IHs _ /=.
  have -> : ok ld by apply: IHs Ed; rw /= /prim_size /=; lia.
  rw andbT; apply: opt_list_ok Ea; apply/Forall_forall => o /in_map_iff [x [<- Hin]] l0 Ex.
  apply: IHs Ex; rw /= /prim_size /=; have := In_list_size size _ _ Hin; lia.
- move=> kn op lu args las _ Hop Eargs _ IHargs.
  apply: ok_lambda_of_camlprim; first exact: Harr Hop.
  by apply: IHargs Eargs; rw size_mkApps /=; lia.
- move=> kn lu args kn' mask las _ _ Ea Eargs IHs _.
  rw ok_mkLapp /= (get_alias_const_ok _ _ _ _ Ea) /=.
  apply: opt_list_ok Eargs.
  apply: Forall_mask_args => [l0 [<-] //|].
  apply/Forall_forall => o /in_map_iff [a [<- Hin]] l0 Ea'.
  apply: IHs Ea'; rw size_mkApps /=.
  have := In_list_size size _ _ Hin; lia.
Qed.

Lemma lot_consts Σ t l : lambda_of_term Σ CT t = Some l -> ok l.
Proof. exact: lot_consts_size (Nat.lt_succ_diag_r (size t)). Qed.

(** The code the VM runs. *)
Theorem vm_lambda_consts_in Σ t l : vm_lambda_of_term Σ CT t = Some l -> ok l.
Proof.
rw /vm_lambda_of_term; case E: (lambda_of_term Σ CT t) => [l0|] //= [<-].
rw /vm_lambda /optimize; apply: ok_remove_let sok_sid _.
apply: (simp_cok_all _).1 sok_sid _.
by apply: ok_lval_pass; apply: lot_consts E.
Qed.

End Consts.

Theorem vm_lambda_consts CT :
  (forall kn op, pt_op kn = Some op -> prim_const_ok CT kn) ->
  (forall kn op, pt_arr_op kn = Some op -> prim_const_ok CT kn) ->
  forall Σ t l, vm_lambda_of_term Σ CT t = Some l -> consts_ok CT l.
Proof. by move=> Hprim Harr; apply: (vm_lambda_consts_in CT CT (fun _ _ H => H) Hprim Harr). Qed.

(** A larger table keeps the constants that evaluate. *)
Lemma consts_ok_mono CT CT' l :
  (forall k bc, CT k = Some bc -> CT' k = Some bc) -> consts_ok CT l -> consts_ok CT' l.
Proof.
move=> Hsub; elim/lambda_ind_all: l => /=.
- by [].
- by move=> ids b IH /IH.
- move=> f args IHf IHa /andP [/IHf -> Ha] /=; apply/forallb_forall => x Hx.
  apply: (proj1 (Forall_forall _ _) IHa x Hx).
  exact: (proj1 (forallb_forall _ _) Ha x Hx).
- by [].
- move=> tag args IHa Ha; apply/forallb_forall => x Hx.
  apply: (proj1 (Forall_forall _ _) IHa x Hx).
  exact: (proj1 (forallb_forall _ _) Ha x Hx).
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs /andP [/andP [/andP [/IHpt -> /IHsc ->] Hcs] Hbs] /=.
  apply/andP; split; apply/forallb_forall => x Hx.
  + apply: (proj1 (Forall_forall _ _) IHcs x Hx).
    exact: (proj1 (forallb_forall _ _) Hcs x Hx).
  + case: x Hx => ids b Hx.
    apply: (proj1 (Forall_forall _ _) IHbs _ Hx).
    exact: (proj1 (forallb_forall _ _) Hbs _ Hx).
- by [].
- by [].
- by move=> d c IHd IHc /andP [/IHd -> /IHc ->].
- by move=> na d b IHd IHb /andP [/IHd -> /IHb ->].
- by [].
- move=> init defs IH Hd; apply/forallb_forall => -[r ty bd] Hx.
  have [Ht Hb] := proj1 (Forall_forall _ _) IH _ Hx.
  by move: (proj1 (forallb_forall _ _) Hd _ Hx) => /= /andP [/Ht -> /Hb ->].
- by move=> p c IH /IH.
- move=> init defs IH Hd; apply/forallb_forall => -[ty bd] Hx.
  have [Ht Hb] := proj1 (Forall_forall _ _) IH _ Hx.
  by move: (proj1 (forallb_forall _ _) Hd _ Hx) => /= /andP [/Ht -> /Hb ->].
- move=> kn ukn; rw /const_ok.
  by case E: (CT kn) => [[m b|k||nu m b]|] //= _; rw (Hsub _ _ E).
- by [].
- move=> kn op args IHa /andP [Hk Ha]; apply/andP; split.
    by move: Hk; rw /prim_const_ok; case E: (CT kn) => [bc|] //; case: bc E => // E _; rw (Hsub _ _ E).
  apply/forallb_forall => x Hx.
  apply: (proj1 (Forall_forall _ _) IHa x Hx).
  exact: (proj1 (forallb_forall _ _) Ha x Hx).
- move=> args def IHa IHd /andP [Ha Hd]; rw (IHd Hd) andbT.
  apply/forallb_forall => x Hx.
  apply: (proj1 (Forall_forall _ _) IHa x Hx).
  exact: (proj1 (forallb_forall _ _) Ha x Hx).
- move=> kn u op args IHa /andP [Hk Ha]; apply/andP; split.
    by move: Hk; rw /prim_const_ok; case E: (CT kn) => [bc|] //; case: bc E => // E _; rw (Hsub _ _ E).
  apply/forallb_forall => x Hx.
  apply: (proj1 (Forall_forall _ _) IHa x Hx).
  exact: (proj1 (forallb_forall _ _) Ha x Hx).
Qed.

(** The compiled bodies of [ccode Σ] name only constants that evaluate:
    a body was translated with the table of the older constants, whose
    entries are entries of [ccode Σ]. *)
Lemma ccode_consts_mono {cf : checker_flags} (Σ : global_env) :
  wf Σ -> prim_table_wf Σ ->
  forall kn m b, ccode Σ kn = Some (BCdefined m b) -> consts_ok (ccode Σ) b.
Proof.
move=> wfΣ HPT kn m b E.
have [pre [cb [rest [Edecl [_ Ebc]]]]] := ccode_decls_lookup _ _ _ _ E.
have Hf : fresh_decls ((pre ++ [(kn, ConstantDecl cb)]) ++ rest).
  by rw -app_assoc /=; rw -Edecl; apply: wf_fresh_decls.
have Hsub : forall k bc, ccode_decls Σ rest k = Some bc -> ccode Σ k = Some bc.
  move=> k bc Ek; rw /ccode Edecl.
  have := ccode_decls_app Σ (pre ++ [(kn, ConstantDecl cb)]) rest k bc Hf Ek.
  by rw -app_assoc.
move: Ebc => /esym /compile_constant_body_defined [body [_ [_ [_ [Ev _]]]]].
exact: (vm_lambda_consts_in _ _ Hsub (@prim_const_ok_ccode _ Σ wfΣ HPT) (@arr_const_ok_ccode _ Σ wfΣ HPT) _ _ _ Ev).
Qed.

Lemma ccode_consts_poly {cf : checker_flags} (Σ : global_env) :
  wf Σ -> prim_table_wf Σ ->
  forall kn nu m b, ccode Σ kn = Some (BCdefined_poly nu m b) -> consts_ok (ccode Σ) b.
Proof.
move=> wfΣ HPT kn nu m b E.
have [pre [cb [rest [Edecl [_ Ebc]]]]] := ccode_decls_lookup _ _ _ _ E.
have Hf : fresh_decls ((pre ++ [(kn, ConstantDecl cb)]) ++ rest).
  by rw -app_assoc /=; rw -Edecl; apply: wf_fresh_decls.
have Hsub : forall k bc, ccode_decls Σ rest k = Some bc -> ccode Σ k = Some bc.
  move=> k bc Ek; rw /ccode Edecl.
  have := ccode_decls_app Σ (pre ++ [(kn, ConstantDecl cb)]) rest k bc Hf Ek.
  by rw -app_assoc.
move: Ebc => /esym /compile_constant_body_poly [body [_ [_ [_ [Ev _]]]]].
exact: (vm_lambda_consts_in _ _ Hsub (@prim_const_ok_ccode _ Σ wfΣ HPT) (@arr_const_ok_ccode _ Σ wfΣ HPT) _ _ _ Ev).
Qed.

Theorem ccode_consts {cf : checker_flags} (Σ : global_env) :
  wf Σ -> prim_table_wf Σ -> consts_bodies (ccode Σ).
Proof. by move=> wfΣ HPT; split; [exact: ccode_consts_mono|exact: ccode_consts_poly]. Qed.

End PrimTable.
