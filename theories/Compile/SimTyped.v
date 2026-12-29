(** * The premises of [eval_ok] follow from typing

    The compiler simulation (Sim.v) is proved for [eval_ok], which is L1
    evaluation ([eval], Eval.v) with two extra premises: [#|ids| = #|vs|]
    in the rule of a match on a block (the selected branch binds as many
    variables as the matched block has fields: the VM's PUSHFIELDS pushes
    [#|ids|] fields), and a tag below 245 in the rule of a projection (the
    VM's PROJ reads field [n] of the block, which is wrong for a nested
    block, whose field 0 is the tag; the block of a record has tag 1,
    [proj_tag_small]). This file removes that deviation for well-typed terms:
    [eval_ok_of_typed] shows that an evaluation of code for a well-typed
    term ([otr], Otr.v: the translation, or the code the VM runs after its
    optimisation passes) satisfies the premise. [compile_program_correct_typed]
    is stated for the code the VM runs, [vm_lambda_of_term] (Optimize.v),
    which is code for the term ([vm_lambda_otr], OptimizeCorrect.v).

    The proof ([eval_ok_of_wt_gen]) follows [eval_sound_gen] (Denote.v) case
    by case, for code run in any universe instance ([inst_env]), and uses its
    conclusions: the reductions are needed to keep the subterms well typed.
    The matches are taken apart by [case_inv], [case_int_branch] and
    [case_block_branch], also used by Progress.v. In the block-match case typing fixes the matched
    inductive type ([welltyped_case_ctor]), so the branch selected by the tag
    is the branch of the block's constructor, whose context has
    [cstr_arity] binders ([branches_block]); the block has [cstr_arity]
    fields ([den_block]).

    Evaluation reads the table [ccode Σ] of the compiled bodies of the
    constants of [Σ] (Ctable.v); a defined constant evaluates its body, code
    for the declared body ([ccode_sound]), which is well typed after delta.
    The theorems on the compiled program assume the linking hypothesis
    [Sim.const_slots] on the global data. *)

From Stdlib Require Import List PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require Dyn.
From VMC.Compile Require Import Bytegen Emit SimCompile Sim SimProgram.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Ctable Denote Optimize OtrInst OptimizeCorrect.
From VMC.Lambda Require Canonical VmInv.
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require ArrOps.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

(** ** Matches run in a universe instance *)

Section CaseInst.
Context {cf : checker_flags} `{PT : prim_table} (Σ : global_env_ext) (wfΣ : wf Σ) (HPT : prim_table_wf Σ) (Γ : context).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules} {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Local Abbreviation denote := (denote Σ).
Local Abbreviation otr := (otr Σ).
Local Abbreviation wt := (welltyped_x Σ Γ).
Local Abbreviation wtr := (@Denote.wt_redp_sq _ _ Σ wfΣ Γ HPT SR _ _).
Local Abbreviation r1p := (@sq_red1p _ Σ Γ _ _).
Local Abbreviation rcase := (redp_case_c_sq Σ Γ _ _ _ _ _).

(** The match [Lcase] run in an instance: its pieces, the scrutinee, and
    the match on a reduct of the scrutinee. *)
Definition case_parts ι σ ci sc brs :=
  exists p c tbrs mib oib lbs cs bs,
    [/\ brs = mk_lam_branches cs bs, lookup_inductive Σ (ci_ind ci) = Some (mib, oib),
        ci_npar ci = ind_npars mib, Forall2 (fun br lb => otr (bbody br) lb) tbrs lbs &
        lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs)] /\
    [/\ otr c sc, ι = None \/ closedn #|σ| c, ι = None \/ test_branches_k p closedn #|σ| tbrs,
        wt (subst σ 0 (inst_term ι c)) &
        forall tc, ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι c) ⇝p* tc ∥ ->
          wt (tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
                (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)))].

Lemma case_inv ι σ t ci pt sc brs :
  otr t (Lcase ci pt sc brs) -> (ι = None \/ closedn #|σ| t) -> wt (subst σ 0 (inst_term ι t)) ->
  case_parts ι σ ci sc brs.
Proof.
move=> /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
  [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hc0 Hwt0.
have [Hc [Hwt Hr0]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
move: Hwt; rw inst_term_case => Hwt.
have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
  by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
exists p, c, tbrs, mib, oib, lbs, cs, bs; split => //; split => //.
- exact: (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
- by move=> tc Htc; apply: wtr Hwt (rcase Htc).
Qed.

(** The branch of a constant constructor, and of a block. *)
Lemma case_int_branch ι σ ci p tbrs mib oib lbs cs bs tc n b :
  lookup_inductive Σ (ci_ind ci) = Some (mib, oib) -> ci_npar ci = ind_npars mib ->
  Forall2 (fun br lb => otr (bbody br) lb) tbrs lbs ->
  lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs) ->
  (ι = None \/ test_branches_k p closedn #|σ| tbrs) ->
  wt (tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
        (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))) ->
  denote (Vint n) tc -> nth_error (constant_branches (mk_lam_branches cs bs)) (int_tag n) = Some b ->
  exists tb, [/\ otr tb b, ι = None \/ closedn #|σ| tb & wt (subst σ 0 (inst_term ι tb))].
Proof.
move=> Ei Hnpar Elbs Ebr Hcb Hwc Hdc Hnth.
inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | | |]; subst; last first.
  by case: (welltyped_case_not_int _ wfΣ _ HPT _ _ _ _ Hwc).
pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
rw (ctor_info_int_tag _ _ _ _ _ _ _ Hi) in Hnth.
have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
move: Hlb; rw nth_error_map => Hlb.
have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
move: Hlb; rw Hlb' => -[?]; subst lb'.
have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) c' u
                (inst_brs ι tbrs) br' pars [] σ Hbr'.
rw Hctx' Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
rw Hbb in Hiota.
exists (bbody br); split => //; last exact: wtr Hwc (r1p Hiota).
case: Hcb => [->|H]; [by left|right].
by have := test_branches_nth _ _ _ _ _ H Hbr; rw Hctx.
Qed.

Lemma case_block_branch ι σ ci p tbrs mib oib lbs cs bs tc tag vs ids b :
  lookup_inductive Σ (ci_ind ci) = Some (mib, oib) -> ci_npar ci = ind_npars mib ->
  Forall2 (fun br lb => otr (bbody br) lb) tbrs lbs ->
  lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs) ->
  (ι = None \/ test_branches_k p closedn #|σ| tbrs) ->
  wt (tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
        (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))) ->
  denote (Vblock tag vs) tc -> 0 < tag ->
  nth_error (nonconstant_branches (mk_lam_branches cs bs)) (tag - 1) = Some (ids, b) ->
  exists tb ts, [/\ otr tb b, Forall2 denote vs ts, #|ids| = #|vs|,
    ι = None \/ closedn #|List.rev ts ++ σ| tb & wt (subst (List.rev ts ++ σ) 0 (inst_term ι tb))].
Proof.
move=> Ei Hnpar Elbs Ebr Hcb Hwc Hdc Htag0 Hnth.
inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
  try by lia.
pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
  branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
move: Hnth; rw /= Htag Hbs => -[Hids ?]; subst lb.
move: Hlb; rw nth_error_map => Hlb.
have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
move: Hlb; rw Hlb' => -[?]; subst lb'.
have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p))
               (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
               (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))
             ⇝ subst (List.rev ts ++ σ) 0 (inst_term ι (bbody br)).
  rw -Hbb; apply: iota_subst; [exact: Hbr' | by rw Hctx' | | by rw Hnpar].
  by rw Hctx' Hlen Ha (Forall2_length Hvs).
exists (bbody br), ts; split => //; last exact: wtr Hwc (r1p Hiota).
  by rw -Hids List.length_rev length_map Hlen Ha.
case: Hcb => [->|H]; [by left|right].
have := test_branches_nth _ _ _ _ _ H Hbr.
by rw length_app List.length_rev -(Forall2_length Hvs) -Ha -Hlen.
Qed.

End CaseInst.

(** ** Values at the tested positions of an operation on arrays

    The tested arguments of [CHECKCAMLCALL*] have the type [int] or
    [array A], two primitive types: constants without body that no rule
    rewrites, so a type convertible to one of them reduces to no other
    head ([other_head]). Hence a value there that is not closure-like is
    an integer or an array ([axiom_typed_val]), and none is the bare
    function of a block of fixpoints, whose type is a product. *)

Section ArrArgs.
Context {cf : checker_flags} `{PT : prim_table} (Σ : global_env_ext) (wfΣ : wf Σ) (HPT : prim_table_wf Σ) (Γ : context).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.

(** The heads of types that a primitive type [k] is not convertible to. *)
Inductive other_head (k : kername) : term -> Prop :=
| oh_prod na A B : other_head k (tProd na A B)
| oh_sort s : other_head k (tSort s)
| oh_ind i u args : other_head k (mkApps (tInd i u) args)
| oh_axiom k' u args cb tag :
    k' <> k -> declared_constant Σ k' cb -> primitive_invariants tag cb ->
    other_head k (mkApps (tConst k' u) args).

Lemma axiom_redx k cb tag ui args v :
  declared_constant Σ k cb -> primitive_invariants tag cb ->
  Σ ;;; Γ |- mkApps (tConst k ui) args ⇝x* v -> exists args', v = mkApps (tConst k ui) args'.
Proof.
move=> Hd Hinv Hr.
have Hnb : RewCommute.no_body Σ k.
  by move=> cb' hcb; rw -(VmInv.declared_constant_uniq _ _ _ _ _ Hd hcb); case: tag Hinv => -[].
have [args' [Ev _]] := RewMetaRed.invert_redx_axiom prim_rules_ok Σ Γ k ui args _ HPT Hnb
  (fun ui' args' u' h => prim_type_no_rule Σ HPT k cb tag ui' args' u' Hd Hinv h) Hr.
by exists args'.
Qed.

Lemma other_head_redx k h v : other_head k h -> Σ ;;; Γ |- h ⇝x* v -> other_head k v.
Proof.
case=> [na A B|s|i u args|k' u args cb tag Hk Hd Hinv] Hr.
- by have [A' [B' [-> _ _]]] := rmb_invert_redx_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hr; constructor.
- by rw (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hr); constructor.
- by have [args' [-> _]] := rmb_invert_redx_mkApps_tInd MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hr; constructor.
- by have [args' ->] := axiom_redx _ _ _ _ _ _ Hd Hinv Hr; exact: oh_axiom Hk Hd Hinv.
Qed.

Lemma other_head_const k u l : other_head k (mkApps (tConst k u) l) -> False.
Proof.
move E: (mkApps (tConst k u) l) => h H; case: H E => [na A B|s|i u' args|k' u' args cb tag Hk _ _] E.
- by case: l E => [|a l] //= E; move: (f_equal isApp E); rw isApp_mkApps.
- by case: l E => [|a l] //= E; move: (f_equal isApp E); rw isApp_mkApps.
- by move/(f_equal decompose_app): E; rw !decompose_app_mkApps.
- by move/(f_equal decompose_app): E; rw !decompose_app_mkApps //= => -[E _ _]; exact: Hk.
Qed.

(** A type convertible to a primitive type does not reduce to another
    head. *)
Lemma axiom_conv_other k cb tag ui args x A h :
  declared_constant Σ k cb -> primitive_invariants tag cb -> Σ ;;; Γ |-x x : A ->
  ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A -> Σ ;;; Γ |- A ⇝x* h -> other_head k h -> False.
Proof.
move=> Hd Hinv Hx Hc Hr Hh.
have hΓ := typing_x_closed_context (MB := MB) Σ (wfΣ := wfΣ) HPT Γ _ _ Hx.
have hA := typing_x_open_type (MB := MB) Σ (wfΣ := wfΣ) HPT Γ _ _ Hx.
have Hc' := rmb_ws_trans_typed MB Σ (wfΣ := wfΣ) Γ Conv _ _ _ _ HPT Hx Hc
  (rmb_red_ws_cumul MB Σ (wfΣ := wfΣ) Γ Conv _ _ HPT hΓ hA Hr).
have [v [v' [r r' Hcmp]]] := rmb_ws_red MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hc'.
have [args' Ev] := axiom_redx _ _ _ _ _ _ Hd Hinv r; subst v.
have Hv' := other_head_redx _ _ _ Hh r'.
have [u1 [l1 [[h1 _] Ev]]] := PCUICEquality.eq_term_upto_univ_mkApps_l_inv _ _ _ _ _ _ _ Hcmp.
inversion h1; subst.
exact: other_head_const Hv'.
Qed.

(** The function of a block of fixpoints, not applied, has a product
    type. *)
Lemma fix_val_type_red ρ defs i t T :
  denote Σ (Vfix ρ defs i []) t -> Σ ;;; Γ |-x t : T ->
  exists na A B, ∥ Σ ;;; Γ |- T ⇝x* tProd na A B ∥.
Proof.
move=> /denote_fix_inv [ι [σ0 [mfix [ts0 [_ [_ [Hts [_ Et]]]]]]]]; subst t; inversion Hts; subst => /=.
have [M ->] : exists M, subst σ0 0 (inst_term ι (tFix mfix i)) = tFix M i by case: ι => [w|]; eexists.
move=> Ht.
have [decl [_ Hn _ _ _ _]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
exact: (Canonical.fix_partial_type_prod Σ wfΣ (prim_env HPT) Γ M i decl [] T Hn (Nat.le_0_l _) Ht).
Qed.

(** A value denoting a reduct of a term whose type is convertible to the
    primitive type [k]. *)
Lemma axiom_typed_val k cb tag ui args a A v t :
  declared_constant Σ k cb -> primitive_invariants tag cb ->
  Σ ;;; Γ |-x a : A -> ws_cumul_pb_x Conv Σ Γ (mkApps (tConst k ui) args) A ->
  ∥ Σ ;;; Γ |- a ⇝p* t ∥ -> denote Σ v t ->
  (forall ρ defs i, v <> Vfix ρ defs i []) /\
  (~~ is_closure_val v ->
     (exists i, v = Vint i /\ primitive_constant Σ primInt = Some k) \/
     (exists es d, v = Varr es d /\ primitive_constant Σ primArray = Some k)).
Proof.
move=> Hd Hinv Ha Hc [Hr] Hden.
have Ht := redp_typing_x (SR := SR) Σ (wfΣ := wfΣ) HPT Γ _ _ _ Hr Ha.
have Hoth h : Σ ;;; Γ |- A ⇝x* h -> other_head k h -> False.
  by move=> Hr' Hh; exact: axiom_conv_other Hd Hinv Ha Hc Hr' Hh.
split.
  move=> ρ defs i E; subst v.
  have [na [B [C [HB]]]] := fix_val_type_red _ _ _ _ _ Hden Ht.
  exact: Hoth _ HB (oh_prod _ _ _ _).
have Hctor ind c u pars mib oib cdecl tg :
    ctor_info Σ ind c mib oib cdecl tg -> #|pars| = ind_npars mib + cstr_arity cdecl ->
    Σ ;;; Γ |-x mkApps (tConstruct ind c u) pars : A -> False.
  move=> Hi Hl Hct.
  have [u' [iargs [HB]]] := Canonical.ctor_full_type_ind Σ wfΣ (MB := MB) HPT Γ _ _ _ _ _ _ _ _ _ Hi Hl Hct.
  exact: Hoth _ HB (oh_ind _ _ _ _).
have Hprod na B C : Σ ;;; Γ |-x tProd na B C : A -> False.
  move=> Hp.
  have [s1 [s2 [_ _ Hs]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hp.
  have [w [w' [r r' Hcmp]]] := rmb_ws_red MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hs.
  rw (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT r) in Hcmp.
  by inversion Hcmp; subst; exact: Hoth _ r' (oh_sort _ _).
case: v Hden => [ρ n b|i|tg vs|a0 vs|ρ defs i vs|ρ defs i vs|u|es d] Hden //= _.
- inversion Hden as [| ind c u pars mib oib cdecl tg Hi Hp Har E1 E2| | | | | |i' E1 E2| | | | | | | |]; subst.
    by exfalso; apply: Hctor Hi _ Ht; rw Hp Har Nat.add_0_r.
  left; exists i; split => //.
  have [kint [cdecl [_ Hpc Hdi Hinvi _ Hcum]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
  have HB := VmInv.axiom_cumul_red Σ wfΣ HPT Γ _ _ _ Hdi (let: And3 _ Hb _ := Hinvi in Hb) Hcum.
  case: (eqb_spec kint k) => [<- //|Hne].
  by exfalso; apply: Hoth _ (HB MB) (oh_axiom _ _ [] [] _ _ Hne Hdi Hinvi).
- exfalso; inversion Hden as [| |ind c u pars vs' ts mib oib cdecl tg' Hi Hp Har _ Hvs| | | | | | | | | | | | |]; subst.
  + by apply: Hctor Hi _ Ht; rw length_app Hp Har (Forall2_length Hvs).
  + exact: Hprod Ht.
  + exact: Hprod Ht.
- by inversion Hden.
- right; exists es, d; split => //.
  have [u [ty [td [tl [Et _]]]]] := denote_Varr_inv _ _ _ _ Hden; subst t.
  have [karr [cdecl [_ Hpc Hda Hinva _ _]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
  have [karr' [u' [ty'' [ty' [[Hk HB _ _ _] _]]]]] := VmInv.arr_type_red Σ wfΣ HPT Γ _ _ _ _ _ Ht.
  have Ek : karr = karr' by move: Hpc; rw /= -/(primitive_constant Σ primArray) Hk => -[].
  subst karr'; move: Hk => /= ->.
  case: (eqb_spec karr k) => [-> //|Hne].
  by exfalso; apply: Hoth _ HB (oh_axiom _ _ _ [ty'] _ _ Hne Hda Hinva).
Qed.

Lemma arr_cst_type_arr t kint karr op :
  PCUICEquality.upto_names' t (arr_op_type kint karr op) -> op <> ArrOps.Arraymake ->
  exists Δ na uk X R, t = it_mkProd_or_LetIn Δ (tProd na (tApp (tConst karr uk) X) R) /\
    context_assumptions Δ = 1.
Proof.
move=> H Hop; move/upto_names_prod_r: H => [na1 [A1 [B1 [-> [_ [H]]]]]].
have [na2 [A2 [B2 [E2 [[HA] _]]]]] : exists na2 A2 B2, B1 = tProd na2 A2 B2 /\
    ∥ PCUICEquality.upto_names' A2 (arr_type_term karr arr_univ (tRel 0)) ∥ /\ True.
  by case: op Hop H => // _ /upto_names_prod_r [na2 [A2 [B2 [-> [HA _]]]]]; exists na2, A2, B2.
subst B1; inversion HA; subst.
match goal with Hf : PCUICEquality.eq_term_upto_univ_napp _ _ _ _ 1 _ _ |- _ => inversion Hf; subst end.
by eexists [vass na1 A1], na2, _, _, B2.
Qed.

(** The type of a tested argument of a well-typed operation on arrays:
    convertible to [int] at the integer position, to an applied [array]
    at the position of the array. *)
Lemma camlprim_arg_spine kn op ui targs :
  pt_arr_op kn = Some op -> welltyped_x Σ Γ (mkApps (tConst kn ui) targs) ->
  exists kint cb T, [/\ primitive_constant Σ primInt = Some kint,
    ∥ PCUICEquality.upto_names' (cst_type cb) (arr_op_type kint pt_array op) ∥ &
    ∥ typing_spine_x Σ Γ (cst_type cb)@[ui] targs T ∥].
Proof.
move=> Hop [T Ht].
have [kint [cb [Hk [Hdecl [_ [_ Hty]]]]]] := ptw_arr_op _ HPT _ _ Hop.
have [A0 [Hc Hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [cb' [Hwf Hd' Hcons Hcum]] := rmb_inversion_Const MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hc.
have E := PCUICGlobalEnv.declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) Hd')
  (declared_constant_to_gen (wfΣ := wfΣ) Hdecl); subst cb'.
have HcT : Σ ;;; Γ |-x tConst kn ui : (cst_type cb)@[ui] :=
  @typeg_Const _ cumulx Σ Γ kn ui cb Hwf Hd' Hcons.
have Hsp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hsp
  (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT HcT) Hcum.
by exists kint, cb, T; split; last constructor.
Qed.

Lemma camlprim_int_type kn op ui targs j a :
  pt_arr_op kn = Some op -> arr_int_pos op = Some j ->
  welltyped_x Σ Γ (mkApps (tConst kn ui) targs) -> nth_error targs (S j) = Some a ->
  exists kint cb A, [/\ ∥ Σ ;;; Γ |-x a : A ∥, ∥ ws_cumul_pb_x Conv Σ Γ (mkApps (tConst kint []) []) A ∥,
    declared_constant Σ kint cb, primitive_invariants primInt cb &
    primitive_constant Σ primInt = Some kint].
Proof.
move=> Hop Hj Hwt Ha.
have [kint [cb [T [Hk [Hty] [Hsp']]]]] := camlprim_arg_spine _ _ _ _ Hop Hwt.
have [_ [cbi [Hdi Hinvi]]] := ptw_arr_int _ HPT kint (ex_intro _ kn (ex_intro _ op Hop)) Hk.
have [Δ [na [R [Ecb HΔ]]]] := arr_cst_type_int _ _ _ _ _ Hty Hj.
rw Ecb PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn -(firstn_skipn (S j) targs)
  (nth_error_skipn_cons _ _ _ Ha) in Hsp'.
have Hlt : S j < #|targs| by apply/nth_error_Some; rw Ha.
have Hn : #|firstn (S j) targs| = context_assumptions (subst_instance ui Δ).
  by rw length_firstn context_assumptions_subst_instance HΔ; lia.
have [sub Hsp2] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) Γ (subst_instance ui Δ) _
  (firstn (S j) targs) _ T HPT Hn Hsp'.
have [A [HaA HIA]] := typing_spine_x_prod_arg Σ wfΣ Γ HPT _ _ _ _ _ _ Hsp2.
by exists kint, cbi, A; split => //; constructor.
Qed.

Lemma camlprim_arr_type kn op ui targs a :
  pt_arr_op kn = Some op -> op <> ArrOps.Arraymake ->
  welltyped_x Σ Γ (mkApps (tConst kn ui) targs) -> nth_error targs 1 = Some a ->
  exists cb A uk X, [/\ ∥ Σ ;;; Γ |-x a : A ∥, ∥ ws_cumul_pb_x Conv Σ Γ (mkApps (tConst pt_array uk) [X]) A ∥,
    declared_constant Σ pt_array cb, primitive_invariants primArray cb &
    primitive_constant Σ primArray = Some pt_array].
Proof.
move=> Hop Hmk Hwt Ha.
have [kint [cb [T [Hk [Hty] [Hsp']]]]] := camlprim_arg_spine _ _ _ _ Hop Hwt.
have [Hka [cba [Hda Hinva]]] := ptw_array _ HPT (ex_intro _ kn (ex_intro _ op Hop)).
have [Δ [na [uk [X [R [Ecb HΔ]]]]]] := arr_cst_type_arr _ _ _ _ Hty Hmk.
rw Ecb PCUICUnivSubst.subst_instance_it_mkProd_or_LetIn -(firstn_skipn 1 targs)
  (nth_error_skipn_cons _ _ _ Ha) in Hsp'.
have Hlt : 1 < #|targs| by apply/nth_error_Some; rw Ha.
have Hn : #|firstn 1 targs| = context_assumptions (subst_instance ui Δ).
  by rw length_firstn context_assumptions_subst_instance HΔ; lia.
have [sub Hsp2] := rmb_typing_spine_inv MB Σ (wfΣ := wfΣ) Γ (subst_instance ui Δ) _
  (firstn 1 targs) _ T HPT Hn Hsp'.
move: Hsp2 => /= Hsp2.
have [A [HaA HIA]] := typing_spine_x_prod_arg Σ wfΣ Γ HPT _ _ _ _ _ _ Hsp2.
by eexists cba, A, _, _; split; [constructor; exact: HaA|constructor; exact: HIA| | |].
Qed.

(** [int] and [array] are different constants. *)
Lemma int_not_array k cb cb' :
  declared_constant Σ k cb -> primitive_invariants primInt cb ->
  declared_constant Σ k cb' -> primitive_invariants primArray cb' -> False.
Proof.
move=> Hd [Ht _ _] Hd' [Ht' _ _].
by move: Ht; rw (VmInv.declared_constant_uniq _ _ _ _ _ Hd Hd') Ht'.
Qed.

(** A tested argument of a well-typed operation on arrays: not the bare
    function of a block of fixpoints, and, if not closure-like, an integer
    at the integer position and an array at the position of the array. *)
Lemma camlprim_tested_pos kn op ui A targs ts vs j v :
  pt_arr_op kn = Some op -> welltyped_x Σ Γ (mkApps (tConst kn ui) (A :: targs)) ->
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) targs ts -> Forall2 (denote Σ) vs ts ->
  j < arr_ntested op -> nth_error vs j = Some v ->
  (forall ρ defs i, v <> Vfix ρ defs i []) /\
  (~~ is_closure_val v ->
     if arr_int_pos op == Some j then exists i, v = Vint i else exists es d, v = Varr es d).
Proof.
move=> Hop Hwt Hr Hd Hj Hv.
have [t' [Ht' Hdv]] := Forall2_nth_error_Some _ _ Hd Hv.
have [a [Ha Hra]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ht' Hr.
have Hhas : pt_has_arr_op by exists kn, op.
case: (eqb_spec (arr_int_pos op) (Some j)) => Ei.
- have [kint [cb [A' [[HaA] [HIA] Hdi Hinvi Hk]]]] := camlprim_int_type _ _ _ _ _ _ Hop Ei Hwt Ha.
  have [H1 H2] := axiom_typed_val _ _ _ _ _ _ _ _ _ Hdi Hinvi HaA HIA Hra Hdv.
  split => // Hnc; case: (H2 Hnc) => [[i [-> _]]|[es [d [_ Hka]]]]; first by exists i.
  have [Hka' [cba [Hda Hinva]]] := ptw_array _ HPT Hhas.
  move: Hka; rw Hka' => -[Ek]; subst kint.
  by case: (int_not_array _ _ _ Hdi Hinvi Hda Hinva).
- have [Ej Hmk] : j = 0 /\ op <> ArrOps.Arraymake.
    clear -Hj Ei; case: op Hj Ei => /= Hj Ei; case: j Hj Ei => [|[|j]] /= Hj Ei;
      solve [lia | by exfalso; apply: Ei | by split; [|discriminate]].
  subst j.
  have [cba [A' [uk [X [[HaA] [HIA] Hda Hinva Hka]]]]] := camlprim_arr_type _ _ _ _ _ Hop Hmk Hwt Ha.
  have [H1 H2] := axiom_typed_val _ _ _ _ _ _ _ _ _ Hda Hinva HaA HIA Hra Hdv.
  split => // Hnc; case: (H2 Hnc) => [[i [_ Hki]]|[es [d [-> _]]]]; last by exists es, d.
  have [Hki' [cbi [Hdi Hinvi]]] := ptw_arr_int _ HPT _ Hhas Hki.
  by case: (int_not_array _ _ _ Hdi Hinvi Hda Hinva).
Qed.

(** The tested arguments of a well-typed operation on arrays: none is the
    bare function of a block of fixpoints (an [Infix_tag] pointer in the
    VM, whose [Is_accu] test is false), and if none is closure-like, the
    operation computes. *)
Lemma camlprim_tested kn op ui A targs ts vs :
  pt_arr_op kn = Some op -> #|targs| = ArrOps.arr_nargs op ->
  welltyped_x Σ Γ (mkApps (tConst kn ui) (A :: targs)) ->
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) targs ts -> Forall2 (denote Σ) vs ts ->
  Forall (fun v => forall ρ defs i, v <> Vfix ρ defs i []) (firstn (arr_ntested op) vs) /\
  (~~ existsb is_closure_val (firstn (arr_ntested op) vs) ->
     exists r, ArrOps.arr_eval val_int val_arr op vs = Some r).
Proof.
move=> Hop Hlen Hwt Hr Hd.
have P j v := camlprim_tested_pos _ _ _ _ _ _ _ j v Hop Hwt Hr Hd.
split.
  apply Forall_forall => v Hin; have [j Hj] := In_nth_error _ _ Hin.
  have Hlt : j < arr_ntested op.
    by move/nth_error_Some_length: (Hj); rw length_firstn; lia.
  exact: (P j v Hlt (nth_error_firstn _ _ _ _ _ Hj)).1.
have Hl : #|vs| = ArrOps.arr_nargs op by rw (Forall2_length Hd) -(Forall2_length Hr).
case: op Hop Hlen Hwt P Hl => Hop Hlen Hwt P Hl;
  case: vs Hd Hl P => [|v1 [|v2 [|v3 [|? ?]]]] //= Hd Hl P; rw ?andbT => Hnc.
all: rw ?orbF in Hnc.
- by have [_ /(_ Hnc) /= [i ->]] := P 0 v1 ltac:(lia) erefl; eexists.
- move: Hnc; rw negb_or => /andP [Hnc1 Hnc2].
  have [_ /(_ Hnc1) /= [es [d ->]]] := P 0 v1 ltac:(lia) erefl.
  by have [_ /(_ Hnc2) /= [i ->]] := P 1 v2 ltac:(lia) erefl; eexists.
- by have [_ /(_ Hnc) /= [es [d ->]]] := P 0 v1 ltac:(lia) erefl; eexists.
- move: Hnc; rw negb_or => /andP [Hnc1 Hnc2].
  have [_ /(_ Hnc1) /= [es [d ->]]] := P 0 v1 ltac:(lia) erefl.
  by have [_ /(_ Hnc2) /= [i ->]] := P 1 v2 ltac:(lia) erefl; eexists.
- by have [_ /(_ Hnc) /= [es [d ->]]] := P 0 v1 ltac:(lia) erefl; eexists.
- by have [_ /(_ Hnc) /= [es [d ->]]] := P 0 v1 ltac:(lia) erefl; eexists.
Qed.

End ArrArgs.

Section Typed.
Context {cf : checker_flags} `{PT : prim_table} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
(** The compiled bodies of the constants of [Σ] are code for their bodies
    (Denote.v). *)
Context (Hcc : ccode_sound Σ) (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v):
    the terms are typed in the extended system ([typing_x]). *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Local Abbreviation eval := (eval (ccode Σ)).
Local Abbreviation eval_args := (eval_args (ccode Σ)).
Local Abbreviation apply := (apply (ccode Σ)).
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation eval_args_ok := (eval_args_ok (ccode Σ)).
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation otr := (otr Σ).
Local Abbreviation denote := (denote Σ).
Local Abbreviation wt := (welltyped_x Σ Γ).
(** Short names for the facts of Denote.v on [⇝p*] and typing. *)
Local Abbreviation wtr := (@wt_redp_sq _ _ Σ wfΣ Γ HPT SR _ _).
Local Abbreviation r1p := (@sq_red1p _ Σ Γ _ _).
Local Abbreviation rcase := (redp_case_c_sq Σ Γ _ _ _ _ _).
Local Abbreviation rproj := (redp_proj_c_sq Σ Γ _ _ _).
Local Abbreviation rapps := (redp_mkApps_sq Σ Γ _ _ _ _).
Local Abbreviation rappf l := (@redp_mkApps_f_sq _ Σ Γ l _ _).

(** A block of a record type is not nested: a record has one constructor,
    so the tag of its blocks is 1 ([welltyped_proj_ctor]). This is what
    PROJ, which does not skip the field 0 of a nested block, relies on. *)
Lemma proj_tag_small p tc tag vs :
  wt (tProj p tc) -> denote (Vblock tag vs) tc -> tag < last_non_constant_constructor_tag.
Proof.
move=> Hwt Hd.
inversion Hd as [| | ind c u' pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
  try by rw /last_non_constant_constructor_tag; lia.
have [_ [Ec _]] := welltyped_proj_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ _ Hwt Hi.1.
rw Hi.2 Ec /ctor_tag /last_non_constant_constructor_tag /=.
by case: Nat.eqb => /=; lia.
Qed.

(** The array cases of [eval_ok_of_wt_gen]. *)
(* lot E *)
Lemma ok_of_wt_parray ρ args def vs vd :
  eval_args ρ args vs -> (forall ι ts σ m, margs Σ m ts args -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     eval_args_ok ρ args vs) ->
  eval ρ def vd -> (forall ι t σ, otr t def -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ok ρ def vd) ->
  (forall ι t σ, otr t (Lparray args def) -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ok ρ (Lparray args def) (Varr vs vd)).
Proof using wfΣ Hcc Hmk HPT MB SR CB.
move=> _ IHargs _ IHd ι t σ /otr_Lparray_inv [u [ty [d [l [Hs [Hlen [Hl Hd]]]]]]] Hρ Hc0 Hwt0.
have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
have [u' Eu] := inst_term_arr_lit ι u ty d l.
move: Hwt; rw Eu subst_arr_lit => /(wt_arr_lit Σ wfΣ Γ HPT) [Hwd Hwl].
rw -map_subst_inst in Hwl.
have [Hcd Hcl] : (ι = None \/ closedn #|σ| d) /\ (ι = None \/ forallb (closedn #|σ|) l).
  by case: Hc => [->|]; [split; left|rw closedn_arr_lit => /andP [/andP [? ?] _]; split; right].
exact: ok_parray (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Hl) Hρ Hcl Hwl) (IHd _ _ _ Hd Hρ Hcd Hwd).
Qed.

(* lot E *)
Lemma ok_of_wt_camlprim ρ kn u op p args vs r :
  eval_args ρ args vs -> (forall ι ts σ m, margs Σ m ts args -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     eval_args_ok ρ args vs) ->
  ~~ existsb is_closure_val (firstn (arr_ntested op) vs) ->
  ArrOps.arr_eval val_int val_arr op vs = Some r ->
  (forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ok ρ (Lcamlprim kn u op (p :: args)) (value_of_arr_res r)).
Proof using wfΣ Hcc Hmk HPT MB SR CB.
move=> _ IHargs Hnc Hev ι t σ /otr_Lcamlprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0.
case: targs Eargs Hs => [|tp targs] Eargs Hs; inversion Eargs as [|? ? ? ? Ep Eargs']; subst.
have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
move: Hwt; rw inst_term_mkApps subst_mkApps => Hwt.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
  by case: Hc => [->|]; [left|rw PCUICClosed.closedn_mkApps => /andP [_ /= /andP [_ ?]]; right].
exact: ok_camlprim (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs') Hρ Hcargs Hwargs') Hnc Hev.
Qed.

(** No tested argument of a well-typed operation on arrays is the function
    [i > 0] of a block of fixpoints, not applied: an [Infix_tag] pointer in
    the VM, on which [Is_accu] is false. *)
Lemma camlprim_tested_not_infix ρ kn u op p args vs ι t σ :
  eval_args ρ args vs -> otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ ρ σ ι ->
  (ι = None \/ closedn #|σ| t) -> wt (subst σ 0 (inst_term ι t)) ->
  Forall (fun v => forall ρ' defs i, v <> Vfix ρ' defs (S i) []) (firstn (arr_ntested op) vs).
Proof using wfΣ Hcc Hmk HPT MB SR CB.
move=> Hargs0 /otr_Lcamlprim_inv [targs [Hs [Hop [Hlen Eargs]]]] Hρ Hc0 Hwt0.
have [_ [S2 _]] := eval_sound_gen Σ wfΣ Γ Hcc Hmk HPT.
case: targs Eargs Hs Hlen => [|tp targs] Eargs Hs Hlen; inversion Eargs as [|? ? ? ? Ep Eargs']; subst.
have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
have [ui Eui] : exists ui, inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn ui.
  by clear; case: ι => [w|]; eexists.
move: Hwt; rw inst_term_mkApps Eui subst_mkApps => Hwt.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
  by case: Hc => [->|]; [left|rw PCUICClosed.closedn_mkApps => /andP [_ /= /andP [_ ?]]; right].
have [ts' [D [Hargs [Hvs' HD]]]] := S2 _ _ _ Hargs0 _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs') Hρ Hcargs Hwargs'.
have Hvs : Forall2 denote vs ts'.
  by apply: dargs_nodead Hvs' _ => i _; case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
rw map_subst_inst in Hargs.
have [H _] := camlprim_tested Σ wfΣ HPT Γ kn op ui (subst0 σ (inst_term ι tp))
  (map (subst0 σ) (map (inst_term ι) targs)) _ _ Hop ltac:(by rw !length_map; case: Hlen) Hwt Hargs Hvs.
exact: (Forall_impl H (fun v Hv ρ' defs i => Hv ρ' defs (S i))).
Qed.
(* lot E *)
Lemma ok_of_wt_camlprim_accu ρ kn u u' op p args vp vs :
  eval ρ p vp -> (forall ι t σ, otr t p -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ok ρ p vp) ->
  eval_args ρ args vs -> (forall ι ts σ m, margs Σ m ts args -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     eval_args_ok ρ args vs) ->
  existsb is_closure_val (firstn (arr_ntested op) vs) ->
  u <> [] -> ccode Σ kn = Some BCconstant -> inst_eval (cur_inst ρ) u = Some u' ->
  (forall ι t σ, otr t (Lcamlprim kn u op (p :: args)) -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ok ρ (Lcamlprim kn u op (p :: args)) (Vaccu (Aconst kn) (Vuinst u' :: vp :: vs))).
Proof using wfΣ Hcc Hmk HPT MB SR CB.
move=> _ IHp Hargs0 IHargs Hnc Hne Hk Hu ι t σ Ht Hρ Hc0 Hwt0.
have Hnf := camlprim_tested_not_infix _ _ _ _ _ _ _ _ _ _ Hargs0 Ht Hρ Hc0 Hwt0.
move: Ht => /otr_Lcamlprim_inv [targs [Hs [Hop [_ Eargs]]]].
case: targs Eargs Hs => [|tp targs] Eargs Hs; inversion Eargs as [|? ? ? ? Ep Eargs']; subst.
have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
move: Hwt; rw inst_term_mkApps subst_mkApps => Hwt.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
have [Hcp Hcargs] : (ι = None \/ closedn #|σ| tp) /\ (ι = None \/ forallb (closedn #|σ|) targs).
  by case: Hc => [->|]; [split; left|rw PCUICClosed.closedn_mkApps => /andP [_ /= /andP [? ?]]; split; right].
exact: ok_camlprim_accu (IHp _ _ _ Ep Hρ Hcp Hwp)
  (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs') Hρ Hcargs Hwargs') Hnc Hnf Hne Hk Hu.
Qed.

(** [eval_ok], by mutual induction on the evaluation, for code run in any
    universe instance ([inst_env]); the motives are the hypotheses of
    [Denote.eval_sound_gen], whose conclusions keep the subterms well
    typed. Forcing happens under a match or a projection. *)
Lemma eval_ok_of_wt_gen :
  (forall ρ l v, eval ρ l v ->
     forall ι t σ, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ok ρ l v) /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ι ts σ m, margs Σ m ts ls -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     eval_args_ok ρ ls vs) /\
  (forall f vs v, apply f vs v ->
     (forall t ts D d, denote f t -> dargs Σ D vs ts ->
        (forall i, D i -> vdead f i) -> (forall i, D i -> denote (Vint (tag_int 0)) d) ->
        wt (mkApps t ts) -> apply_ok f vs v) /\
     (forall n b u t, f = Vclos [] n b -> vs = [Vuinst u] -> lam_like Σ (n - 1) t ->
        otr (mkApps (lift0 (n - 1) t) (rels (n - 1))) b -> closedn 0 t ->
        wt (subst_instance (Instance.of_level_instance u) t) -> apply_ok f vs v)) /\
  (forall v w, force (ccode Σ) v w ->
     forall t, denote v t ->
     (forall ci p brs, wt (tCase ci p t brs) -> force_ok (ccode Σ) v w) /\
     (forall p, wt (tProj p t) -> force_ok (ccode Σ) v w)).
Proof.
  have [S1 [S2 [S3 S4]]] := eval_sound_gen Σ wfΣ Γ Hcc Hmk HPT.
  apply: eval_apply_mut.
  - (* Lrel *)
    by move=> {}ρ n {}v Hn *; exact: ok_rel.
  - (* Llam *)
    by move=> *; exact: ok_lam.
  - (* Lapp *)
    move=> {}ρ f args vf vs {}v Hargs0 IHargs Hfv IHf Happ0 IHapp ι t σ Ht Hρ Hc0 Hwt0.
    have [h [targs [m [Hs [Eh [Eargs HDm]]]]]] :
      exists h targs m, sred Σ t (mkApps h targs) /\ otr h f /\ margs Σ m targs args /\
        exists d, forall D : nat -> bool, (forall i, D i -> mask_keep m i = false) ->
          (forall i, D i -> vdead vf i) /\ (forall i, D i -> denote (Vint (tag_int 0)) d).
    { case/otr_Lapp_inv_gen: Ht => [[h [targs [Hs [_ [Eh Eargs]]]]]|
        [kn [kn' [uc [m [lb [targs [Hs [Ef [Hk [Ec [_ Hm]]]]]]]]]]]].
      + exists h, targs, []; do 3 (split; first by [|exact: margs_of_Forall2]).
        by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
      + subst f; exists (tConst kn (Instance.of_level_instance uc)), targs, m; split => //.
        split; first exact: (o_red _ _ _ _ Hk (o_const _ _ _)).
        split => //.
        case: Hmk => [Hnm|[d Hd]].
        * have Em := Hnm _ _ _ Ec; subst m.
          by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
        * exists d => D HD; split => i Hi; last exact: Hd.
          exact: mask_vdead Hfv Ec (HD i Hi). }
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_mkApps subst_mkApps => Hwt.
    have [Hwh Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    have [Hch Hcargs] : (ι = None \/ closedn #|σ| h) /\ (ι = None \/ forallb (closedn #|σ|) targs).
      by case: Hc => [->|]; [split; left|rw PCUICClosed.closedn_mkApps => /andP [? ?]; split; right].
    rw -map_subst_inst in Hwargs.
    have [ts' [D [Hargs [Hvs HD]]]] := S2 _ _ _ Hargs0 _ _ _ _ Eargs Hρ Hcargs Hwargs.
    have [tf [Hf Hdf]] := S1 _ _ _ Hfv _ _ _ Eh Hρ Hch Hwh.
    rw map_subst_inst in Hargs.
    have Hred : ∥ Σ ;;; Γ |- mkApps (subst σ 0 (inst_term ι h)) (map (subst σ 0) (map (inst_term ι) targs))
                  ⇝p* mkApps tf ts' ∥ by apply: rapps.
    have [d HDd] := HDm.
    have [HD1 HD2] := HDd D HD.
    exact: ok_app (IHargs _ _ _ _ Eargs Hρ Hcargs Hwargs) (IHf _ _ _ Eh Hρ Hch Hwh)
      (IHapp.1 _ _ _ _ Hdf Hvs HD1 HD2 (wtr Hwt Hred)).
  - (* Lint *)
    by move=> *; exact: ok_int.
  - (* Lmakeblock *)
    move=> {}ρ tag args vs _ IHargs ι t σ
      /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_mkApps subst_mkApps !map_app.
    have [u' ->] := inst_term_construct ι ind c u => Hwt.
    have Hwargs : Forall wt (map (subst σ 0 ∘ inst_term ι) targs).
      move: Hwt => /(welltyped_mkApps_inv _ wfΣ _ HPT) [_ /Forall_app [_]].
      by rw map_subst_inst.
    have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
      by case: Hc => [->|]; [left|rw PCUICClosed.closedn_mkApps forallb_app => /andP [_ /andP [_ ?]]; right].
    exact: ok_makeblock (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs).
  - (* Lcase on a constant constructor *)
    move=> {}ρ ci pt sc brs tag b {}v Hsc0 IHsc Hnth _ IHb ι t σ Ht Hρ Hc0 Hwt0.
    have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
      case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
    have [tc [Hcr Hdc]] := S1 _ _ _ Hsc0 _ _ _ Ec Hρ Hcsc Hws.
    have [tb [Eb Hcbr Hwb]] :=
      case_int_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ Ei Hnpar Elbs Ebr Hcb (Hwc _ Hcr) Hdc Hnth.
    exact: ok_case_int (IHsc _ _ _ Ec Hρ Hcsc Hws) Hnth (IHb _ _ _ Eb Hρ Hcbr Hwb).
  - (* Lcase on a block *)
    move=> {}ρ ci pt sc brs tag vs ids b {}v Hsc0 IHsc Htag0 Hnth _ IHb ι t σ Ht Hρ Hc0 Hwt0.
    have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
      case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
    have [tc [Hcr Hdc]] := S1 _ _ _ Hsc0 _ _ _ Ec Hρ Hcsc Hws.
    have [tb [ts [Eb Hvs Hok Hcbr Hwb]]] :=
      case_block_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Ei Hnpar Elbs Ebr Hcb (Hwc _ Hcr) Hdc Htag0 Hnth.
    have Hρ' : inst_env Σ (List.rev vs ++ ρ) (List.rev ts ++ σ) ι.
      by apply: inst_env_app Hρ; apply: Forall2_rev.
    exact: ok_case_block (IHsc _ _ _ Ec Hρ Hcsc Hws) Htag0 Hnth Hok (IHb _ _ _ Eb Hρ' Hcbr Hwb).
  - (* Lcase on an accumulator *)
    move=> {}ρ ci pt sc brs a args _ IHsc ι t σ Ht Hρ Hc0 Hwt0.
    have [p [c [tbrs [mib [oib [lbs [cs [bs [_ [Ec Hcsc _ Hws _]]]]]]]]]] :=
      case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0.
    exact: ok_case_accu (IHsc _ _ _ Ec Hρ Hcsc Hws).
  - (* Lsort *)
    by move=> {}ρ s0 Hs *; exact: ok_sort.
  - (* Lsort with the current instance *)
    by move=> {}ρ s0 u0 Hi Hcl *; exact: ok_sort_inst.
  - (* Lind *)
    by move=> *; exact: ok_inductive.
  - (* Lind with an instance *)
    by move=> {}ρ ind u u' Hu Hi *; exact: ok_inductive_inst.
  - (* Lprod: the codomain is a closure, the domain is evaluated *)
    move=> {}ρ dom codom vd vc _ IHd Hcod _ ι t σ
      /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA [Ec [Hn [HB Hb]]]]]]]]]] Hρ Hc0 Hwt0; subst codom.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_prod => Hwt.
    have Hcod' := Hcod; inversion Hcod'; subst.
    have HcA : ι = None \/ closedn #|σ| A by case: Hc => [->|/= /andP [? _]]; [left|right].
    exact: ok_prod (IHd _ _ _ EA Hρ HcA (welltyped_prod_dom _ wfΣ _ HPT _ _ _ Hwt)) (ok_lam _ _ _).
  - (* Llet: the definition is evaluated, then the body *)
    move=> {}ρ na d b vd {}v Hd0 IHd _ IHb ι t σ
      /otr_Llet_inv [t1 [a [u [Hs [Hsp [Ea Eb]]]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    have Hsp' := let_split_inst_term ι _ _ _ Hsp.
    have Hwa : wt (subst σ 0 (inst_term ι a)) := let_split_wt Σ wfΣ Γ (MB := MB) HPT _ _ _ _ Hsp' Hwt.
    have [Hca Hcu] : (ι = None \/ closedn #|σ| a) /\ (ι = None \/ closedn (S #|σ|) u).
      by case: Hc => [->|/(let_split_closedn _ _ _ _ Hsp) [? ?]]; [split; left|split; right].
    have [a' [Ha' Hda]] := S1 _ _ _ Hd0 _ _ _ Ea Hρ Hca Hwa.
    have [_ Hwb] := let_split_sound Σ wfΣ Γ HPT _ _ _ _ _ Hsp' Hwt Ha'.
    have Hρ' : inst_env Σ (vd :: ρ) (a' :: σ) ι.
      exact: (inst_env_app _ [vd] [a'] _ _ _ (Forall2_cons _ _ Hda (Forall2_nil _)) Hρ).
    exact: ok_let (IHd _ _ _ Ea Hρ Hca Hwa) (IHb _ _ _ Eb Hρ' Hcu Hwb).
  - (* Lval *)
    by move=> *; exact: ok_val.
  - (* Lfix *)
    by move=> *; exact: ok_fix.
  - (* Lproj on a block *)
    move=> {}ρ p c tag vs {}v Hc0' IHc Hnth ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_proj => Hwt.
    have Hws : wt (subst σ 0 (inst_term ι tc0)) := welltyped_proj_scrut _ wfΣ _ (MB := MB) HPT _ _ Hwt.
    have [tc [Hc' Hdc]] := S1 _ _ _ Hc0' _ _ _ Ec Hρ Hc Hws.
    have Hred : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc ∥ by apply: rproj.
    exact: ok_proj (IHc _ _ _ Ec Hρ Hc Hws) (proj_tag_small _ _ _ _ (wtr Hwt Hred) Hdc) Hnth.
  - (* Lproj on an accumulator *)
    move=> {}ρ p c a args _ IHc ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_proj => Hwt.
    exact: ok_proj_accu (IHc _ _ _ Ec Hρ Hc (welltyped_proj_scrut _ wfΣ _ (MB := MB) HPT _ _ Hwt)).
  - (* Lcofix *)
    by move=> *; exact: ok_cofix.
  - (* Lcase on a cofixpoint forced to a constant constructor *)
    move=> {}ρ ci pt sc brs ρc defs i args tag b {}v Hsc0 IHsc Hf0 IHf Hnth _ IHb ι t σ Ht Hρ Hc0 Hwt0.
    have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
      case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
    have [tc0 [Hcr Hdc0]] := S1 _ _ _ Hsc0 _ _ _ Ec Hρ Hcsc Hws.
    have Hwc0 := Hwc _ Hcr.
    have [tc [Hfc Hdc]] := (S4 _ _ Hf0 _ Hdc0).1 _ _ _ Hwc0.
    have Hwc' := wtr Hwc0 Hfc.
    have [tb [Eb Hcbr Hwb]] :=
      case_int_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ Ei Hnpar Elbs Ebr Hcb Hwc' Hdc Hnth.
    exact: ok_case_cofix_int (IHsc _ _ _ Ec Hρ Hcsc Hws) ((IHf _ Hdc0).1 _ _ _ Hwc0) Hnth
      (IHb _ _ _ Eb Hρ Hcbr Hwb).
  - (* Lcase on a cofixpoint forced to a block *)
    move=> {}ρ ci pt sc brs ρc defs i args tag vs ids b {}v Hsc0 IHsc Hf0 IHf Htag0 Hnth _ IHb
      ι t σ Ht Hρ Hc0 Hwt0.
    have [p [c [tbrs [mib [oib [lbs [cs [bs [[Ebrs Ei Hnpar Elbs Ebr] [Ec Hcsc Hcb Hws Hwc]]]]]]]]]] :=
      case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0; subst brs.
    have [tc0 [Hcr Hdc0]] := S1 _ _ _ Hsc0 _ _ _ Ec Hρ Hcsc Hws.
    have Hwc0 := Hwc _ Hcr.
    have [tc [Hfc Hdc]] := (S4 _ _ Hf0 _ Hdc0).1 _ _ _ Hwc0.
    have Hwc' := wtr Hwc0 Hfc.
    have [tb [ts [Eb Hvs Hok Hcbr Hwb]]] :=
      case_block_branch Σ wfΣ HPT Γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Ei Hnpar Elbs Ebr Hcb Hwc' Hdc Htag0 Hnth.
    have Hρ' : inst_env Σ (List.rev vs ++ ρ) (List.rev ts ++ σ) ι.
      by apply: inst_env_app Hρ; apply: Forall2_rev.
    exact: ok_case_cofix_block (IHsc _ _ _ Ec Hρ Hcsc Hws) ((IHf _ Hdc0).1 _ _ _ Hwc0) Htag0 Hnth Hok
      (IHb _ _ _ Eb Hρ' Hcbr Hwb).
  - (* Lcase on a cofixpoint forced to an accumulator *)
    move=> {}ρ ci pt sc brs ρc defs i args a aargs Hsc0 IHsc Hf0 IHf ι t σ Ht Hρ Hc0 Hwt0.
    have [p [c [tbrs [mib [oib [lbs [cs [bs [_ [Ec Hcsc _ Hws Hwc]]]]]]]]]] :=
      case_inv Σ wfΣ HPT Γ _ _ _ _ _ _ _ Ht Hc0 Hwt0.
    have [tc0 [Hcr Hdc0]] := S1 _ _ _ Hsc0 _ _ _ Ec Hρ Hcsc Hws.
    exact: ok_case_cofix_accu (IHsc _ _ _ Ec Hρ Hcsc Hws) ((IHf _ Hdc0).1 _ _ _ (Hwc _ Hcr)).
  - (* Lproj on a cofixpoint forced to a block *)
    move=> {}ρ p c ρc defs i args tag vs {}v Hc1 IHc Hf0 IHf Hnth ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_proj => Hwt.
    have Hws : wt (subst σ 0 (inst_term ι tc0)) := welltyped_proj_scrut _ wfΣ _ (MB := MB) HPT _ _ Hwt.
    have [tc1 [Hr1 Hdc1]] := S1 _ _ _ Hc1 _ _ _ Ec Hρ Hc Hws.
    have Hred1 : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc1 ∥ by apply: rproj.
    have Hwc1 := wtr Hwt Hred1.
    have [tc [Hfc Hdc]] := (S4 _ _ Hf0 _ Hdc1).2 _ Hwc1.
    exact: ok_proj_cofix (IHc _ _ _ Ec Hρ Hc Hws) ((IHf _ Hdc1).2 _ Hwc1)
      (proj_tag_small _ _ _ _ (wtr Hwc1 Hfc) Hdc) Hnth.
  - (* Lproj on a cofixpoint forced to an accumulator *)
    move=> {}ρ p c ρc defs i args a aargs Hc1 IHc Hf0 IHf ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_proj => Hwt.
    have Hws : wt (subst σ 0 (inst_term ι tc0)) := welltyped_proj_scrut _ wfΣ _ (MB := MB) HPT _ _ Hwt.
    have [tc1 [Hr1 Hdc1]] := S1 _ _ _ Hc1 _ _ _ Ec Hρ Hc Hws.
    have Hred1 : ∥ Σ ;;; Γ |- tProj p (subst σ 0 (inst_term ι tc0)) ⇝p* tProj p tc1 ∥ by apply: rproj.
    exact: ok_proj_cofix_accu (IHc _ _ _ Ec Hρ Hc Hws) ((IHf _ Hdc1).2 _ (wtr Hwt Hred1)).
  - (* Lconst, defined: delta, then the evaluation of the body *)
    move=> {}ρ kn mask b {}v Hkn _ IHb ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt0.
    have [_ [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc Hwt0.
    move: Hwt; rw inst_term_const0 => Hwt.
    have [decl [body [Hdecl [Hbody [Hu Hb]]]]] := Hcc.1 _ _ _ Hkn.
    have Hδ : ∥ Σ ;;; Γ |- tConst kn [] ⇝p* body ∥.
      have Hd : red1 Σ Γ (tConst kn []) (subst_instance [] body) by exact: (@red_delta _ _ _ _ _ Hdecl [] Hbody).
      by apply: r1p; move: Hd; rw Hu.
    have Hwb : wt (subst [] 0 (inst_term None body)).
      by rw subst_empty; apply: wtr Hwt Hδ.
    exact: ok_const Hkn (IHb None _ _ Hb (Forall2_nil _) (or_introl erefl) Hwb).
  - (* Lconst, without compiled body *)
    by move=> {}ρ kn Hkn *; exact: ok_const_accu.
  - (* Lconst, polymorphic: the closure of the body applied to the instance *)
    move=> {}ρ kn u mask b vf u' {}v Hne Hkn Hvf _ Hu0 _ IHapp ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt0.
    have [_ [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc Hwt0.
    have Hu := Hu0.
    move: Hu Hwt; rw (inst_env_cur _ _ _ _ Hρ) => Hu; rw (inst_term_const _ _ _ _ Hu) => Hwt.
    have [decl [body [names [cstrs [Hdecl [Hbody [_ [_ Hb]]]]]]]] := Hcc.2 _ _ _ _ Hkn.
    have Hδ : ∥ Σ ;;; Γ |- subst σ 0 (tConst kn (Instance.of_level_instance u')) ⇝p*
                 subst_instance (Instance.of_level_instance u') body ∥.
      by apply: r1p; exact: (@red_delta _ _ _ _ _ Hdecl _ Hbody).
    have Hcb : closedn 0 body by exact: PCUICClosedTyp.declared_constant_closed_body wfΣ Hdecl Hbody.
    have Hwb := wtr Hwt Hδ.
    have Okvf : eval_ok [] (mkLlam [anonR] b) vf.
      by case: (mkLlam1_cases b) (Hvf) => [[ids [b' [Eb ->]]]|->] Hvf'; inversion Hvf'; subst; exact: ok_lam.
    apply: ok_const_inst Hne Hkn Okvf Hu0 _.
    case: (mkLlam1_cases b) Hvf => [[ids [b' [Eb ->]]]|->] Hvf; inversion Hvf; subst.
    + have [Hn E] := otr_Llam_inv _ _ _ _ Hb.
      have Hl := otr_Llam_like _ _ _ _ Hb.
      by apply: (IHapp.2 (S #|ids|) b' u' body) => //; rw /= Nat.sub_0_r.
    + by apply: (IHapp.2 1 b u' body) => //=; [exact: ll_zero | rw lift0_p].
  - (* Lconst with an instance, without compiled body *)
    by move=> {}ρ kn u u' Hu Hkn Hi *; exact: ok_const_accu_inst.
  - (* Luint *)
    by move=> *; exact: ok_uint.
  - (* Lprim on primitive integers *)
    move=> {}ρ kn op args xs r _ IHargs Hev ι t σ
      /otr_Lprim_inv [targs [Hs [Hop [Hlen Eargs]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_mkApps inst_term_const0 subst_mkApps -map_subst_inst => Hwt.
    have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
      by case: Hc => [->|]; [left|rw PCUICClosed.closedn_mkApps => /andP [_ ?]; right].
    exact: ok_prim (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs) Hev.
  - (* Lprim, fallback *)
    move=> {}ρ kn op args vs _ IHargs Hni Hk ι t σ
      /otr_Lprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0.
    have [Hc [Hwt _]] := sred_inst_wt Σ wfΣ Γ HPT _ _ _ _ Hs Hc0 Hwt0.
    move: Hwt; rw inst_term_mkApps inst_term_const0 subst_mkApps -map_subst_inst => Hwt.
    have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
      by case: Hc => [->|]; [left|rw PCUICClosed.closedn_mkApps => /andP [_ ?]; right].
    exact: ok_prim_accu (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs) Hni Hk.
  - exact: ok_of_wt_parray.
  - exact: ok_of_wt_camlprim.
  - exact: ok_of_wt_camlprim_accu.
  - (* no arguments *)
    by move=> *; exact: ok_args_nil.
  - (* arguments *)
    move=> {}ρ l0 ls v0 vs He0 IHl _ IHls ι ts σ m [Hlen Hm] Hρ Hc Hwts.
    case: ts Hlen Hm Hc Hwts => [//|t0 ts0] [Hlen] Hm Hc Hwts.
    inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
    have [Hc0 Hcs] : (ι = None \/ closedn #|σ| t0) /\ (ι = None \/ forallb (closedn #|σ|) ts0).
      by case: Hc => [->|/= /andP [? ?]]; [split; left|split; right].
    have Etl : forall i, mask_keep (tl m) i = mask_keep m (S i) by case: (m) => [|? ?] [|?].
    have Hmt : margs Σ (tl m) ts0 ls.
      by split => // i a l Ha Hl; rw Etl; exact: Hm (S i) a l Ha Hl.
    apply: ok_args_cons; last exact: IHls _ _ _ _ Hmt Hρ Hcs Hwts0.
    case: (Hm 0 t0 l0 erefl erefl) => [Et0|[_ El0]]; first exact: IHl _ _ _ Et0 Hρ Hc0 Hwt0.
    by subst l0; inversion He0; exact: ok_int.
  - (* exact application of a closure *)
    move=> {}ρ n b vs {}v Hne Hlen Hev IHb; split; last first.
      move=> n0 b0 u t0 [Eρ En Eb] Evs Hl Hb0 Hc Hw; subst ρ n0 b0 vs.
      move: Hlen => /= Hn; subst n; rw /= lift0_p in Hb0.
      exact: ok_apply_exact Hne erefl
        (IHb (Some u) t0 [] Hb0 (inst_env_nil Σ u) (or_intror Hc) ltac:(by rw subst_empty)).
    move=> t ts D d Hden Hvs HD Hd Hwt; subst n.
    apply: ok_apply_exact Hne erefl _.
    have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
    have [σ' [M [Hρ' [HM [HcM EM]]]]] :=
      clos_exact_junk_gen _ _ _ _ _ _ _ _ _ _ d Hρ Hc0 Hb erefl Hvs HD Hd.
    rw -EM in Hwt.
    exact: IHb _ _ _ HM Hρ' HcM Hwt.
  - (* partial application of a closure *)
    move=> {}ρ n b vs Hne Hlt; split; first by move=> *; exact: ok_apply_partial.
    by move=> *; exact: ok_apply_partial.
  - (* over-application of a closure *)
    move=> {}ρ n b vs1 vs2 v1 {}v Hne1 Hlen Hne2 Hev1 IHb Happ0 IHapp; split; last first.
      move=> n0 b0 u t0 _ /(f_equal (@length _)); rw length_app /=.
      by case: vs1 vs2 Hne1 Hne2 {Hlen Hev1 IHb Happ0 IHapp} => [|? ?] [|? ?] //= _ _; lia.
    move=> t ts D d Hden Hvs HD Hd.
    have [ts1 [ts2 [Ets [Hvs1 Hvs2']]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt.
    have Hvs2 : Forall2 denote vs2 ts2.
      apply: dargs_nodead Hvs2' _ => i _; case ED: (D (#|vs1| + i)) => //.
      by move: (HD _ ED) => /= /andP [/Nat.ltb_spec0]; lia.
    have HD1 : forall i, D i -> vdead (Vclos ρ n b) i by [].
    have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
    move: Hwt; rw mkApps_app => Hwt.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    have [Okb [t1 [Ht1 Hd1]]] : eval_ok (List.rev vs1 ++ ρ) b v1 /\ exists t1,
        ∥ Σ ;;; Γ |- mkApps (subst σ0 0 (inst_term ι t0)) ts1 ⇝p* t1 ∥ /\ denote v1 t1.
    { have [σ' [M [Hρ' [HM [HcM EM]]]]] :=
        clos_exact_junk_gen _ _ _ _ _ _ _ _ _ _ d Hρ Hc0 Hb Hlen Hvs1 HD1 Hd.
      rw -EM in Hwt1 *.
      by split; [exact: IHb _ _ _ HM Hρ' HcM Hwt1 | exact: S1 _ _ _ Hev1 _ _ _ HM Hρ' HcM Hwt1]. }
    have Hred2 := rappf ts2 Ht1.
    exact: ok_apply_over Hne1 Hlen Hne2 Okb (IHapp.1 _ _ (fun _ => false) d Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H)) (wtr Hwt Hred2)).
  - (* application of an accumulator *)
    move=> a args vs Hne; split; last by move=> ? ? ? ?; discriminate.
    by move=> *; exact: ok_apply_accu.
  - (* partial application of a fixpoint *)
    move=> {}ρ defs i args vs d Hne Hd Hle; split; last by move=> ? ? ? ?; discriminate.
    by move=> *; exact: ok_apply_fix_partial Hne Hd Hle.
  - (* a fixpoint stuck on an accumulator *)
    move=> {}ρ defs i args vs d a aargs Hne Hd Hnth; split; last by move=> ? ? ? ?; discriminate.
    by move=> *; exact: ok_apply_fix_accu Hne Hd Hnth.
  - (* unfolding of a fixpoint, with exactly as many arguments as its body *)
    move=> {}ρ defs i args vs d ids b vr {}v Hne Hd Hbody Hnth Hctor Hlen Hev IHb;
      split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden Hdv HD Hdd Hwt.
    move: Hdv => /dargs_nodead Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hl0 [Hb Hall]]]]]]]]] :=
      fix_unfold_red_gen Σ wfΣ Γ HPT _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
    pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : inst_env Σ (List.rev (args ++ vs) ++ fix_env ρ defs) (List.rev ts' ++ σ') ι.
      by apply: inst_env_app Hσ'; apply: Forall2_rev.
    have Hc' : ι = None \/ closedn #|List.rev ts' ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
      case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
    rw -subst_saturate_inst Hn' in Hwt'.
    exact: ok_apply_fix_exact Hne Hd Hbody Hnth Hctor Hlen (IHb _ _ _ Hb Hρ' Hc' Hwt').
  - (* unfolding of a fixpoint, with fewer arguments than its body *)
    move=> {}ρ defs i args vs d ids b vr Hne Hd Hbody Hnth Hctor Hlt; split; last by move=> ? ? ? ?; discriminate.
    by move=> *; exact: ok_apply_fix_grab Hne Hd Hbody Hnth Hctor Hlt.
  - (* unfolding of a fixpoint, with more arguments than its body *)
    move=> {}ρ defs i args vs vs1 vs2 d ids b vr v1 {}v Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2
      Hev1 IHb Happ0 IHapp; split; last by move=> ? ? ? ?; discriminate.
    move=> t ts D d0 Hden Hdv HD Hdd Hwt.
    move: Hdv => /dargs_nodead Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hl0 [Hb Hall]]]]]]]]] :=
      fix_unfold_red_gen Σ wfΣ Γ HPT _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
    pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
    move: Hall; rw Heq => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
    have Hn' : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have Hρ' : inst_env Σ (List.rev vs1 ++ fix_env ρ defs) (List.rev ts1 ++ σ') ι.
      by apply: inst_env_app Hσ'; apply: Forall2_rev.
    have Hc' : ι = None \/ closedn #|List.rev ts1 ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
      case: Hc0 => [->|Hc0]; [by left|right].
      rw length_app List.length_rev Hn' Hlen1; exact: closedn_lift_rels.
    rw mkApps_app in Hwt'.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt'.
    rw -subst_saturate_inst Hn' Hlen1 in Hwt1.
    have [t1 [Ht1 Hd1]] := S1 _ _ _ Hev1 _ _ _ Hb Hρ' Hc' Hwt1.
    rw -Hlen1 -Hn' subst_saturate_inst in Ht1.
    have Hred2 := rappf ts2 Ht1.
    exact: ok_apply_fix_over Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2 (IHb _ _ _ Hb Hρ' Hc' Hwt1)
      (IHapp.1 _ _ (fun _ => false) d0 Hd1 (dargs_Forall2 _ _ _ Hvs2)
        (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H)) (wtr Hwt' Hred2)).
  - (* application of a cofixpoint: accumulation *)
    move=> {}ρ defs i args vs ty0 bd0 ids0 b0 Hne Hd0 Hb0 Hle; split; last by move=> ? ? ? ?; discriminate.
    by move=> *; exact: ok_apply_cofix Hne Hd0 Hb0 Hle.
  - (* forcing a value that is not a cofixpoint *)
    by move=> v Hv t Hd; split => *; exact: ok_force_done.
  - (* forcing a cofixpoint *)
    move=> {}ρ defs i args ty bd ids b {}v w Hd Hbody Hlen Hev IHb Hf0 IHf t Hden.
    have [ι [mfix' [narg [σ' [t0 [ts' [Et [Hunf [Hσ' [Hc0 [Hb Hall]]]]]]]]]]] :=
      cofix_unfold_gen Σ _ _ _ _ _ _ _ _ _ Hden Hd Hbody; subst t.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : inst_env Σ (List.rev args ++ cofix_env ρ defs) (List.rev ts' ++ σ') ι.
      by apply: inst_env_app Hσ'; apply: Forall2_rev.
    have Hc' : ι = None \/ closedn #|List.rev ts' ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
      case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
    have E : subst (List.rev ts' ++ σ') 0 (inst_term ι (mkApps (lift0 #|ids| t0) (rels #|ids|))) =
             mkApps (subst σ' 0 (inst_term ι t0)) ts' by rw -Hn' subst_saturate_inst.
    split => [ci p brs Hwt|p Hwt].
    + have Hstep : Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix' i) ts') brs ⇝
                     tCase ci p (mkApps (subst σ' 0 (inst_term ι t0)) ts') brs by exact: red_cofix_case Hunf.
      have Hwt1 := wtr Hwt (r1p Hstep).
      pose proof (welltyped_case_scrut _ wfΣ _ (MB := MB) HPT _ _ _ _ Hwt1) as Hws.
      rw -E in Hws.
      have [t1 [Ht1 Hd1]] := S1 _ _ _ Hev _ _ _ Hb Hρ' Hc' Hws.
      rw E in Ht1.
      exact: ok_force_cofix Hd Hbody Hlen (IHb _ _ _ Hb Hρ' Hc' Hws) ((IHf _ Hd1).1 _ _ _ (wtr Hwt1 (rcase Ht1))).
    + have Hstep : Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix' i) ts') ⇝
                     tProj p (mkApps (subst σ' 0 (inst_term ι t0)) ts') by exact: red_cofix_proj Hunf.
      have Hwt1 := wtr Hwt (r1p Hstep).
      pose proof (welltyped_proj_scrut _ wfΣ _ (MB := MB) HPT _ _ Hwt1) as Hws.
      rw -E in Hws.
      have [t1 [Ht1 Hd1]] := S1 _ _ _ Hev _ _ _ Hb Hρ' Hc' Hws.
      rw E in Ht1.
      exact: ok_force_cofix Hd Hbody Hlen (IHb _ _ _ Hb Hρ' Hc' Hws) ((IHf _ Hd1).2 _ (wtr Hwt1 (rproj Ht1))).
Qed.

(** [eval_ok_of_wt_all] for code run in an instance ([inst_env]), closed
    by its substitution there. *)
Lemma eval_ok_of_wt_inst_all :
  (forall ρ l v, eval ρ l v ->
     forall t σ ι, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) ->
     eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t) ⇝p* t' ∥ /\ denote v t') /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ts σ ι m, margs Σ m ts ls ->
     inst_env Σ ρ σ ι -> (ι = None \/ forallb (closedn #|σ|) ts) ->
     Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
     eval_args_ok ρ ls vs /\
     exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0 ∘ inst_term ι) ts) ts' /\
                 dargs Σ D vs ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  (forall f vs v, apply f vs v ->
     forall t ts D d, denote f t -> dargs Σ D vs ts ->
     (forall i, D i -> vdead f i) -> (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     apply_ok f vs v /\ exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝p* t' ∥ /\ denote v t') /\
  (forall v w, force (ccode Σ) v w ->
     forall t, denote v t ->
     (forall ci p brs, wt (tCase ci p t brs) ->
        force_ok (ccode Σ) v w /\
        exists t', ∥ Σ ;;; Γ |- tCase ci p t brs ⇝p* tCase ci p t' brs ∥ /\ denote w t') /\
     (forall p, wt (tProj p t) ->
        force_ok (ccode Σ) v w /\
        exists t', ∥ Σ ;;; Γ |- tProj p t ⇝p* tProj p t' ∥ /\ denote w t')).
Proof.
have [O1 [O2 [O3 O4]]] := eval_ok_of_wt_gen.
have [S1 [S2 [S3 S4]]] := eval_sound_inst_all Σ wfΣ Γ Hcc Hmk HPT.
split; first by move=> ρ l v He t σ ι Ht Hρ Hc Hwt; split; [exact: O1 _ _ _ He ι t σ Ht Hρ Hc Hwt
  | exact: S1 _ _ _ He ι t σ Ht Hρ Hc Hwt].
split; first by move=> ρ ls vs He ts σ ι m Hm Hρ Hc Hwt; split; [exact: O2 _ _ _ He ι ts σ m Hm Hρ Hc Hwt
  | exact: S2 _ _ _ He ι ts σ m Hm Hρ Hc Hwt].
split; first by move=> f vs v Ha t ts D d Hf Hvs HD Hd Hwt; split;
  [exact: (O3 _ _ _ Ha).1 _ _ _ _ Hf Hvs HD Hd Hwt | exact: S3 _ _ _ Ha _ _ _ _ Hf Hvs HD Hd Hwt].
move=> v w Hf t Hd; have [Oc Op] := O4 _ _ Hf _ Hd; have [Sc Sp] := S4 _ _ Hf _ Hd.
by split => [ci p brs Hwt|p Hwt]; split; [exact: Oc _ _ _ Hwt|exact: Sc _ _ _ Hwt|exact: Op _ Hwt|exact: Sp _ Hwt].
Qed.

Lemma eval_ok_of_wt_all :
  (forall ρ l v, eval ρ l v ->
     forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
     eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote v t') /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ts σ m, margs Σ m ts ls ->
     Forall2 denote ρ σ -> Forall wt (map (subst σ 0) ts) ->
     eval_args_ok ρ ls vs /\
     exists ts' D, Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0) ts) ts' /\
                 dargs Σ D vs ts' /\ (forall i, D i -> mask_keep m i = false)) /\
  (forall f vs v, apply f vs v ->
     forall t ts D d, denote f t -> dargs Σ D vs ts ->
     (forall i, D i -> vdead f i) -> (forall i, D i -> denote (Vint (tag_int 0)) d) -> wt (mkApps t ts) ->
     apply_ok f vs v /\ exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝p* t' ∥ /\ denote v t') /\
  (forall v w, force (ccode Σ) v w ->
     forall t, denote v t ->
     (forall ci p brs, wt (tCase ci p t brs) ->
        force_ok (ccode Σ) v w /\
        exists t', ∥ Σ ;;; Γ |- tCase ci p t brs ⇝p* tCase ci p t' brs ∥ /\ denote w t') /\
     (forall p, wt (tProj p t) ->
        force_ok (ccode Σ) v w /\
        exists t', ∥ Σ ;;; Γ |- tProj p t ⇝p* tProj p t' ∥ /\ denote w t')).
Proof.
have [H1 [H2 H34]] := eval_ok_of_wt_inst_all.
split; first by move=> ρ l v He t σ Ht Hρ; exact: H1 _ _ _ He t σ None Ht Hρ (or_introl erefl).
split => //.
by move=> ρ ls vs He ts σ m Hm Hρ; exact: H2 _ _ _ He ts σ None m Hm Hρ (or_introl erefl).
Qed.

Lemma eval_ok_of_wt ρ l v :
  eval ρ l v ->
  forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
  eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝p* t' ∥ /\ denote v t'.
Proof. exact: eval_ok_of_wt_all.1. Qed.

(** The block-arity premise of [eval_ok] holds on the translation of a
    well-typed term: evaluation ([eval]) and [eval_ok] coincide there. *)
Theorem eval_ok_of_typed ρ l v t σ T :
  eval ρ l v -> otr t l -> Forall2 denote ρ σ ->
  Σ ;;; Γ |-x subst σ 0 t : T -> eval_ok ρ l v.
Proof.
  move=> He Hl Hρ HT.
  by have [] := eval_ok_of_wt _ _ _ He _ _ Hl Hρ (iswelltyped_x HT).
Qed.

End Typed.

(** ** The whole compiler on well-typed terms

    [compile_program_correct] and [compile_program_safe] (SimProgram.v)
    with [eval] and typing in place of [eval_ok]. [wf_lam] (SimCompile.v)
    remains: it collects the compiler's own side conditions (immediate
    constant tags, sizes that fit the operands of SWITCH, ...). *)
Section TypedProgram.
Context {cf : checker_flags} `{PT : prim_table} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Variables (ge : glob_env) (ak : nat -> nat).
(** The table of compiled bodies of [Σ] (Denote.v, OptimizeCorrect.v). *)
Context (Hcc : ccode_sound Σ) (Halias : alias_ok Σ (ccode Σ)) (Hmk : masks_ok Σ)
  (HPT : prim_table_wf Σ).
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v);
    the source term is typed by MetaRocq. *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {GG : ge_global ge}.

(** No denotation is an instance, so the environment of the program has
    no current instance ([mode_ok Global], Sim.v). *)
Lemma denote_cur_inst ρ σ : Forall2 (denote Σ) ρ σ -> cur_inst ρ = None.
Proof.
move=> H; rw -(app_nil_r ρ) cur_inst_no_uinst //.
elim: H => [|v t ρ' σ' Hd _ IH] w //= [<-|/IH //] u E; subst; inversion Hd.
Qed.

Theorem compile_program_correct_typed t σ T lam ρ v sp a envv x W sto :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> eval (ccode Σ) ρ lam v ->
  Forall2 (denote Σ) ρ σ -> Σ ;;; Γ |- subst σ 0 t : T -> wf_lam #|ρ| lam ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W ->
  store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W v0 w0) ->
  (exists W' w s', wle W W' /\ star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s' /\
     vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W' (st_store s') /\ st_accu s' = w /\
     step_rel (pg_code P) (pg_globals P) s' (Halt s')) /\
  (forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s1 ->
     exists o, step (pg_code P) (pg_globals P) s1 = Some o).
Proof.
move=> Hl He Hρ HT Hwf P Hcs Hsto HFV.
pose proof (eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT _ _ _ _ _ _ He (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ HT) Hl) Hρ (typing_typing_x _ _ _ _ HT)) as Hok.
split; first exact: (compile_program_correct ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf Hok (denote_cur_inst _ _ Hρ) Hcs Hsto HFV).
exact: (proj1 (compile_program_safe ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf Hok (denote_cur_inst _ _ Hρ) Hcs Hsto HFV)).
Qed.

(** The dynamic conditions of the C handlers on every state of the run. *)
Theorem compile_program_dyn_typed t σ T lam ρ v sp a envv x W sto :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> eval (ccode Σ) ρ lam v ->
  Forall2 (denote Σ) ρ σ -> Σ ;;; Γ |- subst σ 0 t : T -> wf_lam #|ρ| lam ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W ->
  store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W v0 w0) ->
  forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s1 ->
    Dyn.dyn (pg_code P) s1.
Proof.
move=> Hl He Hρ HT Hwf P Hcs Hsto HFV.
pose proof (eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT _ _ _ _ _ _ He (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ HT) Hl) Hρ (typing_typing_x _ _ _ _ HT)) as Hok.
exact: (compile_program_dyn ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf Hok (denote_cur_inst _ _ Hρ) Hcs Hsto HFV).
Qed.

(** The same for the condition of CHECKCAMLCALL* ([Dyn.ccall_dyn]). *)
Theorem compile_program_ccall_typed t σ T lam ρ v sp a envv x W sto :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> eval (ccode Σ) ρ lam v ->
  Forall2 (denote Σ) ρ σ -> Σ ;;; Γ |- subst σ 0 t : T -> wf_lam #|ρ| lam ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W ->
  store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W v0 w0) ->
  forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s1 ->
    Dyn.ccall_dyn (pg_code P) s1.
Proof.
move=> Hl He Hρ HT Hwf P Hcs Hsto HFV.
pose proof (eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT _ _ _ _ _ _ He (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ HT) Hl) Hρ (typing_typing_x _ _ _ _ HT)) as Hok.
exact: (compile_program_ccall ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf Hok (denote_cur_inst _ _ Hρ) Hcs Hsto HFV).
Qed.

End TypedProgram.
