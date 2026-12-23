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

    The proof follows [eval_sound_wt] (Denote.v) case by case, with motives
    that conjoin [eval_ok] (resp. [eval_args_ok], [apply_ok]) with the
    conclusions of [eval_sound_wt]: the reductions are needed to keep the
    subterms well typed. In the block-match case typing fixes the matched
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
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
Import ListNotations.

Section Typed.
Context {cf : checker_flags} `{PT : prim_table} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
(** The compiled bodies of the constants of [Σ] are code for their bodies
    (Denote.v). *)
Context (Hcc : ccode_sound Σ) (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v):
    the terms are typed in the extended system ([typing_x]). *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Context {CB : ctors_bounded Σ}.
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
Local Abbreviation sound := (eval_sound_wt Σ wfΣ Γ Hcc Hmk HPT).
Local Abbreviation sredp := (@sred_wtp _ _ Σ wfΣ Γ HPT SR).
Local Abbreviation wtr := (@wt_redp_sq _ _ Σ wfΣ Γ HPT SR _ _).
Local Abbreviation rtr := (@redp_sq_trans _ Σ Γ _ _ _).
Local Abbreviation r1p := (@sq_red1p _ Σ Γ _ _).
Local Abbreviation rrefl := (sq_redp_refl Σ Γ _).
Local Abbreviation rrefls := (Forall2_sq_redp_refl Σ Γ _).
Local Abbreviation rcase := (redp_case_c_sq Σ Γ _ _ _ _ _).
Local Abbreviation rproj := (redp_proj_c_sq Σ Γ _ _ _).
Local Abbreviation rapps := (redp_mkApps_sq Σ Γ _ _ _ _).
Local Abbreviation rappf l := (@redp_mkApps_f_sq _ Σ Γ l _ _).
Local Abbreviation sqp := (@sq_redp _ Σ Γ _ _).

(** A block of a record type is not nested: a record has one constructor,
    so the tag of its blocks is 1 ([welltyped_proj_ctor]). This is what
    PROJ, which does not skip the field 0 of a nested block, relies on. *)
Lemma proj_tag_small p tc tag vs :
  wt (tProj p tc) -> denote (Vblock tag vs) tc -> tag < last_non_constant_constructor_tag.
Proof.
move=> Hwt Hd.
inversion Hd as [| | ind c u' pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | |]; subst;
  try by rw /last_non_constant_constructor_tag; lia.
have [_ [Ec _]] := welltyped_proj_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ _ Hwt Hi.1.
rw Hi.2 Ec /ctor_tag /last_non_constant_constructor_tag /=.
by case: Nat.eqb => /=; lia.
Qed.

(** [eval_ok] and the conclusions of [eval_sound_all] (Denote.v), by
    mutual induction on the evaluation; forcing happens under a match or a
    projection. *)
(* INTERFACE: to prove *)
(** [eval_ok_of_wt_all] for code run in an instance ([inst_env]). *)
Lemma eval_ok_of_wt_inst_all :
  (forall ρ l v, eval ρ l v ->
     forall t σ ι, otr t l -> inst_env Σ ρ σ ι -> wt (subst σ 0 (inst_term ι t)) ->
     eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 (inst_term ι t) ⇝p* t' ∥ /\ denote v t') /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ts σ ι m, margs Σ m ts ls ->
     inst_env Σ ρ σ ι -> Forall wt (map (subst σ 0 ∘ inst_term ι) ts) ->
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
Proof. Admitted.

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
  apply: eval_apply_mut.
  - (* Lrel *)
    move=> {}ρ n {}v Hn t σ E Hρ Hwt.
    split; first exact: ok_rel.
    exact: (sound _ _ _ (eval_rel _ _ _ Hn) _ _ E Hρ Hwt).
  - (* Llam *)
    move=> {}ρ ids b t σ E Hρ Hwt.
    split; first exact: ok_lam.
    exact: (sound _ _ _ (eval_lam _ _ _) _ _ E Hρ Hwt).
  - (* Lapp *)
    move=> {}ρ f args vf vs {}v _ IHargs Hfv IHf _ IHapp t σ Ht Hρ Hwt0.
    have [h [targs [m [Hs [Eh [Eargs HDm]]]]]] :
      exists h targs m, sred Σ t (mkApps h targs) /\ otr h f /\ margs Σ m targs args /\
        exists d, forall D, (forall i, D i -> mask_keep m i = false) ->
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
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
      by apply: (welltyped_mkApps_inv _ wfΣ _ HPT); rw -subst_mkApps.
    have [Okargs [ts' [D [Hargs [Hvs HD]]]]] := IHargs _ _ _ Eargs Hρ Hwargs.
    have [Okf [tf [Hf Hdf]]] := IHf _ _ Eh Hρ Hwh.
    have Hred : ∥ Σ ;;; Γ |- subst σ 0 (mkApps h targs) ⇝p* mkApps tf ts' ∥.
      by rw subst_mkApps; apply: rapps.
    have [d HDd] := HDm; have [HD1 HD2] := HDd D HD.
    have [Okapp [t' [Ht' Hd]]] := IHapp _ _ _ _ Hdf Hvs HD1 HD2 (wtr Hwt Hred).
    split; first exact: ok_app Okargs Okf Okapp.
    exists t'; split => //; apply: rtr Hr0 _.
    exact: rtr Hred Ht'.
  - (* Lint *)
    move=> {}ρ tag t σ E Hρ Hwt.
    split; first exact: ok_int.
    exact: (sound _ _ _ (eval_int _ _) _ _ E Hρ Hwt).
  - (* Lmakeblock *)
    move=> {}ρ tag args vs Hev IHargs t σ E Hρ Hwt0.
    move: (E) => /otr_Lmakeblock_inv
      [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]].
    have [Hwt _] := sredp _ _ _ Hs Hwt0.
    have Hwargs : Forall wt (map (subst σ 0) targs).
      move: Hwt; rw subst_mkApps map_app => /(welltyped_mkApps_inv _ wfΣ _ HPT) [_ /Forall_app []] //.
    have [Okargs _] := IHargs _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hwargs.
    split; first exact: ok_makeblock Okargs.
    exact: (sound _ _ _ (eval_makeblock _ _ _ _ Hev) _ _ E Hρ Hwt0).
  - (* Lcase on a constant constructor *)
    move=> {}ρ ci pt sc brs tag b {}v _ IHsc Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have [Oksc [tc [Hc Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs) ∥.
      exact: rcase Hc.
    have Hwc := wtr Hwt Hred.
    have Hnth' := Hnth.
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | |]; subst; last first.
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
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
    rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    have [Okb [t' [Ht' Hd]]] := IHb _ _ Eb Hρ (wtr Hwc (r1p Hiota)).
    split; first exact: ok_case_int Oksc Hnth' Okb.
    exists t'; split => //; apply: rtr Hr0 _.
    by apply: rtr Hred _; apply: rtr (r1p Hiota) Ht'.
  - (* Lcase on a block *)
    move=> {}ρ ci pt sc brs tag vs ids b {}v _ IHsc Htag0 Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have [Oksc [tc [Hc Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs) ∥.
      exact: rcase Hc.
    have Hwc := wtr Hwt Hred.
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | |]; subst;
      try by lia.
    pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    have Hnth' := Hnth.
    move: Hnth; rw /= Htag Hbs => -[Hids ?]; subst lb.
    have Hok : #|ids| = #|vs|.
      by rw -Hids List.length_rev length_map Hlen Ha.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p) (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
      apply: iota_subst => //; last by rw Hnpar.
      by rw Hlen Ha (Forall2_length Hvs).
    have [Okb [t' [Ht' Hd]]] := IHb _ _ Eb Hρ' (wtr Hwc (r1p Hiota)).
    split; first exact: ok_case_block Oksc Htag0 Hnth' Hok Okb.
    exists t'; split => //; apply: rtr Hr0 _.
    by apply: rtr Hred _; apply: rtr (r1p Hiota) Ht'.
  - (* Lcase on an accumulator *)
    move=> {}ρ ci pt sc brs a args Hsc IHsc t σ E Hρ Hwt0.
    move: (E) => /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]].
    have [Hwt _] := sredp _ _ _ Hs Hwt0.
    have [Oksc _] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    split; first exact: ok_case_accu Oksc.
    exact: (sound _ _ _ (eval_case_accu _ _ _ _ _ _ _ Hsc) _ _ E Hρ Hwt0).
  - (* Lsort *)
    move=> {}ρ s0 Hs t σ E Hρ Hwt.
    split; first exact: ok_sort.
    exact: (sound _ _ _ (eval_sort _ _ Hs) _ _ E Hρ Hwt).
  - (* Lsort in an instance: not in a substitution *)
    by move=> {}ρ s0 ι Hi _ t σ E /denote_cur_inst; rw Hi.
  - (* Lind *)
    move=> {}ρ ind t σ E Hρ Hwt.
    split; first exact: ok_inductive.
    exact: (sound _ _ _ (eval_inductive _ _) _ _ E Hρ Hwt).
  - (* Lind with an instance *)
    move=> {}ρ ind u u' Hu Hi t σ E Hρ Hwt.
    split; first exact: ok_inductive_inst.
    exact: (sound _ _ _ (eval_inductive_inst _ _ _ _ Hu Hi) _ _ E Hρ Hwt).
  - (* Lprod: the codomain is a closure, the domain is evaluated *)
    move=> {}ρ dom codom vd vc Hd IHd Hc _ t σ E Hρ Hwt0.
    move: (E) => /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA [Ec [Hn [HB Hb]]]]]]]]]]; subst codom.
    have [Hwt _] := sredp _ _ _ Hs Hwt0.
    have Hc' := Hc; inversion Hc'; subst.
    have [Okd _] := IHd _ _ EA Hρ (welltyped_prod_dom _ wfΣ _ HPT _ _ _ Hwt).
    split; first exact: ok_prod Okd (ok_lam _ _ _).
    exact: (sound _ _ _ (eval_prod _ _ _ _ _ Hd Hc) _ _ E Hρ Hwt0).
  - (* Llet: the definition is evaluated, then the body *)
    move=> {}ρ na d b vd {}v _ IHd _ IHb t σ
      /otr_Llet_inv [t1 [a [u [Hs [Hsp [Ea Eb]]]]]] Hρ Hwt0.
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have Hwa : wt (subst σ 0 a) := let_split_wt Σ wfΣ Γ (MB := MB) HPT _ _ _ _ Hsp Hwt.
    have [Okd [a' [Ha' Hda]]] := IHd _ _ Ea Hρ Hwa.
    have [Hred Hwb] := let_split_sound Σ wfΣ Γ HPT _ _ _ _ _ Hsp Hwt Ha'.
    have [Okb [t' [Ht' Hd]]] := IHb _ _ Eb (Forall2_cons _ _ Hda Hρ) Hwb.
    split; first exact: ok_let Okd Okb.
    exists t'; split => //; apply: rtr Hr0 _.
    exact: rtr Hred Ht'.
  - (* Lval *)
    move=> {}ρ c t σ E Hρ Hwt.
    split; first exact: ok_val.
    exact: (sound _ _ _ (eval_val _ _) _ _ E Hρ Hwt).
  - (* Lfix *)
    move=> {}ρ init defs t σ E Hρ Hwt.
    split; first exact: ok_fix.
    exact: (sound _ _ _ (eval_fix _ _ _) _ _ E Hρ Hwt).
  - (* Lproj on a block *)
    move=> {}ρ p c tag vs {}v Hc IHc Hn t σ E Hρ Hwt.
    have [tc0 [Hs Ec]] := otr_Lproj_inv _ _ _ _ E.
    have [Hwt' _] := sredp _ _ _ Hs Hwt.
    have [Okc [tc [Hr Hd]]] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt').
    have Hred : ∥ Σ ;;; Γ |- tProj p (subst σ 0 tc0) ⇝p* tProj p tc ∥ by apply: rproj.
    split; first exact: ok_proj Okc (proj_tag_small _ _ _ _ (wtr Hwt' Hred) Hd) Hn.
    exact: (sound _ _ _ (eval_proj _ _ _ _ _ _ Hc Hn) _ _ E Hρ Hwt).
  - (* Lproj on an accumulator *)
    move=> {}ρ p c a args Hc IHc t σ E Hρ Hwt.
    have [tc0 [Hs Ec]] := otr_Lproj_inv _ _ _ _ E.
    have [Hwt' _] := sredp _ _ _ Hs Hwt.
    have [Okc _] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt').
    split; first exact: ok_proj_accu Okc.
    exact: (sound _ _ _ (eval_proj_accu _ _ _ _ _ Hc) _ _ E Hρ Hwt).
  - (* Lcofix *)
    move=> {}ρ init defs t σ E Hρ Hwt.
    split; first exact: ok_cofix.
    exact: (sound _ _ _ (eval_cofix _ _ _) _ _ E Hρ Hwt).
  - (* Lcase on a cofixpoint forced to a constant constructor *)
    move=> {}ρ ci pt sc brs ρc defs i args tag b {}v _ IHsc _ IHf Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have [Oksc [tc0 [Hc0 Hdc0]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred0 : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc0 (map_branches_k (subst σ) id 0 tbrs) ∥.
      exact: rcase Hc0.
    have [Okf [tc [Hfc Hdc]]] := (IHf _ Hdc0).1 _ _ _ (wtr Hwt Hred0).
    have Hred := rtr Hred0 Hfc.
    have Hwc := wtr Hwt Hred.
    have Hnth' := Hnth.
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | |]; subst; last first.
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
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
    rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    have [Okb [t' [Ht' Hd]]] := IHb _ _ Eb Hρ (wtr Hwc (r1p Hiota)).
    split; first exact: ok_case_cofix_int Oksc Okf Hnth' Okb.
    exists t'; split => //; apply: rtr Hr0 _.
    by apply: rtr Hred _; apply: rtr (r1p Hiota) Ht'.
  - (* Lcase on a cofixpoint forced to a block *)
    move=> {}ρ ci pt sc brs ρc defs i args tag vs ids b {}v _ IHsc _ IHf Htag0 Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have [Oksc [tc0 [Hc0 Hdc0]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred0 : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc0 (map_branches_k (subst σ) id 0 tbrs) ∥.
      exact: rcase Hc0.
    have [Okf [tc [Hfc Hdc]]] := (IHf _ Hdc0).1 _ _ _ (wtr Hwt Hred0).
    have Hred := rtr Hred0 Hfc.
    have Hwc := wtr Hwt Hred.
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | |]; subst;
      try by lia.
    pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    have Hnth' := Hnth.
    move: Hnth; rw /= Htag Hbs => -[Hids ?]; subst lb.
    have Hok : #|ids| = #|vs|.
      by rw -Hids List.length_rev length_map Hlen Ha.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p) (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
      apply: iota_subst => //; last by rw Hnpar.
      by rw Hlen Ha (Forall2_length Hvs).
    have [Okb [t' [Ht' Hd]]] := IHb _ _ Eb Hρ' (wtr Hwc (r1p Hiota)).
    split; first exact: ok_case_cofix_block Oksc Okf Htag0 Hnth' Hok Okb.
    exists t'; split => //; apply: rtr Hr0 _.
    by apply: rtr Hred _; apply: rtr (r1p Hiota) Ht'.
  - (* Lcase on a cofixpoint forced to an accumulator *)
    move=> {}ρ ci pt sc brs ρc defs i args a aargs Hsc IHsc Hf IHf t σ E Hρ Hwt0.
    move: (E) => /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]].
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have [Oksc [tc0 [Hc0 Hdc0]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt).
    have Hred0 : ∥ Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝p*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc0 (map_branches_k (subst σ) id 0 tbrs) ∥.
      exact: rcase Hc0.
    have [Okf _] := (IHf _ Hdc0).1 _ _ _ (wtr Hwt Hred0).
    split; first exact: ok_case_cofix_accu Oksc Okf.
    exact: (sound _ _ _ (eval_case_cofix_accu _ _ _ _ _ _ _ _ _ _ _ Hsc Hf) _ _ E Hρ Hwt0).
  - (* Lproj on a cofixpoint forced to a block *)
    move=> {}ρ p c ρc defs i args tag vs {}v Hc IHc Hf IHf Hn t σ E Hρ Hwt0.
    have [tc0 [Hs Ec]] := otr_Lproj_inv _ _ _ _ E.
    have [Hwt _] := sredp _ _ _ Hs Hwt0.
    have [Okc [tc1 [Hc1 Hdc1]]] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt).
    have Hred1 : ∥ Σ ;;; Γ |- subst σ 0 (tProj p tc0) ⇝p* tProj p tc1 ∥ by apply: rproj.
    have [Okf [tc [Hfc Hdc]]] := (IHf _ Hdc1).2 _ (wtr Hwt Hred1).
    have Hred := rtr Hred1 Hfc.
    have Hwc := wtr Hwt Hred.
    split; first exact: ok_proj_cofix Okc Okf (proj_tag_small _ _ _ _ Hwc Hdc) Hn.
    exact: (sound _ _ _ (eval_proj_cofix _ _ _ _ _ _ _ _ _ _ Hc Hf Hn) _ _ E Hρ Hwt0).
  - (* Lproj on a cofixpoint forced to an accumulator *)
    move=> {}ρ p c ρc defs i args a aargs Hc IHc Hf IHf t σ E Hρ Hwt0.
    have [tc0 [Hs Ec]] := otr_Lproj_inv _ _ _ _ E.
    have [Hwt _] := sredp _ _ _ Hs Hwt0.
    have [Okc [tc1 [Hc1 Hdc1]]] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt).
    have Hred1 : ∥ Σ ;;; Γ |- subst σ 0 (tProj p tc0) ⇝p* tProj p tc1 ∥ by apply: rproj.
    have [Okf _] := (IHf _ Hdc1).2 _ (wtr Hwt Hred1).
    split; first exact: ok_proj_cofix_accu Okc Okf.
    exact: (sound _ _ _ (eval_proj_cofix_accu _ _ _ _ _ _ _ _ _ Hc Hf) _ _ E Hρ Hwt0).
  - (* Lconst, defined: delta, then the evaluation of the body *)
    move=> {}ρ kn mask b {}v Hkn _ IHb t σ /otr_Lconst_inv Hs _ Hwt0.
    have [Hwt Hr0] := sredp _ _ _ Hs Hwt0.
    have [decl [body [Hdecl [Hbody [Hu Hb]]]]] := Hcc.1 _ _ _ Hkn.
    have Hδ : ∥ Σ ;;; Γ |- tConst kn [] ⇝p* body ∥.
      have Hd : red1 Σ Γ (tConst kn []) (subst_instance [] body) by exact: (@red_delta _ _ _ _ _ Hdecl [] Hbody).
      by apply: r1p; move: Hd; rw Hu.
    have Hwb : wt (subst [] 0 body).
      by rw subst_empty; apply: wtr Hwt Hδ.
    have [Okb [t' [Ht' Hd]]] := IHb _ _ Hb (Forall2_nil _) Hwb.
    split; first exact: ok_const Hkn Okb.
    exists t'; split => //; apply: rtr Hr0 _.
    by apply: rtr Hδ _; rw subst_empty in Ht'.
  - (* Lconst, without compiled body *)
    move=> {}ρ kn Hkn t σ E Hρ Hwt.
    split; first exact: ok_const_accu Hkn.
    exact: (sound _ _ _ (eval_const_accu _ _ Hkn) _ _ E Hρ Hwt).
  - (* Lconst, universe-polymorphic *)
    move=> {}ρ kn u mask b vf u' {}v Hu Hkn Hb _ Hi Hap _ t σ E Hρ Hwt.
    exact: (eval_ok_of_wt_inst_all.1 _ _ _ (eval_const_inst _ _ _ _ _ _ _ _ Hu Hkn Hb Hi Hap)
      t σ None E Hρ Hwt).
  - (* Lconst with an instance, without compiled body *)
    move=> {}ρ kn u u' Hu Hkn Hi t σ E Hρ Hwt.
    split; first exact: ok_const_accu_inst.
    exact: (sound _ _ _ (eval_const_accu_inst _ _ _ _ Hu Hkn Hi) _ _ E Hρ Hwt).
  - (* Luint *)
    move=> {}ρ i t σ E Hρ Hwt.
    split; first exact: ok_uint.
    exact: (sound _ _ _ (eval_uint _ _) _ _ E Hρ Hwt).
  - (* Lprim on primitive integers *)
    move=> {}ρ kn op args xs r Hargs IHargs Hev t σ E Hρ Hwt0.
    move: (E) => /otr_Lprim_inv [targs [Hs [Hop [_ Eargs]]]].
    have [Hwt _] := sredp _ _ _ Hs Hwt0.
    have [_ Hwargs] : wt (subst σ 0 (tConst kn [])) /\ Forall wt (map (subst σ 0) targs).
      by apply: (welltyped_mkApps_inv _ wfΣ _ HPT); rw -subst_mkApps.
    have [Okargs _] := IHargs _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hwargs.
    split; first exact: ok_prim Okargs Hev.
    exact: (sound _ _ _ (eval_prim _ _ _ _ _ _ Hargs Hev) _ _ E Hρ Hwt0).
  - (* Lprim, fallback *)
    move=> {}ρ kn op args vs Hargs IHargs Hni Hk t σ E Hρ Hwt0.
    move: (E) => /otr_Lprim_inv [targs [Hs [Hop [_ Eargs]]]].
    have [Hwt _] := sredp _ _ _ Hs Hwt0.
    have [_ Hwargs] : wt (subst σ 0 (tConst kn [])) /\ Forall wt (map (subst σ 0) targs).
      by apply: (welltyped_mkApps_inv _ wfΣ _ HPT); rw -subst_mkApps.
    have [Okargs _] := IHargs _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hwargs.
    split; first exact: ok_prim_accu Okargs Hni Hk.
    exact: (sound _ _ _ (eval_prim_accu _ _ _ _ _ Hargs Hni Hk) _ _ E Hρ Hwt0).
  - (* no arguments *)
    move=> {}ρ ts σ m [Hlen _] _ _; case: ts Hlen => // _.
    split; first exact: ok_args_nil.
    exists [], (fun _ => false); split; first by constructor.
    by split; first exact: dargs_Forall2.
  - (* arguments *)
    move=> {}ρ l0 ls v0 vs He0 IHl _ IHls ts σ m [Hlen Hm] Hρ Hwts.
    case: ts Hlen Hm Hwts => [//|t0 ts0] [Hlen] Hm Hwts.
    inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
    have Hm0 := Hm 0 t0 l0 erefl erefl.
    have Etl : forall i, mask_keep (tl m) i = mask_keep m (S i) by case: (m) => [|? ?] [|?].
    have Hmt : margs Σ (tl m) ts0 ls.
      by split => // i a l Ha Hl; rw Etl; exact: Hm (S i) a l Ha Hl.
    have [Okls [ts' [D [Hts' [[Hlen' Hds] HD]]]]] := IHls ts0 σ (tl m) Hmt Hρ Hwts0.
    case: Hm0 => [Et0|[Hk0 El0]].
    + have [Okl [t' [Ht' Hd]]] := IHl _ _ Et0 Hρ Hwt0.
      split; first exact: ok_args_cons.
      exists (t' :: ts'), (fun i => if i is S j then D j else false).
      split; first by constructor.
      split; last by case=> // j /HD; rw Etl.
      split => /=; first by rw Hlen'.
      by move=> [|i] v t /=; [move=> [<-] [<-]|exact: Hds].
    + subst l0; split.
        by apply: ok_args_cons Okls; inversion He0; exact: ok_int.
      exists (subst σ 0 t0 :: ts'), (fun i => if i is S j then D j else true).
      split; first by constructor => //; exact: rrefl.
      split; last by case=> // j /HD; rw Etl.
      split => /=; first by rw Hlen'.
      move=> [|i] v t /=; last exact: Hds.
      by move=> [<-] _; inversion He0.
  - (* exact application of a closure *)
    move=> {}ρ n b vs {}v Hne Hlen Hev IHb t ts D d Hden Hvs HD Hd Hwt.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.1 _ _ _ (apply_exact _ _ _ _ _ Hne Hlen Hev)
        _ _ _ _ Hden Hvs HD Hd Hwt).
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | | | | | | | | | | |]; subst;
      try by rw cur_inst_snoc in Hni.
    have [σ' [M [Hρ' [HM EM]]]] := clos_exact_junk Σ _ _ _ _ _ _ _ _ d Hρ Hb erefl Hvs HD Hd.
    rw -EM in Hwt *.
    have [Okb Hres] := IHb _ _ HM Hρ' Hwt.
    by split; first exact: ok_apply_exact.
  - (* partial application of a closure *)
    move=> {}ρ n b vs Hne Hlt t ts D d Hden Hvs HD Hd Hwt.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.1 _ _ _ (apply_partial _ _ _ _ Hne Hlt)
        _ _ _ _ Hden Hvs HD Hd Hwt).
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | | | | | | | | | | |]; subst;
      try by rw cur_inst_snoc in Hni.
    split; first exact: ok_apply_partial.
    exists (mkApps (subst σ0 0 t0) ts); split; first exact: rrefl.
    exact: clos_partial_junk Hρ Hl Hb Hlt Hvs HD Hd.
  - (* over-application of a closure *)
    move=> {}ρ n b vs1 vs2 v1 {}v Hne1 Hlen Hne2 Hev IHb Happ IHapp t ts D d Hden Hvs HD Hd.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.1 _ _ _ (apply_over _ _ _ _ _ _ _ Hne1 Hlen Hne2 Hev Happ)
        _ _ _ _ Hden Hvs HD Hd).
    have [ts1 [ts2 [Ets [Hvs1 Hvs2']]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt.
    have Hvs2 : Forall2 denote vs2 ts2.
      apply: dargs_nodead Hvs2' _ => i _; case ED: (D (#|vs1| + i)) => //.
      by move: (HD _ ED) => /= /andP [/Nat.ltb_spec0]; lia.
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | | | | | | | | | | |]; subst;
      try by rw cur_inst_snoc in Hni.
    have [σ' [M [Hρ' [HM EM]]]] := clos_exact_junk Σ _ _ _ _ _ _ _ _ d Hρ Hb erefl Hvs1 HD Hd.
    move: Hwt; rw mkApps_app => Hwt.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
    rw -EM in Hwt1.
    have [Okb [t1 [Ht1 Hd1]]] := IHb _ _ HM Hρ' Hwt1.
    rw EM in Ht1.
    have Hred2 := rappf ts2 Ht1.
    have [Okapp [t' [Ht' Hd']]] := IHapp _ _ (fun _ => false) d Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
      (wtr Hwt Hred2).
    split; first exact: ok_apply_over Okb Okapp.
    exists t'; split => //; exact: rtr Hred2 Ht'.
  - (* application of an accumulator *)
    move=> a args vs Hne t ts D d Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    split; first exact: ok_apply_accu.
    inversion Hden as [| | | | ? ? h ts0 Ha Hts | | | | | | | | ? ? ? ts0 Hts | ? ? ? ts0 Hts
                       | ? ? ? ts0 Hts]; subst;
      (eexists; split; [exact: rrefl|]);
      rw -mkApps_app; [apply: den_accu => // | apply: den_sort_inst | apply: den_ind_inst
                       | apply: den_const_inst]; exact: Forall2_app.
  - (* partial application of a fixpoint *)
    move=> {}ρ defs i args vs d Hne Hd Hle t ts D d0 Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    split; first exact: ok_apply_fix_partial Hne Hd Hle.
    inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | | | | ? u0 σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | | |]; subst.
    + exists (mkApps (mkApps (subst σ0 0 (tFix mfix i)) ts0) ts).
      split; first exact: rrefl.
      by rw -mkApps_app; apply: den_fix => //; apply: Forall2_app.
    + exists (mkApps (mkApps (subst σ0 0 (subst_instance (Instance.of_level_instance u0) (tFix mfix i))) ts0) ts).
      split; first exact: rrefl.
      by rw -mkApps_app; apply: den_fix_inst => //; apply: Forall2_app.
  - (* a fixpoint stuck on an accumulator *)
    move=> {}ρ defs i args vs d a aargs Hne Hd Hnth t ts D d0 Hden Hvs0 HD HD0 Hwt.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.1 _ _ _ (apply_fix_accu _ _ _ _ _ _ _ _ Hne Hd Hnth)
        _ _ _ _ Hden Hvs0 HD HD0 Hwt).
    move/dargs_nodead: Hvs0 => Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    split; first exact: ok_apply_fix_accu Hne Hd Hnth.
    inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | | | | | | | |]; subst;
      try by rw cur_inst_snoc in Hni.
    have Hall := Forall2_app Hargs Hvs.
    have [tacc [Htacc Hdacc]] := Forall2_nth_error_Some _ _ Hall Hnth.
    exists (mkApps (mkApps (subst σ0 0 (tFix mfix i)) (firstn (lf_rarg d) (ts0 ++ ts) ++ [tacc]))
              (skipn (S (lf_rarg d)) (ts0 ++ ts))).
    split.
      rw -!mkApps_app -app_assoc /= (firstn_skipn_middle _ _ Htacc).
      exact: rrefl.
    apply: den_accu; last exact: Forall2_skipn.
    apply: da_fix Hdacc Hρ Hdefs (Forall2_firstn _ _ _ _ Hall) Hd _.
    by apply: firstn_length_le; have := nth_error_Some_length Hnth; lia.
  - (* unfolding of a fixpoint, with exactly as many arguments as its body *)
    move=> {}ρ defs i args vs d ids b vr {}v Hne Hd Hbody Hnth Hctor Hlen Hev IHb t ts D d0 Hden
      Hvs0 HD HD0 Hwt.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.1 _ _ _
        (apply_fix_exact _ _ _ _ _ _ _ _ _ _ Hne Hd Hbody Hnth Hctor Hlen Hev)
        _ _ _ _ Hden Hvs0 HD HD0 Hwt).
    move/dargs_nodead: Hvs0 => Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red Σ wfΣ Γ HPT _ _ _ _ _ _ _ _ _ _ _ Hni Hden Hvs Hwt Hd Hbody Hnth Hctor.
    pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : Forall2 denote (List.rev (args ++ vs) ++ fix_env ρ defs) (List.rev ts' ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    rw -subst_saturate_gen Hn' in Hwt'.
    have [Okb [t' [Ht' Hd']]] := IHb _ _ Hb Hρ' Hwt'.
    split; first exact: ok_apply_fix_exact Hne Hd Hbody Hnth Hctor Hlen Okb.
    exists t'; split => //; apply: rtr (sqp Hr) _.
    by rw -subst_saturate_gen Hn'.
  - (* unfolding of a fixpoint, with fewer arguments than its body *)
    move=> {}ρ defs i args vs d ids b vr Hne Hd Hbody Hnth Hctor Hlt t ts D d0 Hden
      Hvs0 HD HD0 Hwt.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.1 _ _ _
        (apply_fix_grab _ _ _ _ _ _ _ _ _ Hne Hd Hbody Hnth Hctor Hlt)
        _ _ _ _ Hden Hvs0 HD HD0 Hwt).
    move/dargs_nodead: Hvs0 => Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    split; first exact: ok_apply_fix_grab Hne Hd Hbody Hnth Hctor Hlt.
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red Σ wfΣ Γ HPT _ _ _ _ _ _ _ _ _ _ _ Hni Hden Hvs Hwt Hd Hbody Hnth Hctor.
    have Hn' : #|ts'| = #|args ++ vs| by rw (Forall2_length Hall).
    exists (mkApps (subst σ' 0 t0) ts'); split; first exact: sqp Hr.
    rw -subst_saturate_gen -Hn'; apply: den_clos.
    + by apply: Forall2_app => //; apply: Forall2_rev.
    + lia.
    + exact: lam_like_rels.
    + by rw mkApps_lift_rels_add //; lia.
  - (* unfolding of a fixpoint, with more arguments than its body *)
    move=> {}ρ defs i args vs vs1 vs2 d ids b vr v1 {}v Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2
      Hev IHb Happ IHapp t ts D d0 Hden Hvs0 HD HD0 Hwt.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.1 _ _ _
        (apply_fix_over _ _ _ _ _ _ _ _ _ _ _ _ _ Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2 Hev Happ)
        _ _ _ _ Hden Hvs0 HD HD0 Hwt).
    move/dargs_nodead: Hvs0 => Hvs.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red Σ wfΣ Γ HPT _ _ _ _ _ _ _ _ _ _ _ Hni Hden Hvs Hwt Hd Hbody Hnth Hctor.
    pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
    move: Hall; rw Heq => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
    have Hn' : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have Hρ' : Forall2 denote (List.rev vs1 ++ fix_env ρ defs) (List.rev ts1 ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    rw mkApps_app in Hwt'.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt'.
    rw -subst_saturate_gen Hn' Hlen1 in Hwt1.
    have [Okb [t1 [Ht1 Hd1]]] := IHb _ _ Hb Hρ' Hwt1.
    rw -Hlen1 -Hn' subst_saturate_gen in Ht1.
    have Hred2 := rappf ts2 Ht1.
    have [Okapp [t' [Ht' Hd']]] := IHapp _ _ (fun _ => false) d0 Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
      (wtr Hwt' Hred2).
    split; first exact: ok_apply_fix_over Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2 Okb Okapp.
    exists t'; split => //; apply: rtr (sqp Hr) _; rw mkApps_app.
    exact: rtr Hred2 Ht'.
  - (* application of a cofixpoint: accumulation *)
    move=> {}ρ defs i args vs ty0 bd0 ids0 b0 Hne Hd0 Hb0 Hle t ts D d0 Hden /dargs_nodead Hvs HD _ _.
    have {}Hvs : Forall2 denote vs ts.
      by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
    split; first exact: ok_apply_cofix Hne Hd0 Hb0 Hle.
    inversion Hden as [| | | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | | | | ? u0 σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | |]; subst.
    + exists (mkApps (mkApps (subst σ0 0 (tCoFix mfix i)) ts0) ts).
      split; first exact: rrefl.
      by rw -mkApps_app; apply: den_cofix => //; apply: Forall2_app.
    + exists (mkApps (mkApps (subst σ0 0 (subst_instance (Instance.of_level_instance u0) (tCoFix mfix i))) ts0) ts).
      split; first exact: rrefl.
      by rw -mkApps_app; apply: den_cofix_inst => //; apply: Forall2_app.
  - (* forcing a value that is not a cofixpoint *)
    move=> v Hv t Hd; split => [ci p brs _|p _]; (split; first exact: ok_force_done);
      exists t; split => //; exact: rrefl.
  - (* forcing a cofixpoint *)
    move=> {}ρ defs i args ty bd ids b {}v w Hd Hbody Hlen Hev IHb Hfo IHf t Hden.
    case Hni: (cur_inst ρ) => [u0|].
      exact: (eval_ok_of_wt_inst_all.2.2.2 _ _ (force_cofix _ _ _ _ _ _ _ _ _ _ Hd Hbody Hlen Hev Hfo)
        _ Hden).
    have [mfix' [narg [σ' [t0 [ts' [Et [Hunf [Hσ' [Hb Hall]]]]]]]]] :=
      cofix_unfold Σ _ _ _ _ _ _ _ _ _ Hni Hden Hd Hbody; subst t.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : Forall2 denote (List.rev args ++ cofix_env ρ defs) (List.rev ts' ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    have E : subst (List.rev ts' ++ σ') 0 (mkApps (lift0 #|ids| t0) (rels #|ids|)) =
             mkApps (subst σ' 0 t0) ts' by rw -Hn' subst_saturate_gen.
    split => [ci p brs Hwt|p Hwt].
    + have Hstep : Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix' i) ts') brs ⇝
                     tCase ci p (mkApps (subst σ' 0 t0) ts') brs by exact: red_cofix_case Hunf.
      have Hwt1 := wtr Hwt (r1p Hstep).
      pose proof (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt1) as Hws.
      rw -E in Hws.
      have [Okb [t1 [Ht1 Hd1]]] := IHb _ _ Hb Hρ' Hws.
      rw E in Ht1.
      have Hred2 : ∥ Σ ;;; Γ |- tCase ci p (mkApps (subst σ' 0 t0) ts') brs ⇝p* tCase ci p t1 brs ∥.
        exact: rcase Ht1.
      have [Okf [t' [Ht' Hd']]] := (IHf _ Hd1).1 _ _ _ (wtr Hwt1 Hred2).
      split; first exact: ok_force_cofix Hd Hbody Hlen Okb Okf.
      exists t'; split => //.
      by apply: rtr (r1p Hstep) _; apply: rtr Hred2 Ht'.
    + have Hstep : Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix' i) ts') ⇝
                     tProj p (mkApps (subst σ' 0 t0) ts') by exact: red_cofix_proj Hunf.
      have Hwt1 := wtr Hwt (r1p Hstep).
      pose proof (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt1) as Hws.
      rw -E in Hws.
      have [Okb [t1 [Ht1 Hd1]]] := IHb _ _ Hb Hρ' Hws.
      rw E in Ht1.
      have Hred2 : ∥ Σ ;;; Γ |- tProj p (mkApps (subst σ' 0 t0) ts') ⇝p* tProj p t1 ∥.
        exact: rproj Ht1.
      have [Okf [t' [Ht' Hd']]] := (IHf _ Hd1).2 _ (wtr Hwt1 Hred2).
      split; first exact: ok_force_cofix Hd Hbody Hlen Okb Okf.
      exists t'; split => //.
      by apply: rtr (r1p Hstep) _; apply: rtr Hred2 Ht'.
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
Context {CB : ctors_bounded Σ}.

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
pose proof (eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT _ _ _ _ _ _ He (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ Hl) Hρ (typing_typing_x _ _ _ _ HT)) as Hok.
split; first exact: compile_program_correct ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf Hok Hcs Hsto HFV.
exact: (proj1 (compile_program_safe ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf Hok Hcs Hsto HFV)).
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
pose proof (eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT _ _ _ _ _ _ He (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ Hl) Hρ (typing_typing_x _ _ _ _ HT)) as Hok.
exact: compile_program_dyn ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf Hok Hcs Hsto HFV.
Qed.

End TypedProgram.
