(** * The block-arity premise of [eval_ok] follows from typing

    The compiler simulation (Sim.v) is proved for [eval_ok], which is L1
    evaluation ([eval], Eval.v) with the extra premise [#|ids| = #|vs|] in
    the rule of a match on a block: the selected branch binds as many
    variables as the matched block has fields (the VM's PUSHFIELDS pushes
    [#|ids|] fields). This file removes that deviation for well-typed terms:
    [eval_ok_of_typed] shows that an evaluation of the translation of a
    well-typed term satisfies the premise.

    The proof follows [eval_sound_wt] (Denote.v) case by case, with motives
    that conjoin [eval_ok] (resp. [eval_args_ok], [apply_ok]) with the
    conclusions of [eval_sound_wt]: the reductions are needed to keep the
    subterms well typed. In the block-match case typing fixes the matched
    inductive type ([welltyped_case_ctor]), so the branch selected by the tag
    is the branch of the block's constructor, whose context has
    [cstr_arity] binders ([branches_block]); the block has [cstr_arity]
    fields ([den_block]). *)

From Stdlib Require Import List PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICSigmaCalculus PCUICReduction PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Compile Require Import Bytegen Emit SimCompile Sim SimProgram.
From VMC.Lambda Require Import Syntax Translate Eval Denote.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Section Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Local Abbreviation lot := (lambda_of_term Σ).
Local Abbreviation denote := (denote Σ).
Local Abbreviation wt := (welltyped Σ Γ).

Lemma eval_ok_of_wt ρ l v :
  eval ρ l v ->
  forall t σ, lot t = Some l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
  eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t'.
Proof.
  move: ρ l v.
  apply: (eval_mut
    (fun ρ l v _ => forall t σ, lot t = Some l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
       eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t')
    (fun ρ ls vs _ => forall ts σ, Forall2 (fun t l => lot t = Some l) ts ls ->
       Forall2 denote ρ σ -> Forall wt (map (subst σ 0) ts) ->
       eval_args_ok ρ ls vs /\
       exists ts', Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) (map (subst σ 0) ts) ts' /\
                   Forall2 denote vs ts')
    (fun f vs v _ => forall t ts, denote f t -> Forall2 denote vs ts -> wt (mkApps t ts) ->
       apply_ok f vs v /\ exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝* t' ∥ /\ denote v t')).
  - (* Lrel *)
    move=> {}ρ n {}v Hn t σ E Hρ Hwt.
    split; first exact: ok_rel.
    exact: (eval_sound_wt Σ wfΣ Γ _ _ _ (eval_rel _ _ _ Hn) _ _ E Hρ Hwt).
  - (* Llam *)
    move=> {}ρ ids b t σ E Hρ Hwt.
    split; first exact: ok_lam.
    exact: (eval_sound_wt Σ wfΣ Γ _ _ _ (eval_lam _ _ _) _ _ E Hρ Hwt).
  - (* Lapp *)
    move=> {}ρ f args vf vs {}v _ IHargs _ IHf _ IHapp t σ /lot_Lapp_inv [h [targs [-> [Eh Eargs]]]] Hρ Hwt.
    have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
      by apply: welltyped_mkApps_inv; rw -subst_mkApps.
    have [Okargs [ts' [Hargs Hvs]]] := IHargs _ _ Eargs Hρ Hwargs.
    have [Okf [tf [[Hf] Hdf]]] := IHf _ _ Eh Hρ Hwh.
    have [Hargs'] := Forall2_red_All2 _ _ _ _ Hargs.
    have Hred : Σ ;;; Γ |- subst σ 0 (mkApps h targs) ⇝* mkApps tf ts'.
      by rw subst_mkApps; apply: red_mkApps.
    have [Okapp [t' [[Ht'] Hd]]] := IHapp _ _ Hdf Hvs (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)).
    split; first exact: ok_app Okargs Okf Okapp.
    by exists t'; split => //; constructor; apply: red_trans Hred Ht'.
  - (* Lint *)
    move=> {}ρ tag t σ E Hρ Hwt.
    split; first exact: ok_int.
    exact: (eval_sound_wt Σ wfΣ Γ _ _ _ (eval_int _ _) _ _ E Hρ Hwt).
  - (* Lmakeblock *)
    move=> {}ρ tag args vs _ IHargs t σ
      /lot_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [-> [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]] Hρ Hwt.
    have Hwargs : Forall wt (map (subst σ 0) targs).
      move: Hwt; rw subst_mkApps map_app => /welltyped_mkApps_inv [_ /Forall_app []] //.
    have [Okargs [ts' [Hargs Hvs]]] := IHargs _ _ Eargs Hρ Hwargs.
    have [Hargs'] := Forall2_red_All2 _ _ _ _ Hargs.
    split; first exact: ok_makeblock.
    exists (mkApps (tConstruct ind c u) (map (subst σ 0) pars ++ ts')); split.
      constructor; rw subst_mkApps map_app /=.
      by apply: red_mkApps; [apply: refl_red | apply: All2_app => //; apply: All2_red_refl].
    have Hlen : cstr_arity cdecl = #|vs|.
      by rw -Ha -(length_map (subst σ 0) targs) (Forall2_length Hargs) (Forall2_length Hvs).
    apply: den_block; eauto; [by rw length_map | lia].
  - (* Lcase on a constant constructor *)
    move=> {}ρ ci pt sc brs tag b {}v _ IHsc Hnth _ IHb t σ
      /lot_Lcase_inv [p [c [tbrs [mib [oib [cs [bs [-> [Ec [Ei [Hnpar [Ep [Ebr Ebrs]]]]]]]]]]]]] Hρ Hwt; subst brs.
    have [Oksc [tc [[Hc] Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | |]; subst.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
    have Hnth' := Hnth.
    move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
    move: Hlb; rw nth_error_map Hbr => -[Eb].
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
    rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    have [Okb [t' [[Ht'] Hd]]] := IHb _ _ Eb Hρ (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    split; first exact: ok_case_int Oksc Hnth' Okb.
    exists t'; split => //; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on a block: the premise [#|ids| = #|vs|] comes from typing *)
    move=> {}ρ ci pt sc brs tag vs ids b {}v _ IHsc Htag0 Hnth _ IHb t σ
      /lot_Lcase_inv [p [c [tbrs [mib [oib [cs [bs [-> [Ec [Ei [Hnpar [Ep [Ebr Ebrs]]]]]]]]]]]]] Hρ Hwt; subst brs.
    have [Oksc [tc [[Hc] Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | |]; subst;
      last by lia.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    have Hnth' := Hnth.
    move: Hnth; rw /= Htag Hbs => -[Hids ?]; subst lb.
    have Hok : #|ids| = #|vs|.
      by rw -Hids List.length_rev length_map Hlen Ha.
    move: Hlb; rw nth_error_map Hbr => -[Eb].
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p) (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
      apply: iota_subst => //; last by rw Hnpar.
      by rw Hlen Ha (Forall2_length Hvs).
    have [Okb [t' [[Ht'] Hd]]] := IHb _ _ Eb Hρ' (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    split; first exact: ok_case_block Oksc Htag0 Hnth' Hok Okb.
    exists t'; split => //; constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on an accumulator *)
    move=> {}ρ ci pt sc brs a args _ IHsc t σ
      /lot_Lcase_inv [p [c [tbrs [mib [oib [cs [bs [-> [Ec [Ei [Hnpar [Ep [Ebr Ebrs]]]]]]]]]]]]] Hρ Hwt; subst brs.
    have [Oksc [tc [[Hc] Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    split; first exact: ok_case_accu.
    exists (tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs)).
    split; first by constructor; apply: red_case_c Hc.
    apply: (den_accu _ _ [] _ []) => //.
    by apply: da_switch; eauto.
  - (* Lsort *)
    move=> {}ρ s0 t σ E Hρ Hwt.
    split; first exact: ok_sort.
    exact: (eval_sound_wt Σ wfΣ Γ _ _ _ (eval_sort _ _) _ _ E Hρ Hwt).
  - (* Lind *)
    move=> {}ρ ind t σ E Hρ Hwt.
    split; first exact: ok_inductive.
    exact: (eval_sound_wt Σ wfΣ Γ _ _ _ (eval_inductive _ _) _ _ E Hρ Hwt).
  - (* Lprod *)
    move=> {}ρ dom codom vd vc Hd IHd Hc _ t σ E Hρ Hwt.
    split; last exact: (eval_sound_wt Σ wfΣ Γ _ _ _ (eval_prod _ _ _ _ _ Hd Hc) _ _ E Hρ Hwt).
    have [na [A [B [lb [Et [EA [EB Ec]]]]]]] := lot_Lprod_inv _ _ _ _ E; subst t codom.
    inversion Hc; subst.
    apply: ok_prod; last exact: ok_lam.
    by have [Okd _] := IHd _ _ EA Hρ (welltyped_prod_dom _ wfΣ _ _ _ _ Hwt).
  - (* no arguments *)
    move=> {}ρ ts σ Hts _ _; inversion Hts; subst.
    by split; [exact: ok_args_nil | exists []; split; constructor].
  - (* arguments *)
    move=> {}ρ l0 ls v0 vs _ IHl _ IHls ts σ Hts Hρ Hwts;
      inversion Hts as [| t0 ? ts0 ? Et0 Hts0]; subst.
    inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
    have [Okl [t' [Ht' Hd]]] := IHl _ _ Et0 Hρ Hwt0.
    have [Okls [ts' [Hts' Hds]]] := IHls _ _ Hts0 Hρ Hwts0.
    split; first exact: ok_args_cons.
    by exists (t' :: ts'); split; constructor.
  - (* exact application of a closure *)
    move=> {}ρ n b vs {}v Hne Hlen _ IHb t ts Hden Hvs Hwt.
    inversion Hden as [? σ0 t0 ? ? Hρ Hcs | | | |]; subst.
    have Hn : #|ts| = #|vs| by rw (Forall2_length Hvs).
    have [b0 [Eb0 [Hred]]] := clos_src_saturate Σ Γ _ _ _ σ0 ts Hcs Hn
      ltac:(by case: (vs) Hne => //= *; lia).
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ0).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have [Okb [t' [[Ht'] Hd]]] := IHb _ _ Eb0 Hρ' (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)).
    split; first exact: ok_apply_exact.
    by exists t'; split => //; constructor; apply: red_trans Hred Ht'.
  - (* partial application of a closure *)
    move=> {}ρ n b vs Hne Hlt t ts Hden Hvs _.
    split; first exact: ok_apply_partial.
    inversion Hden as [? σ0 t0 ? ? Hρ Hcs | | | |]; subst.
    have Hn : #|ts| = #|vs| by rw (Forall2_length Hvs).
    have [t1 [Hcs1 [Hred]]] := clos_src_partial Σ Γ _ _ _ σ0 ts Hcs
      ltac:(by rw Hn; split => //; case: (vs) Hne => //= *; lia).
    exists (subst (List.rev ts ++ σ0) 0 t1); split; first by constructor.
    rw -Hn; apply: den_clos => //.
    by apply: Forall2_app => //; apply: Forall2_rev.
  - (* over-application of a closure *)
    move=> {}ρ n b vs1 vs2 v1 {}v Hne1 Hlen Hne2 _ IHb _ IHapp t ts Hden Hvs.
    case/Forall2_app_inv_l: Hvs => ts1 [ts2 [Hvs1 [Hvs2 ->]]] Hwt.
    inversion Hden as [? σ0 t0 ? ? Hρ Hcs | | | |]; subst.
    have Hn : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have [b0 [Eb0 [Hred]]] := clos_src_saturate Σ Γ _ _ _ σ0 ts1 Hcs Hn
      ltac:(by case: (vs1) Hne1 => //= *; lia).
    have Hρ' : Forall2 denote (List.rev vs1 ++ ρ) (List.rev ts1 ++ σ0).
      by apply: Forall2_app => //; apply: Forall2_rev.
    move: Hwt; rw mkApps_app => Hwt.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt.
    have [Okb [t1 [[Ht1] Hd1]]] := IHb _ _ Eb0 Hρ' (welltyped_red _ wfΣ _ _ _ Hwt1 (sq Hred)).
    have Hred2 := red_mkApps_f _ _ ts2 (red_trans _ _ _ _ _ Hred Ht1).
    have [Okapp [t' [[Ht'] Hd]]] := IHapp _ _ Hd1 Hvs2 (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred2)).
    split; first exact: ok_apply_over Okb Okapp.
    exists t'; split => //; constructor.
    by apply: red_trans Hred2 Ht'.
  - (* application of an accumulator *)
    move=> a args vs Hne t ts Hden Hvs _.
    split; first exact: ok_apply_accu.
    inversion Hden as [| | | | ? ? h ts0 Ha Hts]; subst.
    exists (mkApps (mkApps h ts0) ts); split; first by constructor; apply: refl_red.
    by rw -mkApps_app; apply: den_accu => //; apply: Forall2_app.
Qed.

(** The block-arity premise of [eval_ok] holds on the translation of a
    well-typed term: evaluation ([eval]) and [eval_ok] coincide there. *)
Theorem eval_ok_of_typed ρ l v t σ T :
  eval ρ l v -> lot t = Some l -> Forall2 denote ρ σ ->
  Σ ;;; Γ |- subst σ 0 t : T -> eval_ok ρ l v.
Proof.
  move=> He Hl Hρ HT.
  by have [] := eval_ok_of_wt _ _ _ He _ _ Hl Hρ (iswelltyped HT).
Qed.

End Typed.

(** ** The whole compiler on well-typed terms

    [compile_program_correct] and [compile_program_safe] (SimProgram.v)
    with [eval] and typing in place of [eval_ok]. [wf_lam] (SimCompile.v)
    remains: it collects the compiler's own side conditions (immediate
    constant tags, fewer than 245 non-constant constructors, ...). *)
Section TypedProgram.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Variables (ge : glob_env) (ak : nat -> nat).

Theorem compile_program_correct_typed t σ T lam ρ v sp a envv x :
  lambda_of_term Σ t = Some lam -> eval ρ lam v -> Forall2 (denote Σ) ρ σ ->
  Σ ;;; Γ |- subst σ 0 t : T -> wf_lam #|ρ| lam ->
  let P := compile_program ge lam in
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak v0 w0) ->
  (exists w s', star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s' /\
     vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak v w /\ st_accu s' = w /\
     step_rel (pg_code P) (pg_globals P) s' (Halt s')) /\
  (forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s1 ->
     exists o, step (pg_code P) (pg_globals P) s1 = Some o).
Proof.
move=> Hl He Hρ HT Hwf P HFV.
have Hok := eval_ok_of_typed Σ wfΣ Γ _ _ _ _ _ _ He Hl Hρ HT.
split; first exact: compile_program_correct ge lam ak ρ v sp a envv x Hwf Hok HFV.
exact: (proj1 (compile_program_safe ge lam ak ρ v sp a envv x Hwf Hok HFV)).
Qed.

End TypedProgram.
