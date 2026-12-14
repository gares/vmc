(** * The block-arity premise of [eval_ok] follows from typing

    The compiler simulation (Sim.v) is proved for [eval_ok], which is L1
    evaluation ([eval], Eval.v) with the extra premise [#|ids| = #|vs|] in
    the rule of a match on a block: the selected branch binds as many
    variables as the matched block has fields (the VM's PUSHFIELDS pushes
    [#|ids|] fields). This file removes that deviation for well-typed terms:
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
From VMC.Lambda Require Import Syntax Translate Eval Otr Ctable Denote Optimize OptimizeCorrect.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Section Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
(** The compiled bodies of the constants of [Σ] are code for their bodies
    (Denote.v). *)
Context (Hcc : ccode_sound Σ).
Local Abbreviation eval := (eval (ccode Σ)).
Local Abbreviation eval_args := (eval_args (ccode Σ)).
Local Abbreviation apply := (apply (ccode Σ)).
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation eval_args_ok := (eval_args_ok (ccode Σ)).
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation otr := (otr Σ).
Local Abbreviation denote := (denote Σ).
Local Abbreviation wt := (welltyped Σ Γ).

Lemma eval_ok_of_wt ρ l v :
  eval ρ l v ->
  forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
  eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t'.
Proof.
  move: ρ l v.
  apply: (eval_mut
    (fun ρ l v _ => forall t σ, otr t l -> Forall2 denote ρ σ -> wt (subst σ 0 t) ->
       eval_ok ρ l v /\ exists t', ∥ Σ ;;; Γ |- subst σ 0 t ⇝* t' ∥ /\ denote v t')
    (fun ρ ls vs _ => forall ts σ, Forall2 otr ts ls ->
       Forall2 denote ρ σ -> Forall wt (map (subst σ 0) ts) ->
       eval_args_ok ρ ls vs /\
       exists ts', Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝* t' ∥) (map (subst σ 0) ts) ts' /\
                   Forall2 denote vs ts')
    (fun f vs v _ => forall t ts, denote f t -> Forall2 denote vs ts -> wt (mkApps t ts) ->
       apply_ok f vs v /\ exists t', ∥ Σ ;;; Γ |- mkApps t ts ⇝* t' ∥ /\ denote v t')).
  - (* Lrel *)
    move=> {}ρ n {}v Hn t σ E Hρ Hwt.
    split; first exact: ok_rel.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_rel _ _ _ Hn) _ _ E Hρ Hwt).
  - (* Llam *)
    move=> {}ρ ids b t σ E Hρ Hwt.
    split; first exact: ok_lam.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_lam _ _ _) _ _ E Hρ Hwt).
  - (* Lapp *)
    move=> {}ρ f args vf vs {}v _ IHargs _ IHf _ IHapp t σ
      /otr_Lapp_inv [h [targs [Hs [_ [Eh Eargs]]]]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    have [Hwh Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) targs).
      by apply: welltyped_mkApps_inv; rw -subst_mkApps.
    have [Okargs [ts' [Hargs Hvs]]] := IHargs _ _ Eargs Hρ Hwargs.
    have [Okf [tf [[Hf] Hdf]]] := IHf _ _ Eh Hρ Hwh.
    have [Hargs'] := Forall2_red_All2 _ _ _ _ Hargs.
    have Hred : Σ ;;; Γ |- subst σ 0 (mkApps h targs) ⇝* mkApps tf ts'.
      by rw subst_mkApps; apply: red_mkApps.
    have [Okapp [t' [[Ht'] Hd]]] := IHapp _ _ Hdf Hvs (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred)).
    split; first exact: ok_app Okargs Okf Okapp.
    exists t'; split => //; apply: (red_sq_trans _ _ _ _ _ Hr0).
    by constructor; apply: red_trans Hred Ht'.
  - (* Lint *)
    move=> {}ρ tag t σ E Hρ Hwt.
    split; first exact: ok_int.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_int _ _) _ _ E Hρ Hwt).
  - (* Lmakeblock *)
    move=> {}ρ tag args vs _ IHargs t σ
      /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    have Hwargs : Forall wt (map (subst σ 0) targs).
      move: Hwt; rw subst_mkApps map_app => /welltyped_mkApps_inv [_ /Forall_app []] //.
    have [Okargs [ts' [Hargs Hvs]]] := IHargs _ _ Eargs Hρ Hwargs.
    have [Hargs'] := Forall2_red_All2 _ _ _ _ Hargs.
    split; first exact: ok_makeblock.
    exists (mkApps (tConstruct ind c u) (map (subst σ 0) pars ++ ts')); split.
      apply: (red_sq_trans _ _ _ _ _ Hr0).
      constructor; rw subst_mkApps map_app /=.
      by apply: red_mkApps; [apply: refl_red | apply: All2_app => //; apply: All2_red_refl].
    have Hlen : cstr_arity cdecl = #|vs|.
      by rw -Ha -(length_map (subst σ 0) targs) (Forall2_length Hargs) (Forall2_length Hvs).
    apply: den_block; eauto; [by rw length_map | lia].
  - (* Lcase on a constant constructor *)
    move=> {}ρ ci pt sc brs tag b {}v _ IHsc Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    have [Oksc [tc [[Hc] Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | |]; subst.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
    have Hnth' := Hnth.
    move: Hnth; rw /= Htag Hcs => -[?]; subst lb.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 p) c' u tbrs br pars [] σ Hbr.
    rw Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
    have [Okb [t' [[Ht'] Hd]]] := IHb _ _ Eb Hρ (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    split; first exact: ok_case_int Oksc Hnth' Okb.
    exists t'; split => //; apply: (red_sq_trans _ _ _ _ _ Hr0); constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on a block *)
    move=> {}ρ ci pt sc brs tag vs ids b {}v _ IHsc Htag0 Hnth _ IHb t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    have [Oksc [tc [[Hc] Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci p c tbrs) ⇝*
                  tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs).
      exact: red_case_c Hc.
    have Hwc := welltyped_red _ wfΣ _ _ _ Hwt (sq Hred).
    inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | |]; subst;
      last by lia.
    have Hind := welltyped_case_ctor _ wfΣ _ _ _ _ _ _ _ _ Hwc; subst ind.
    have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
    move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
    have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
      branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
    have Hnth' := Hnth.
    move: Hnth; rw /= Htag Hbs => -[Hids ?]; subst lb.
    have Hok : #|ids| = #|vs|.
      by rw -Hids List.length_rev length_map Hlen Ha.
    move: Hlb; rw nth_error_map => Hlb.
    have [lb' [Hlb' Eb]] := nth_error_Forall2_l _ _ _ _ _ Elbs Hbr.
    move: Hlb; rw Hlb' => -[?]; subst lb'.
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ).
      by apply: Forall2_app => //; apply: Forall2_rev.
    have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 p) (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                   (map_branches_k (subst σ) id 0 tbrs) ⇝ subst (List.rev ts ++ σ) 0 (bbody br).
      apply: iota_subst => //; last by rw Hnpar.
      by rw Hlen Ha (Forall2_length Hvs).
    have [Okb [t' [[Ht'] Hd]]] := IHb _ _ Eb Hρ' (welltyped_red _ wfΣ _ _ _ Hwc (sq (red1_red _ _ _ _ Hiota))).
    split; first exact: ok_case_block Oksc Htag0 Hnth' Hok Okb.
    exists t'; split => //; apply: (red_sq_trans _ _ _ _ _ Hr0); constructor.
    by apply: red_trans Hred _; apply: red_step Ht'.
  - (* Lcase on an accumulator *)
    move=> {}ρ ci pt sc brs a args _ IHsc t σ
      /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
        [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hwt0;
      subst brs pt.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    have [Oksc [tc [[Hc] Hdc]]] := IHsc _ _ Ec Hρ (welltyped_case_scrut _ wfΣ _ _ _ _ _ Hwt).
    split; first exact: ok_case_accu.
    exists (tCase ci (map_predicate_k id (subst σ) 0 p) tc (map_branches_k (subst σ) id 0 tbrs)).
    split; first by apply: (red_sq_trans _ _ _ _ _ Hr0); constructor; apply: red_case_c Hc.
    apply: (den_accu _ _ [] _ []) => //.
    by apply: da_switch; eauto.
  - (* Lsort *)
    move=> {}ρ s0 t σ E Hρ Hwt.
    split; first exact: ok_sort.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_sort _ _) _ _ E Hρ Hwt).
  - (* Lind *)
    move=> {}ρ ind t σ E Hρ Hwt.
    split; first exact: ok_inductive.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_inductive _ _) _ _ E Hρ Hwt).
  - (* Lprod: the codomain is a closure, the domain is evaluated *)
    move=> {}ρ dom codom vd vc _ IHd Hc _ t σ
      /otr_Lprod_inv_body [na [A [B [ids [b [Hs [EA [Ec [Hn [HB Hb]]]]]]]]]] Hρ Hwt0; subst codom.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    inversion Hc; subst.
    have [Okd [A' [[HA] HdA]]] := IHd _ _ EA Hρ (welltyped_prod_dom _ wfΣ _ _ _ _ Hwt).
    split; first exact: ok_prod Okd (ok_lam _ _ _).
    exists (tProd na A' (subst σ 1 B)); split.
      by apply: (red_sq_trans _ _ _ _ _ Hr0); constructor; rw /=; apply: red_prod_l.
    exact: den_prod HdA Hρ Hn HB Hb.
  - (* Llet: the definition is evaluated, then the body *)
    move=> {}ρ na d b vd {}v _ IHd _ IHb t σ
      /otr_Llet_inv [h [pre [a [post [Hs [Ea Eb]]]]]] Hρ Hwt0.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    have [_ Hwargs] : wt (subst σ 0 h) /\ Forall wt (map (subst σ 0) (pre ++ a :: post)).
      by apply: welltyped_mkApps_inv; rw -subst_mkApps.
    have Hwa : wt (subst σ 0 a).
      by move: Hwargs; rw map_app /= => /Forall_app [_ /Forall_cons_iff []].
    have [Okd [a' [[Ha'] Hda]]] := IHd _ _ Ea Hρ Hwa.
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
    rw -E in Hred Hwb.
    have [Okb [t' [[Ht'] Hd]]] := IHb _ _ Eb (Forall2_cons _ _ Hda Hρ) Hwb.
    split; first exact: ok_let Okd Okb.
    exists t'; split => //; apply: (red_sq_trans _ _ _ _ _ Hr0).
    by constructor; apply: red_trans Hred Ht'.
  - (* Lval *)
    move=> {}ρ c t σ E Hρ Hwt.
    split; first exact: ok_val.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_val _ _) _ _ E Hρ Hwt).
  - (* Lfix *)
    move=> {}ρ init defs t σ E Hρ Hwt.
    split; first exact: ok_fix.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_fix _ _ _) _ _ E Hρ Hwt).
  - (* Lproj on a block *)
    move=> {}ρ p c tag vs {}v Hc IHc Hn t σ E Hρ Hwt.
    have [tc0 [Hs Ec]] := otr_Lproj_inv _ _ _ _ E.
    have [Hwt' _] := sred_wt _ wfΣ _ _ _ _ Hs Hwt.
    have [Okc _] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt').
    split; first exact: ok_proj Okc Hn.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_proj _ _ _ _ _ _ Hc Hn) _ _ E Hρ Hwt).
  - (* Lproj on an accumulator *)
    move=> {}ρ p c a args Hc IHc t σ E Hρ Hwt.
    have [tc0 [Hs Ec]] := otr_Lproj_inv _ _ _ _ E.
    have [Hwt' _] := sred_wt _ wfΣ _ _ _ _ Hs Hwt.
    have [Okc _] := IHc _ _ Ec Hρ (welltyped_proj_scrut _ wfΣ _ _ _ Hwt').
    split; first exact: ok_proj_accu Okc.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_proj_accu _ _ _ _ _ Hc) _ _ E Hρ Hwt).
  - (* Lconst, defined: delta, then the evaluation of the body *)
    move=> {}ρ kn mask b {}v Hkn _ IHb t σ /otr_Lconst_inv Hs _ Hwt0.
    have [Hwt Hr0] := sred_wt _ wfΣ _ _ _ _ Hs Hwt0.
    have [decl [body [Hdecl [Hbody [Hu Hb]]]]] := Hcc _ _ _ Hkn.
    have Hδ : Σ ;;; Γ |- tConst kn [] ⇝* body.
      have Hd : red1 Σ Γ (tConst kn []) (subst_instance [] body).
        exact: (@red_delta _ _ _ _ _ Hdecl [] Hbody).
      by apply: red1_red; move: Hd; rw Hu.
    have Hwb : wt (subst [] 0 body).
      by rw subst_empty; apply: welltyped_red _ wfΣ _ _ _ Hwt (sq Hδ).
    have [Okb [t' [[Ht'] Hd]]] := IHb _ _ Hb (Forall2_nil _) Hwb.
    split; first exact: ok_const Hkn Okb.
    exists t'; split => //; apply: (red_sq_trans _ _ _ _ _ Hr0); constructor.
    by apply: red_trans Hδ _; rw subst_empty in Ht'.
  - (* Lconst, without compiled body *)
    move=> {}ρ kn Hkn t σ E Hρ Hwt.
    split; first exact: ok_const_accu Hkn.
    exact: (eval_sound_wt Σ wfΣ Γ Hcc _ _ _ (eval_const_accu _ _ Hkn) _ _ E Hρ Hwt).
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
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | |]; subst.
    have Hn' : #|ts| = #|vs| by rw (Forall2_length Hvs).
    have Hρ' : Forall2 denote (List.rev vs ++ ρ) (List.rev ts ++ σ0).
      by apply: Forall2_app => //; apply: Forall2_rev.
    rw -subst_saturate_gen Hn' in Hwt *.
    have [Okb Hres] := IHb _ _ Hb Hρ' Hwt.
    by split; first exact: ok_apply_exact.
  - (* partial application of a closure *)
    move=> {}ρ n b vs Hne Hlt t ts Hden Hvs _.
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | |]; subst.
    have Hn' : #|ts| = #|vs| by rw (Forall2_length Hvs).
    split; first exact: ok_apply_partial.
    exists (mkApps (subst σ0 0 t0) ts); split; first by constructor; apply: refl_red.
    rw -subst_saturate_gen -Hn'; apply: den_clos.
    + by apply: Forall2_app => //; apply: Forall2_rev.
    + lia.
    + exact: lam_like_rels.
    + by rw mkApps_lift_rels //; lia.
  - (* over-application of a closure *)
    move=> {}ρ n b vs1 vs2 v1 {}v Hne1 Hlen Hne2 _ IHb _ IHapp t ts Hden Hvs.
    case/Forall2_app_inv_l: Hvs => ts1 [ts2 [Hvs1 [Hvs2 ->]]] Hwt.
    inversion Hden as [? σ0 t0 ? ? Hρ Hn Hl Hb | | | | |]; subst.
    have Hn' : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have Hρ' : Forall2 denote (List.rev vs1 ++ ρ) (List.rev ts1 ++ σ0).
      by apply: Forall2_app => //; apply: Forall2_rev.
    move: Hwt; rw mkApps_app => Hwt.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt.
    rw -subst_saturate_gen Hn' in Hwt1.
    have [Okb [t1 [[Ht1] Hd1]]] := IHb _ _ Hb Hρ' Hwt1.
    rw -Hn' subst_saturate_gen in Ht1.
    have Hred2 := red_mkApps_f _ _ ts2 Ht1.
    have [Okapp [t' [[Ht'] Hd]]] := IHapp _ _ Hd1 Hvs2 (welltyped_red _ wfΣ _ _ _ Hwt (sq Hred2)).
    split; first exact: ok_apply_over Okb Okapp.
    exists t'; split => //; constructor.
    by apply: red_trans Hred2 Ht'.
  - (* application of an accumulator *)
    move=> a args vs Hne t ts Hden Hvs _.
    inversion Hden as [| | | | ? ? h ts0 Ha Hts |]; subst.
    split; first exact: ok_apply_accu.
    exists (mkApps (mkApps h ts0) ts); split; first by constructor; apply: refl_red.
    by rw -mkApps_app; apply: den_accu => //; apply: Forall2_app.
  - (* partial application of a fixpoint *)
    move=> {}ρ defs i args vs d Hne Hd Hle t ts Hden Hvs _.
    split; first exact: ok_apply_fix_partial Hne Hd Hle.
    inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs]; subst.
    exists (mkApps (mkApps (subst σ0 0 (tFix mfix i)) ts0) ts).
    split; first by constructor; apply: refl_red.
    by rw -mkApps_app; apply: den_fix => //; apply: Forall2_app.
  - (* a fixpoint stuck on an accumulator *)
    move=> {}ρ defs i args vs d a aargs Hne Hd Hnth t ts Hden Hvs _.
    split; first exact: ok_apply_fix_accu Hne Hd Hnth.
    inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs]; subst.
    have Hall := Forall2_app Hargs Hvs.
    have [tacc [Htacc Hdacc]] := Forall2_nth_error_Some _ _ Hall Hnth.
    exists (mkApps (mkApps (subst σ0 0 (tFix mfix i)) (firstn (lf_rarg d) (ts0 ++ ts) ++ [tacc]))
              (skipn (S (lf_rarg d)) (ts0 ++ ts))).
    split.
      rw -!mkApps_app -app_assoc /= (firstn_skipn_middle _ _ Htacc).
      by constructor; apply: refl_red.
    apply: den_accu; last exact: Forall2_skipn.
    apply: da_fix Hdacc Hρ Hdefs (Forall2_firstn _ _ _ _ Hall) Hd _.
    by apply: firstn_length_le; have := nth_error_Some_length Hnth; lia.
  - (* unfolding of a fixpoint, with exactly as many arguments as its body *)
    move=> {}ρ defs i args vs d ids b vr {}v Hne Hd Hbody Hnth Hctor Hlen _ IHb t ts Hden Hvs Hwt.
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red Σ Γ _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
    have Hwt' := welltyped_red _ wfΣ _ _ _ Hwt Hr.
    have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
    have Hρ' : Forall2 denote (List.rev (args ++ vs) ++ fix_env ρ defs) (List.rev ts' ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    rw -subst_saturate_gen Hn' in Hwt'.
    have [Okb [t' [Ht' Hd']]] := IHb _ _ Hb Hρ' Hwt'.
    split; first exact: ok_apply_fix_exact Hne Hd Hbody Hnth Hctor Hlen Okb.
    exists t'; split => //; apply: (red_sq_trans _ _ _ _ _ Hr).
    by rw -subst_saturate_gen Hn'.
  - (* unfolding of a fixpoint, with fewer arguments than its body *)
    move=> {}ρ defs i args vs d ids b vr Hne Hd Hbody Hnth Hctor Hlt t ts Hden Hvs _.
    split; first exact: ok_apply_fix_grab Hne Hd Hbody Hnth Hctor Hlt.
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red Σ Γ _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
    have Hn' : #|ts'| = #|args ++ vs| by rw (Forall2_length Hall).
    exists (mkApps (subst σ' 0 t0) ts'); split => //.
    rw -subst_saturate_gen -Hn'; apply: den_clos.
    + by apply: Forall2_app => //; apply: Forall2_rev.
    + lia.
    + exact: lam_like_rels.
    + by rw mkApps_lift_rels //; lia.
  - (* unfolding of a fixpoint, with more arguments than its body *)
    move=> {}ρ defs i args vs vs1 vs2 d ids b vr v1 {}v Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2
      _ IHb _ IHapp t ts Hden Hvs Hwt.
    have [σ' [t0 [ts' [Hr [Hσ' [Hl0 [Hb Hall]]]]]]] :=
      fix_unfold_red Σ Γ _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hd Hbody Hnth Hctor.
    have Hwt' := welltyped_red _ wfΣ _ _ _ Hwt Hr.
    move: Hall; rw Heq => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
    have Hn' : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
    have Hρ' : Forall2 denote (List.rev vs1 ++ fix_env ρ defs) (List.rev ts1 ++ σ').
      by apply: Forall2_app => //; apply: Forall2_rev.
    rw mkApps_app in Hwt'.
    have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ _ _ Hwt'.
    rw -subst_saturate_gen Hn' Hlen1 in Hwt1.
    have [Okb [t1 [[Ht1] Hd1]]] := IHb _ _ Hb Hρ' Hwt1.
    rw -Hlen1 -Hn' subst_saturate_gen in Ht1.
    have Hred2 := red_mkApps_f _ _ ts2 Ht1.
    have [Okapp [t' [[Ht'] Hd']]] := IHapp _ _ Hd1 Hvs2 (welltyped_red _ wfΣ _ _ _ Hwt' (sq Hred2)).
    split; first exact: ok_apply_fix_over Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2 Okb Okapp.
    exists t'; split => //; apply: (red_sq_trans _ _ _ _ _ Hr); rw mkApps_app; constructor.
    exact: red_trans Hred2 Ht'.
Qed.

(** The block-arity premise of [eval_ok] holds on the translation of a
    well-typed term: evaluation ([eval]) and [eval_ok] coincide there. *)
Theorem eval_ok_of_typed ρ l v t σ T :
  eval ρ l v -> otr t l -> Forall2 denote ρ σ ->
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
(** The table of compiled bodies of [Σ] (Denote.v, OptimizeCorrect.v). *)
Context (Hcc : ccode_sound Σ) (Halias : alias_ok Σ (ccode Σ)) (Hnm : no_masks (ccode Σ)).

Theorem compile_program_correct_typed t σ T lam ρ v sp a envv x :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> eval (ccode Σ) ρ lam v ->
  Forall2 (denote Σ) ρ σ -> Σ ;;; Γ |- subst σ 0 t : T -> wf_lam #|ρ| lam ->
  let P := compile_program ge lam in
  const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v0 w0) ->
  (exists w s', star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s' /\
     vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v w /\ st_accu s' = w /\
     step_rel (pg_code P) (pg_globals P) s' (Halt s')) /\
  (forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s1 ->
     exists o, step (pg_code P) (pg_globals P) s1 = Some o).
Proof.
move=> Hl He Hρ HT Hwf P Hcs HFV.
have Hok := eval_ok_of_typed Σ wfΣ Γ Hcc _ _ _ _ _ _ He (vm_lambda_otr _ _ Halias Hnm _ _ Hl) Hρ HT.
split; first exact: compile_program_correct ge lam ak (ccode Σ) ρ v sp a envv x Hwf Hok Hcs HFV.
exact: (proj1 (compile_program_safe ge lam ak (ccode Σ) ρ v sp a envv x Hwf Hok Hcs HFV)).
Qed.

(** The dynamic conditions of the C handlers on every state of the run. *)
Theorem compile_program_dyn_typed t σ T lam ρ v sp a envv x :
  vm_lambda_of_term Σ (ccode Σ) t = Some lam -> eval (ccode Σ) ρ lam v ->
  Forall2 (denote Σ) ρ σ -> Σ ;;; Γ |- subst σ 0 t : T -> wf_lam #|ρ| lam ->
  let P := compile_program ge lam in
  const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v0 w0) ->
  forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s1 ->
    Dyn.dyn (pg_code P) s1.
Proof.
move=> Hl He Hρ HT Hwf P Hcs HFV.
have Hok := eval_ok_of_typed Σ wfΣ Γ Hcc _ _ _ _ _ _ He (vm_lambda_otr _ _ Halias Hnm _ _ Hl) Hρ HT.
exact: compile_program_dyn ge lam ak (ccode Σ) ρ v sp a envv x Hwf Hok Hcs HFV.
Qed.

End TypedProgram.
