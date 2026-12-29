(** * The main theorem, first version: VM conversion is sound

    A step towards [Top.vm_conv_sound], the theorem to review. Its later
    versions (ConvM.v, HaltingTyped.v, MainL3.v, MainL3Typed.v) build on
    [vm_conv_sound]; [side_pre_pi] proves the precondition of the C loop.

    The target: for a well-formed [Σ] and [t1], [t2] well typed in
    [Γ], if the modelled VM conversion test, run on the bytecode that the
    modelled compiler produces and executed by the verified C interpreter,
    says [t1 ≡ t2] for the conversion problem [pb], then [pbη pb Σ Γ t1 t2]
    ([Σ ;;; Γ |- t1 =η t2] for [Conv], [t1 ≤η t2] for [Cumul]).

    [vm_conv_sound] states it for the primitive-free fragment as it stands
    today. Each side [ti] is

    - translated and optimised as the VM does ([vm_lambda_of_term], which
      is defined on the fragment only, so it implies primitive-freeness)
      and compiled ([compile_program gei], the bytecode [Pi]; each side has
      its own compiler environment [gei]);
    - loaded in an L3 state [σ0i] (pc 0, the free variables of [Γ] in the
      closure environment [envvi], as [Vmsymtable.slot_for_fv] builds
      them: the accumulators of the levels [#|Γ| - 1 - j], i.e. [rel_env],
      the environment of [Conv.conv_term_sound]), with the global data at
      [gdpi];
    - run by the verified C loop [rocq_interprete_slice] to a final state
      [σ1i] with result word [ri]: [Hruni] and [Hfinali] are the two pure
      conjuncts of the loop's postcondition (Repr/LoopInt63.v), as in
      [Slice.slice_theorem_full];

    and the conversion test accepts the two results: [Hconv] says that
    [conv_val Σ pb #|Γ|] (Lambda/Conv.v, the L1 model of [Vconv.conv_val])
    holds of the L1 values of the terms that the result words represent
    ([reads]: [repr_val] from the word to an L2 value, [vrel] from the L1
    value to it). Under the relation [R] of [Conv.vm_inv] ("the VM may
    compare [t1] and [t2] in [Γ]"), the conclusion is
    [∥ pbηp pb Σ Γ t1 t2 ∥].

    ** Composition

    - Per side ([side_reads]): the L1 value [vi] of the code is an
      [eval_ok] evaluation ([eval_ok_rel_env], from typing), so the L1 → L2
      simulation ([compile_program_correct], [compile_program_safe]) and
      the L3 → L2 refinement of [vm_step_full]
      ([Slice.vm_step_full_runs_refine]) give an L2 value [wi] with
      [repr_val wi ri] and [vrel vi wi]: this is [Slice.slice_gen]'s
      argument, and [Slice.slice_theorem_full] for the free-variable
      environment of [Γ] (see below).
    - Both sides: [Hconv] on [v1], [v2], then [Conv.conv_term_sound].

    ** Why not [slice_theorem_full] verbatim

    [slice_theorem_full] takes the environment [ρ] with a substitution [σ]
    it denotes ([Forall2 (denote Σ) ρ σ]) and the typing of [subst σ 0 t].
    [denote] reads a variable atom [Arel n] as the de Bruijn index [n],
    while the VM (and [conv_val]) uses levels: the environment of [Γ] is
    [rel_env #|Γ|] (index [i] ↦ level [#|Γ| - 1 - i]), which denotes the
    reversal [rels #|Γ|], and [subst (rels #|Γ|) 0 t] is in general not
    well typed. The typing is only used to obtain [eval_ok] (the block
    arities of matches); [eval_ok_rel_env] obtains it on the reindexed
    evaluation ([ConvLift.reindex], whose environment denotes the identity
    substitution) and renames back ([eval_ok_ren]). For [Γ = []] the two
    coincide.

    ** Hypotheses and what discharges them

    - [wf Σ] (section), [HR : vm_inv Σ R] (section) and [HR12 : R Γ t1 t2]:
      the VM's test is only sound on terms it may compare. The intended
      instance of [R] is "[t1] and [t2] are well typed in [Γ] with
      convertible types, or are both types", i.e. "t, u well
      typed" plus "of the same type" (what the kernel guarantees before
      calling the VM). That this instance satisfies [vm_inv] needs the
      metatheory of PCUIC with eta (subject reduction, uniqueness of types,
      injectivity of products and inductive types up to eta), which
      MetaRocq does not provide: open.
    - [Htrans1], [Htrans2] ([vm_lambda_of_term Σ (ccode Σ) ti = Some li]):
      the fragment (no primitives, ...). Constants are translated against
      the table [ccode Σ] of compiled constant bodies (Lambda/Ctable.v),
      and L1 evaluates them with that table ([eval (ccode Σ)]).
    - [Hmk] (section, [Denote.masks_ok Σ]): genlambda erases the unused
      parameters of a constant (the dummy [Lint 0] in their place,
      [Otr.o_mask]); the erasure is sound ([Denote.eval_sound_wt]) when
      the dummy has a denotation, a constant constructor of tag 0 of an
      inductive type of [Σ], or when no compiled body has a mask. [wf Σ]
      alone gives the soundness of the table
      ([CtableSound.ccode_soundness]: each body is code for the body of its
      constant), [ccode_alias_ok] and [ccode_consts].
    - [Hgdc1], [Hgdc2] (section, [Slice.const_gd_ok gei]; [Hgdc] in the
      lemmas on one side): the global data of the
      constants have no foreign word in field 1, as [gd_tailcall] of
      Refine/Sim.v requires. The value of a constant may be a fixpoint
      ([Vinfix]): only the slots MAKESWITCHBLOCK reads must not be one, and
      compiled code puts switch annotations there ([CodeBound.annot_ok],
      Compile/Static.v).
    - [Hcs1], [Hcs2] ([const_slots] at [noslot]): the global data that
      the loader puts in the slot of each constant the program names are
      related ([vrel]) to the constant's L1 value: [Vmsymtable]'s linking
      (a loader hypothesis). [Pi] is the linked code image (Slice.v): the
      program's code followed by the code of the bodies of the linked
      constants ([ge_link gei]), so the slot of a constant may hold a
      closure into the code of its body.
    - [Hvb] ([side_pre] only): the code pointers of the global data of the
      constants are instruction boundaries of the image, the premise of
      [Static.globals_vb]; [Hlk] ([side_pre] only, [Static.link_wf]): the
      linked bodies satisfy the compiler's side conditions, so that the
      static checks cover their code (it holds when no body is linked).
    - [Hwf1], [Hwf2] ([wf_lam #|Γ| li]): the compiler's side conditions
      (immediate constant tags, sizes that fit the operands of SWITCH,
      fewer than [2 ^ 31] functions in a block of fixpoints, projection
      indices below [2 ^ 31], scoping); to be derived from the well-formedness of the inductive
      declarations of [Σ] and the translation.
    - [Hterm1], [Hterm2] (L1 termination, [exists v, eval (ccode Σ) (rel_env #|Γ|) li v]):
      the simulation goes forward only. To be discharged by the converse
      simulation (an L2 run to STOP comes from an L1 evaluation) or by
      normalization (a MetaRocq assumption) plus L1 progress.
    - Loading, per side: [Hfvi] ([fv_loaded]: the free variables of the
      program are the accumulators of [rel_env #|Γ|] in [envvi]; vacuous
      for [Γ = []], [Slice.fv_loaded_closed]), [Hloadi] ([repr_state]
      of the initial L2 state), [Hgdi] (the global data at [gdpi]): what
      the caller of the interpreter sets up; to be discharged by a model
      of [Vmbytegen]'s loading and of [Vmsymtable.slot_for_fv].
    - [Hprog_acci] ([prog_acc]: a position of the loaded code holds
      ACCUMULATE, L3's stand-in for the static [accumulate] code; the code
      image ends with one, [Slice.compile_program_acc]) and
      [Hprog_int32_i] ([prog_int32]: the code words are int32; true of the
      C array [vl_prog], a check on the concrete program): the hypotheses
      of the L3 → L2 refinement (Refine/Sim.v).
    - [Hruni], [Hfinali]: the C loop's postcondition. Calling the loop
      needs its precondition [vm_safe_pa]; [side_pre_pi] derives it for
      each side, given the static stack check of the compiled code
      ([StackCheck.stack_ok], decidable), the stack-capacity invariant of
      the loaded state ([StackCheck.inv], e.g. by [StackCheck.inv_init]:
      256 free words, as after the [CHECK_STACK(0)] of [rocq_interprete]'s
      entry), the bound [Boundary.prog_small] on the code words,
      [StaticSyn.wf_branches], loaded values with no code pointer into
      the program ([CodeBound.nocode]) and a loaded [rocq_extra_args] at
      most the loaded stack size (the pending arguments then stay on the
      stack, [compile_program_pending], which, with the capacity bound
      [Types.stack_max] of the loop's runs, keeps [rocq_extra_args] in
      range: [Progress.l2_extra]), the computed check of the array
      literals of the code ([ProgCheck.lit_check]) and a loaded heap with
      no dangling pointer ([GC.wf_ptrs]); the static conditions hold at the
      instruction boundaries of compiled code (Compile/Static.v), the
      dynamic ones on the run of compiled code ([compile_program_dyn],
      Machine/Dyn.v).
    - [Hconv]: the conversion test accepts the results (see the gap).

    The atom-key maps [aki] (of [vrel]), the foreign-word maps [fwi] and
    the positions [acci] (of [repr_val]) are free parameters.

    ** The gap

    Rocq's VM conversion ([Vconv.vm_conv]) runs the interpreter once per
    side and then compares the two OCaml values with [conv_val], which
    re-enters the machine: it applies closures to fresh variables
    ([Vm.apply_whd], [decompose_vfun2]: eta and function bodies), runs the
    return-type code of a stuck match ([type_of_switch]) and its branches
    on constructors applied to fresh variables ([branch_of_switch]). In
    Conv.v these re-entries are L1 evaluations ([eval]/[apply] premises
    of [conv_val]), not further C runs, and [conv_val] itself is an L1
    relation, not the OCaml code on words. So the theorem covers: both top-level
    evaluations are C runs (L3/L4) related to L1 and to PCUIC; the
    comparison and its re-entries are modelled at L1. What remains:
    - an L3 model of the comparison on words ([vconv.ml] on [repr_val]
      values) and its refinement to [conv_val] on the values read
      ([reads]), which would turn [Hconv] into "the L3 test answers
      yes";
    - each re-entry as a C run: [apply_whd] / [branch_of_switch] /
      [type_of_switch] start the interpreter on an existing closure (or
      match code) with fresh accumulators as arguments; relating them to
      the L1 [apply]/[run_switch]/[eval] premises is a slice theorem for
      runs that start inside compiled code (the L1–L2 simulation of
      [apply] plus [vm_run_full_refine]), not only at pc 0;
    - the trusted-base assumption that [vconv.ml] agrees with the model
      (physical-equality shortcuts, fresh-variable order, [branch_arg]
      after rocq-prover/rocq PR #22811; Conv.v's header). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICOnFreeVars
  PCUICTyping.
From VMC.Spec Require Import ConvEta CumulEta.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck CodeBound Dyn.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Denote Optimize OtrInst OptimizeCorrect
  ConvLift Conv Ctable CtableSound.
From VMC.Repr Require Model ModelCofix ModelInt63 LoopCofix ModelParrayStep GC.
From VMC.Refine Require SimInt63 SimParray SafeParray ProgCheck AdoptInv.
From VMC.Refine Require Repr Safe SafeCofix Boundary.
From VMC.Compile Require StaticSyn Static.
From VMC.Refine Require Sim SimFull.
From VMC.Main Require Import Slice SliceSafe.
From VMC.Spec Require Import EtaInv.
From VMC.Lambda Require Import VmInv VmEta VmEtaCase.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Renaming the free-variable levels of an [eval_ok] evaluation

    [ConvLift.eval_ren] for [eval_ok] (Compile/Sim.v): the block-arity
    premise does not look at the values' variables. *)

Combined Scheme eval_ok_all from eval_ok_mut, eval_args_ok_mut, apply_ok_mut.

Lemma eval_ok_ren_all4 G f :
  (forall ρ l v, eval_ok G ρ l v -> eval_ok G (map (ren_val f) ρ) l (ren_val f v)) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs ->
     eval_args_ok G (map (ren_val f) ρ) ls (map (ren_val f) vs)) /\
  (forall g vs v, apply_ok G g vs v ->
     apply_ok G (ren_val f g) (map (ren_val f) vs) (ren_val f v)) /\
  (forall v w, force_ok G v w -> force_ok G (ren_val f v) (ren_val f w)).
Proof.
apply: eval_ok_all_mut => /=.
- move=> ρ n v E; constructor; by rw nth_error_map E.
- move=> ρ ids b; exact: ok_lam.
- move=> *; econstructor; eauto.
- move=> *; econstructor.
- move=> *; econstructor; eauto.
- move=> *; econstructor; eauto.
- move=> ρ ci pt sc brs tag vs ids b v _ IHsc Htag Hnth Hlen _ IHb.
  apply: ok_case_block IHsc Htag Hnth _ _; first by rw length_map.
  by rw -map_rev_app.
- move=> ρ ci pt sc brs a args _ IHsc; exact: ok_case_accu IHsc.
- by move=> ρ s Hs; apply: ok_sort; rw cur_inst_ren.
- move=> *; econstructor.
- move=> *; econstructor; eauto.
- move=> *; econstructor; eauto.
- by move=> ρ c; rw ren_sconst; constructor.
- by move=> *; apply: ok_fix.
- move=> ρ p c tag vs v _ IH Ht Hn; apply: ok_proj IH Ht _; by rw nth_error_map Hn.
- move=> ρ p c a args _ IH; exact: ok_proj_accu IH.
- move=> ρ kn m b v Hk _ IH; exact: ok_const Hk IH.
- move=> ρ kn Hk; exact: ok_const_accu.
- by move=> ρ i; exact: ok_uint.
- move=> ρ kn op args xs r _ IHa Hr /=.
  have E : map (ren_val f) (map Vint xs) = map Vint xs by elim: (xs) => //= x xs' ->.
  rw E in IHa.
  have -> : ren_val f (value_of_prim_res r) = value_of_prim_res r by case: (r) => [?|[]|[]|[]|[]].
  exact: ok_prim IHa Hr.
- move=> ρ kn op args vs _ IHa Hi Hg; apply: ok_prim_accu IHa _ Hg.
  have -> : forallb is_imm (map (ren_val f) vs) = forallb is_imm vs.
    by elim: (vs) => //= v vs' ->; case: v.
  exact: Hi.
- by move=> *; apply: ok_cofix.
- move=> ρ ci pt sc brs ρc defs i args tag b v _ IHsc _ IHf Hnth _ IHb.
  exact: ok_case_cofix_int IHsc IHf Hnth IHb.
- move=> ρ ci pt sc brs ρc defs i args tag vs ids b v _ IHsc _ IHf Htag Hnth Hlen _ IHb.
  apply: ok_case_cofix_block IHsc IHf Htag Hnth _ _; first by rw length_map.
  by rw -map_rev_app.
- move=> ρ ci pt sc brs ρc defs i args a aargs _ IHsc _ IHf.
  exact: ok_case_cofix_accu IHsc IHf.
- move=> ρ p c ρc defs i args tag vs v _ IH _ IHf Ht Hn.
  apply: ok_proj_cofix IH IHf Ht _; by rw nth_error_map Hn.
- move=> ρ p c ρc defs i args a aargs _ IH _ IHf; exact: ok_proj_cofix_accu IH IHf.
- by move=> ρ s ι Hi Hs; apply: ok_sort_inst => //; rw cur_inst_ren.
- by move=> ρ ind u u' Hu Hi; apply: ok_inductive_inst => //; rw cur_inst_ren.
- move=> ρ kn u m b vf u' v Hu Hk _ IHf Hi _ IHp.
  by apply: (ok_const_inst _ _ _ _ _ _ _ _ Hu Hk IHf _ IHp); rw cur_inst_ren.
- by move=> ρ kn u u' Hu Hk Hi; apply: ok_const_accu_inst => //; rw cur_inst_ren.
- move=> *; econstructor; eauto.
- move=> ρ kn u op p args vs r _ IH Hc Hr.
  have [r' [Hr' <-]] := arr_eval_ren f op vs r Hr.
  by apply: ok_camlprim IH _ Hr'; rw firstn_map existsb_closure_ren.
- move=> ρ kn u u' op p args vp vs _ IHp _ IH Hc Hnf Hne Hg Hu.
  apply: ok_camlprim_accu IHp IH _ _ Hne Hg _; first by rw firstn_map existsb_closure_ren.
  + rw firstn_map; elim: (firstn _ vs) Hnf => [|v l IHl] H /=; first by constructor.
    inversion H as [|? ? Hv Hl]; subst; constructor; last exact: IHl.
    move=> ρ' defs i; case: v Hv {H Hl IHl} => //= ρ0 d0 j a0 Hv [_ Ed Ej Ea]; subst.
    by case: a0 Ea Hv => //= _ Hv; exact: Hv _ _ _ erefl.
  + by rw cur_inst_ren.
- move=> *; econstructor.
- move=> *; econstructor; eauto.
- move=> ρ n b vs v Hne Hlen _ IH; apply: ok_apply_exact.
  + by case: vs Hne {Hlen IH}.
  + by rw length_map.
  + by rw -map_rev_app.
- move=> ρ n b vs Hne Hlt; rw map_rev_app.
  have := ok_apply_partial (map (ren_val f) ρ) n b (map (ren_val f) vs); rw length_map.
  apply => //; by case: vs Hne {Hlt}.
- move=> ρ n b vs1 vs2 v1 v Hne1 Hlen Hne2 _ IH1 _ IH2; rw map_app.
  apply: (ok_apply_over _ _ _ _ _ (ren_val f v1)).
  + by case: vs1 Hne1 {Hlen IH1}.
  + by rw length_map.
  + by case: vs2 Hne2 {IH2}.
  + by rw -map_rev_app.
  + exact: IH2.
- move=> a args vs Hne; rw map_app; apply: ok_apply_accu; by case: vs Hne.
- move=> ρ defs i args vs d Hne Hd Hle; rw map_app; apply: ok_apply_fix_partial Hd _.
  + by case: vs Hne {Hle}.
  + by rw -map_app length_map.
- move=> ρ defs i args vs d a aargs Hne Hd Hnth.
  rw -firstn_map -skipn_map map_app.
  apply: (ok_apply_fix_accu _ _ _ _ _ d) Hd _; first by case: (vs) Hne.
  by rw -map_app nth_error_map Hnth.
- move=> ρ defs i args vs d ids b vr v Hne Hd Hb Hnth Hc Hlen _ IH.
  apply: (ok_apply_fix_exact _ _ _ _ _ d ids b (ren_val f vr)) Hd Hb _ _ _ _.
  + by case: (vs) Hne.
  + by rw -map_app nth_error_map Hnth.
  + by case: vr Hc {Hnth}.
  + by rw -map_app length_map.
  + by rw -map_app -map_ren_fix_env -map_rev_app.
- move=> ρ defs i args vs d ids b vr Hne Hd Hb Hnth Hc Hlt.
  rw map_rev_app map_ren_fix_env.
  have := ok_apply_fix_grab (map (ren_val f) ρ) defs i (map (ren_val f) args) (map (ren_val f) vs)
    d ids b (ren_val f vr); rw -!map_app length_map; apply => //.
  + by case: (vs) Hne.
  + by rw nth_error_map Hnth.
  + by case: vr Hc {Hnth}.
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v Hne Hd Hb Hnth Hc E Hlen Hne2 _ IH1 _ IH2.
  apply: (ok_apply_fix_over _ _ _ _ _ (map (ren_val f) vs1) (map (ren_val f) vs2) d ids b
            (ren_val f vr) (ren_val f v1)) Hd Hb _ _ _ _ _ _ IH2.
  + by case: (vs) Hne.
  + by rw -map_app nth_error_map Hnth.
  + by case: vr Hc {Hnth}.
  + by rw -!map_app E.
  + by rw length_map.
  + by case: (vs2) Hne2.
  + by rw -map_ren_fix_env -map_rev_app.
- move=> ρ defs i args vs ty bd ids b Hne Hd Hb Hle; rw map_app.
  apply: ok_apply_cofix Hd Hb _; first by case: (vs) Hne.
  by rw -map_app length_map.
- by move=> v Hv; apply: ok_force_done; rw is_cofix_ren.
- move=> ρ defs i args ty bd ids b v w Hd Hb Hlen _ IH _ IHf.
  apply: ok_force_cofix Hd Hb _ _ IHf; first by rw length_map.
  by rw -map_ren_cofix_env -map_rev_app.
Qed.

Lemma eval_ok_ren_all G f :
  (forall ρ l v, eval_ok G ρ l v -> eval_ok G (map (ren_val f) ρ) l (ren_val f v)) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs ->
     eval_args_ok G (map (ren_val f) ρ) ls (map (ren_val f) vs)) /\
  (forall g vs v, apply_ok G g vs v ->
     apply_ok G (ren_val f g) (map (ren_val f) vs) (ren_val f v)).
Proof. by have [H1 [H2 [H3 _]]] := eval_ok_ren_all4 G f. Qed.

Section VMConv.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variable (ge : glob_env).
Context {GG : ge_global ge}.
(** The global data of the constants ([Slice.const_gd_ok]). *)
Hypothesis (Hgdc : const_gd_ok ge).
Let Hcc := ccode_soundness Σ wfΣ.
Let Halias := ccode_alias_ok Σ wfΣ.

(** ** One side *)

(** The evaluation of the code of a term [t] well typed (up to the types of
    assumptions) in [Γ], in the environment of the free variables of [Γ],
    has the block arities the compiler relies on ([eval_ok]). *)
Lemma eval_ok_rel_env Γ t l v :
  otr Σ t l -> eval (ccode Σ) (rel_env #|Γ|) l v -> wt_in Σ Γ t -> is_open_term Γ t ->
  eval_ok (ccode Σ) (rel_env #|Γ|) l v.
Proof.
move=> El He [Γ' [Hlb [T HT]]] Ho.
have Hc := closedn_open _ _ Ho.
have Ht : subst (List.rev (rels #|Γ|)) 0 t = t.
  by have := subst_ids_lift #|Γ| 0 t; rw /= (lift_closed _ _ _ Hc).
have Hρ : Forall2 (denote Σ) (map (reindex #|Γ|) (rel_env #|Γ|)) (List.rev (rels #|Γ|)).
  apply/Forall2_den_reindex; apply: Forall2_rev; exact: (den_fresh _ 0 #|Γ|).
have HT' := HT; rw -{1}Ht in HT'.
have Hok := eval_ok_of_typed Σ wfΣ Γ' Hcc Hmk HPT (MB := MB) (SR := SR) (CB := CB) _ _ _ _ _ _ (eval_reindex #|Γ| _ _ _ He) El Hρ HT'.
have Hlρ := levels_rel_env #|Γ|.
have := (eval_ok_ren_all (ccode Σ) (fun l => #|Γ| - S l)).1 _ _ _ Hok.
rw -/(reindex #|Γ| _) (reindex_invol _ _ (eval_levels _ _ _ _ He Hlρ)).
by rw (_ : map _ _ = map (reindex #|Γ|) (map (reindex #|Γ|) (rel_env #|Γ|))) //
  reindex_invol_list.
Qed.

(** The L1 values a result word [r] of the C loop represents, on the
    program compiled from [lam]: [r] represents ([repr_val], in the final
    heap [h]) an L2 value [w] related by [vrelW] to [v], for a snapshot
    [X] of [h] (Main/World.v, [Slice.snap_inv]): the world that says what
    the cofixpoint cells denote, the store of the cells and their blocks
    in [h]. *)
Definition reads (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word) (gdp : Model.iroots)
    (lam : lambda) (X : snap) (h : mheap) (r : Model.word) (v : Eval.value) : Prop :=
  let P := compile_program ge lam in
  snap_inv ge ak acc_pc fw (ccode Σ) lam gdp noslot X h /\
  exists w, Repr.repr_val acc_pc fw (sn_m X) h w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (sn_W X) v w.

(** [slice_gen]'s argument for [vm_step_pa], from [eval_ok] (rather than
    from typing under an index-based substitution). The run starts with
    the store [sto] in the world [W]; the result is read in a snapshot of
    the final heap whose world extends [W]. *)
Lemma side_reads ak acc_pc fw gdp lam ρ v sp a envv x W sto m σ0 σ1 r
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hok : eval_ok (ccode Σ) ρ lam v)
    (Hρ : Sim.L.cur_inst ρ = None)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hrun : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  exists X, wle W (sn_W X) /\ reads ak acc_pc fw gdp lam X (Model.st_heap σ1) r v.
Proof.
have [W' [w [s2 [HW [Hs2 [Hvw [Hsto2 [Ew Hh2]]]]]]]] :=
  compile_program_correct (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf_lam Hok Hρ Hcs Hsto Hfv.
have [Hsafe _] := compile_program_safe (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf_lam Hok Hρ Hcs Hsto Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have Hacc := compile_program_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf_lam Hok Hρ Hcs
  Hsto Hfv.
have [s3 [m' [Hs3 [Hh3 [Hr3 [Hgd3 Hv3]]]]]] :=
  vm_step_pa_runs_refine acc_pc fw _ _ gdp Hprog_acc Hprog_int32
    (compile_program_tailcall ge Hgdc lam) _ _ _ _ _ Hload Hgd Hrun Hfinal Hsafe' Hacc.
have E : s2 = s3 := star_from_halt _ _ _ _ (star_halt_det _ _ _ _ _ Hs3 Hs2 Hh2) Hh3.
subst s3 w; exists (mk_snap W' (st_store s2) m'); split => //.
split; first exact: (snap_inv_final ge ak acc_pc fw (ccode Σ) lam gdp noslot W W' m' σ1 s2 HW Hcs
  Hsto2 Hr3 Hgd3).
by exists (st_accu s2).
Qed.

(** The hypothesis of the C loop with the handlers of primitive arrays
    ([ModelParrayStep.vm_safe_pa]) for one side, up to the
    stack check ([StackCheck.stack_ok]) and hypotheses on the loaded
    state: the static part of [Safe.l2_ok] holds
    at the instruction boundaries of compiled code, given
    [Boundary.prog_small], [StaticSyn.wf_branches] and loaded values with
    no code pointer into the program ([CodeBound.nocode]), its other
    dynamic conditions on the run of compiled code
    ([compile_program_dyn], [compile_program_pending]), the bound on the arguments of a forced
    cofixpoint accumulator ([SliceSafe.co_args_ok]) and the tested arguments
    of the calls of arrays ([Dyn.ccall_dyn]) among them; the adoption of
    the array literals needs the computed check [ProgCheck.lit_check] and
    no dangling pointer in the loaded state ([Hptrs]): the loop can be
    called on the loaded program. *)
Theorem side_pre_pi Γ t lam ak acc_pc fw gdp cap sp a envv x W sto m σ0
    (Hwt : wt_in Σ Γ t) (Ho : is_open_term Γ t)
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hwf_lam : wf_lam #|Γ| lam)
    (Hterm : exists v, eval (ccode Σ) (rel_env #|Γ|) lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam (rel_env #|Γ|) envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
    (Hlk : Static.link_wf ge)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x sto) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x sto))
    (Hx0 : (x <= length sp)%nat)
    (Hlit : ProgCheck.lit_check (pg_code P) (pg_globals P) = true)
    (Hptrs : GC.wf_ptrs σ0 (Model.ir_list gdp)) :
  ModelParrayStep.vm_safe_pa (pg_code P) (clit (pg_code P)) acc_pc gdp cap σ0.
Proof.
have [v He] := Hterm.
have Hok := eval_ok_rel_env Γ t lam v (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ wfΣ _ _ Hwt) Htrans) He Hwt Ho.
have Hwf : wf_lam #|rel_env #|Γ| | lam by rw length_rel_env.
have [Hsafe _] := compile_program_safe (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
  move=> s1 /Hsafe [o Ho']; exists o; exact: step_complete.
have Hdyn := compile_program_dyn (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv.
have Hacc := compile_program_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv.
have Hl2 := Safe.l2_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb Hlk) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _ Hvb)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe'
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe' Hdyn).
have Hpend : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s -> Safe.l2_pending s.
  move=> s Hs q _.
  exact: (compile_program_pending (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hx0 Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv s Hs).
have Hco := l2_pa_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb Hlk) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _ Hvb)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe' Hdyn
  (fun s Hs => Dyn.dyn_ccall _ _ (Hdyn s Hs)).
have Htc := compile_program_tailcall ge Hgdc lam.
have H32 := Boundary.prog_small_int32 _ Hsmall.
exact: (SafeParray.vm_safe_pa_of_l2 _ _ acc_pc fw gdp Hprog_acc H32 Htc cap σ0 _ Hload Hgd Hsafe'
          Hstk Hinit Hl2 (fun s _ Hs _ => Hpend s Hs) Hco
          (AdoptInv.adopt_inv_run _ _ _ _ _ _ _ Hprog_acc H32 Htc Hlit Hload Hgd erefl Hnocode Hptrs Hsafe' Hacc)
          Hacc).
Qed.

(** The precondition [vm_safe_full] of the loop without cofixpoint
    handlers (Repr/Loop.v): the same, for a run that executes no
    cofixpoint instruction ([Hnocofix], [Safe.l2_nocofix_ok]) and never
    reaches the adoption of an array literal ([Hadopt], [Sim.adopt_free]).
    With [Hadopt], it implies the precondition [vm_safe_pa] of the C loop
    ([SliceSafe.vm_safe_full_pa]: [side_pre_pa]). *)
Theorem side_pre Γ t lam ak acc_pc fw gdp cap sp a envv x W sto m σ0
    (Hwt : wt_in Σ Γ t) (Ho : is_open_term Γ t)
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hwf_lam : wf_lam #|Γ| lam)
    (Hterm : exists v, eval (ccode Σ) (rel_env #|Γ|) lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam (rel_env #|Γ|) envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
    (Hlk : Static.link_wf ge)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x sto) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x sto))
    (Hx0 : (x <= length sp)%nat)
    (Hnocofix : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s ->
       Safe.l2_nocofix_ok (pg_code P) s)
    (Hadopt : VMC.Refine.Sim.adopt_free (pg_code P) (Model.vm_step_full (pg_code P) acc_pc gdp) σ0) :
  Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0.
Proof.
have [v He] := Hterm.
have Hok := eval_ok_rel_env Γ t lam v (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ wfΣ _ _ Hwt) Htrans) He Hwt Ho.
have Hwf : wf_lam #|rel_env #|Γ| | lam by rw length_rel_env.
have [Hsafe _] := compile_program_safe (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
  move=> s1 /Hsafe [o Ho']; exists o; exact: step_complete.
have Hdyn := compile_program_dyn (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv.
have Hacc := compile_program_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv.
have Hl2 := Safe.l2_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb Hlk) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _ Hvb)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe'
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe' Hdyn).
have Hpend : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s -> Safe.l2_pending s.
  move=> s Hs q _.
  exact: (compile_program_pending (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) _ v sp a envv x W sto Hx0 Hwf Hok (cur_inst_rel_env _) Hcs Hsto Hfv s Hs).
exact: (Safe.vm_safe_full_of_l2 _ _ acc_pc fw gdp Hprog_acc (Boundary.prog_small_int32 _ Hsmall)
          (compile_program_tailcall ge Hgdc lam) cap σ0 _ Hload Hgd Hadopt Hsafe'
          Hstk Hinit Hl2 Hpend Hacc Hnocofix).
Qed.

Corollary side_pre_pa Γ t lam ak acc_pc fw gdp cap sp a envv x W sto m σ0
    (Hwt : wt_in Σ Γ t) (Ho : is_open_term Γ t)
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hwf_lam : wf_lam #|Γ| lam)
    (Hterm : exists v, eval (ccode Σ) (rel_env #|Γ|) lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam (rel_env #|Γ|) envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
    (Hlk : Static.link_wf ge)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw m σ0 (mkState (Cpos 0) sp a envv x sto))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp m (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x sto) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x sto))
    (Hx0 : (x <= length sp)%nat)
    (Hnocofix : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s ->
       Safe.l2_nocofix_ok (pg_code P) s)
    (Hadopt : VMC.Refine.Sim.adopt_free (pg_code P) (Model.vm_step_full (pg_code P) acc_pc gdp) σ0) :
  ModelParrayStep.vm_safe_pa (pg_code P) (clit (pg_code P)) acc_pc gdp cap σ0.
Proof using wfΣ Halias Hmk HPT CB UB MB SR GG Hgdc.
apply: (vm_safe_full_pa (pg_code P) acc_pc gdp cap σ0 _ Hadopt).
exact: (side_pre Γ t lam ak acc_pc fw gdp cap sp a envv x W sto m σ0 Hwt Ho Htrans Hwf_lam Hterm Hfv Hcs Hsto
  Hvb Hprog_acc Hwfb Hlk Hsmall Hload Hgd Hstk Hinit Hnocode Hx0 Hnocofix Hadopt).
Qed.

End VMConv.

(** ** The main theorem

    Each side has its own compiler environment, [ge1] and [ge2]: the values
    of the constants hold positions in the code image, which depend on the
    size of the program (Top.v). *)
Section VMConvSides.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Hypotheses (Hgdc1 : const_gd_ok ge1) (Hgdc2 : const_gd_ok ge2).
Let Hcc := ccode_soundness Σ wfΣ.
Let Halias := ccode_alias_ok Σ wfΣ.
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

Theorem vm_conv_sound pb Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (* the VM may compare [t1] and [t2] (intended: same type) *)
    (HR12 : R Γ t1 t2)
    (* the code the VM compiles, in the fragment *)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (* the compiler's side conditions *)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (* L1 termination *)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (* loading: the free variables, the constants and the cofixpoint cells
       the machine starts with, in the worlds [W1], [W2] *)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (* the postcondition of the loop with the cofixpoint handlers, on each side *)
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (* the conversion test accepts the values of the terms read from the results *)
    (Hconv : forall v1 v2 X1 X2,
       eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val Σ pb #|Γ| v1 v2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
have [_ [Ho1 Ho2]] := inv_scope _ _ HR _ _ _ HR12.
have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
have [v1 He1] := Hterm1; have [v2 He2] := Hterm2.
have Hok1 := eval_ok_rel_env Σ wfΣ Hmk HPT (CB := CB) (MB := MB) (SR := SR) Γ t1 l1 v1 (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ wfΣ _ _ Hw1) Htrans1)
  He1 Hw1 Ho1.
have Hok2 := eval_ok_rel_env Σ wfΣ Hmk HPT (CB := CB) (MB := MB) (SR := SR) Γ t2 l2 v2 (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ wfΣ _ _ Hw2) Htrans2)
  He2 Hw2 Ho2.
have Hwf1' : wf_lam #|rel_env #|Γ| | l1 by rw length_rel_env.
have Hwf2' : wf_lam #|rel_env #|Γ| | l2 by rw length_rel_env.
have [X1 [_ Hr1]] := side_reads Σ ge1 Hgdc1 ak1 acc1 fw1 gdp1 l1 _ v1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
  Hwf1' Hok1 (cur_inst_rel_env _) Hfv1 Hcs1 Hsto1 Hprog_acc1 Hprog_int32_1 Hload1 Hgd1 Hrun1 Hfinal1.
have [X2 [_ Hr2]] := side_reads Σ ge2 Hgdc2 ak2 acc2 fw2 gdp2 l2 _ v2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  Hwf2' Hok2 (cur_inst_rel_env _) Hfv2 Hcs2 Hsto2 Hprog_acc2 Hprog_int32_2 Hload2 Hgd2 Hrun2 Hfinal2.
exact: (conv_term_sound Σ wfΣ R HR Hcc Halias Hmk HPT pb Γ t1 t2 l1 l2 v1 v2 Htrans1 Htrans2 He1 He2 HR12
  (Hconv _ _ _ _ He1 He2 Hr1 Hr2)).
Qed.

End VMConvSides.

End PrimTable.
