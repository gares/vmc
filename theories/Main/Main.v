(** * The main theorem (M3), first version: VM conversion is sound

    PLAN.md's target: for a well-formed [Σ] and [t1], [t2] well typed in
    [Γ], if the modelled VM conversion test, run on the bytecode that the
    modelled compiler produces and executed by the verified C interpreter,
    says [t1 ≡ t2], then [Σ ;;; Γ |- t1 =η t2].

    [vm_conv_sound] states it for the primitive-free fragment as it stands
    today. Each side [ti] is

    - translated and optimised as the VM does ([vm_lambda_of_term], which
      is defined on the fragment only, so it implies primitive-freeness)
      and compiled ([compile_program], the bytecode [Pi]);
    - loaded in an L3 state [σ0i] (pc 0, the free variables of [Γ] in the
      closure environment [envvi], as [Vmsymtable.slot_for_fv] builds
      them: the accumulators of the levels [#|Γ| - 1 - j], i.e. [rel_env],
      the environment of [Conv.conv_term_sound]), with the global data at
      [gdpi];
    - run by the verified C loop [rocq_interprete_slice] to a final state
      [σ1i] with result word [ri]: [Hruni] and [Hfinali] are the two pure
      conjuncts of the loop's postcondition (Repr/Loop.v), as in
      [Slice.slice_theorem_full];

    and the conversion test accepts the two results: [Hconv] says that
    [conv_val Σ #|Γ|] (Lambda/Conv.v, the L1 model of [Vconv.conv_val])
    holds of the L1 values of the terms that the result words represent
    ([reads]: [repr_val] from the word to an L2 value, [vrel] from the L1
    value to it). Under the relation [R] of [Conv.vm_inv] ("the VM may
    compare [t1] and [t2] in [Γ]"), the conclusion is
    [∥ Σ ;;; Γ |- t1 =η t2 ∥].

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
    coincide ([vm_conv_sound_closed] could equally use
    [slice_closed_full]).

    ** Hypotheses and what discharges them

    - [wf Σ] (section), [HR : vm_inv Σ R] (section) and [HR12 : R Γ t1 t2]:
      the VM's test is only sound on terms it may compare. The intended
      instance of [R] is "[t1] and [t2] are well typed in [Γ] with
      convertible types, or are both types", i.e. PLAN.md's "t, u well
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
    - [Hgdc] (section, [Slice.const_gd_ok ge]): the global data of the
      constants are not foreign words in field 1 and not [Vinfix] values,
      as [gd_tailcall] / [gd_noinfix] of Refine/Sim.v require (a constant
      whose value is a fixpoint is out of the L3 model).
    - [Hcs1], [Hcs2] ([Sim.const_slots] at [noslot]): the global data that
      the loader puts in the slot of each constant the program names are
      related ([vrel]) to the constant's L1 value: [Vmsymtable]'s linking
      (a loader hypothesis). [Pi] is the linked code image (Slice.v): the
      program's code followed by the code of the bodies of the linked
      constants ([ge_link ge]), so the slot of a constant may hold a
      closure into the code of its body.
    - [Hvb] ([side_pre] only): the code pointers of the global data of the
      constants are instruction boundaries of the image, the premise of
      [Static.globals_vb]; [Hlk] ([side_pre] only, [Static.link_wf]): the
      linked bodies satisfy the compiler's side conditions, so that the
      static checks cover their code ([side_pre_nolink]: no linked body).
    - [Hwf1], [Hwf2] ([wf_lam #|Γ| li]): the compiler's side conditions
      (immediate constant tags, fewer than 245 non-constant constructors,
      scoping); to be derived from the well-formedness of the inductive
      declarations of [Σ] and the translation.
    - [Hterm1], [Hterm2] (L1 termination, [exists v, eval (ccode Σ) (rel_env #|Γ|) li v]):
      the simulation goes forward only. To be discharged by the converse
      simulation (an L2 run to STOP comes from an L1 evaluation) or by
      normalization (a MetaRocq assumption) plus L1 progress.
    - Loading, per side: [Hfvi] ([fv_loaded]: the free variables of the
      program are the accumulators of [rel_env #|Γ|] in [envvi]; vacuous
      for [Γ = []], see [vm_conv_sound_closed]), [Hloadi] ([repr_state]
      of the initial L2 state), [Hgdi] (the global data at [gdpi]): what
      the caller of the interpreter sets up; to be discharged by a model
      of [Vmbytegen]'s loading and of [Vmsymtable.slot_for_fv].
    - [Hprog_acci] ([prog_acc]: a position of the loaded code holds
      ACCUMULATE, L3's stand-in for the static [accumulate] code) and
      [Hprog_int32_i] ([prog_int32]: the code words are int32; true of the
      C array [vl_prog], a check on the concrete program): the hypotheses
      of the L3 → L2 refinement (Refine/Sim.v).
    - [Hruni], [Hfinali]: the C loop's postcondition. Calling the loop
      needs its precondition [vm_safe_full]; [side_pre] derives it for
      each side, given the static stack check of the compiled code
      ([StackCheck.stack_ok], decidable), the stack-capacity invariant of
      the loaded state ([StackCheck.inv], e.g. by [StackCheck.inv_init]:
      256 free words, as after the [CHECK_STACK(0)] of [rocq_interprete]'s
      entry), the bound [Boundary.prog_small] on the code words,
      [StaticSyn.wf_branches], loaded values with no code pointer into
      the program ([CodeBound.nocode]), the static check that the pending
      arguments are on the stack ([Pending.depth_ok], decidable) and a
      loaded [rocq_extra_args] at most the loaded stack size (which, with
      the capacity bound [Types.stack_max] of the loop's runs, keeps
      [rocq_extra_args] in range: [Progress.l2_extra]); the static
      conditions hold at the instruction boundaries of compiled code
      (Compile/Static.v), the other dynamic ones on the run of compiled
      code ([compile_program_dyn], Machine/Dyn.v; PLAN.md, "Discharge
      [l2_ok]").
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
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICOnFreeVars
  PCUICTyping.
From VMC.Spec Require Import ConvEta.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck CodeBound Pending Dyn.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Denote Optimize OtrInst OptimizeCorrect
  ConvLift Conv Ctable CtableSound.
From VMC.Repr Require Model.
From VMC.Refine Require Repr Safe Boundary.
From VMC.Compile Require StaticSyn Static.
From VMC.Refine Require Sim SimFull.
From VMC.Main Require Import Slice.
From VMC.Spec Require Import EtaInv.
From VMC.Lambda Require Import VmInv VmEta VmEtaCase.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** Renaming the free-variable levels of an [eval_ok] evaluation

    [ConvLift.eval_ren] for [eval_ok] (Compile/Sim.v): the block-arity
    premise does not look at the values' variables. *)

Combined Scheme eval_ok_all from eval_ok_mut, eval_args_ok_mut, apply_ok_mut.

Lemma eval_ok_ren_all G f :
  (forall ρ l v, eval_ok G ρ l v -> eval_ok G (map (ren_val f) ρ) l (ren_val f v)) /\
  (forall ρ ls vs, eval_args_ok G ρ ls vs ->
     eval_args_ok G (map (ren_val f) ρ) ls (map (ren_val f) vs)) /\
  (forall g vs v, apply_ok G g vs v ->
     apply_ok G (ren_val f g) (map (ren_val f) vs) (ren_val f v)).
Proof.
apply: eval_ok_all => /=.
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
- move=> *; econstructor.
- move=> *; econstructor.
- move=> *; econstructor; eauto.
- move=> *; econstructor; eauto.
- by move=> ρ c; rw ren_sconst; constructor.
- by move=> *; apply: ok_fix.
- move=> ρ p c tag vs v _ IH Hn; apply: ok_proj IH _; by rw nth_error_map Hn.
- move=> ρ p c a args _ IH; exact: ok_proj_accu IH.
- move=> ρ kn m b v Hk _ IH; exact: ok_const Hk IH.
- move=> ρ kn Hk; exact: ok_const_accu.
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
Qed.

Lemma ren_val_id_all :
  (forall v, ren_val (fun l => l) v = v) /\ (forall a, ren_atom (fun l => l) a = a).
Proof.
have Hl (l : list Eval.value) :
    Forall (fun v => ren_val (fun l => l) v = v) l -> map (ren_val (fun l => l)) l = l.
  by elim=> //= x l' -> _ ->.
apply: value_atom_ind => //=.
- by move=> ρ m b /Hl ->.
- by move=> tag vs /Hl ->.
- by move=> a vs -> /Hl ->.
- by move=> ρ defs i args /Hl -> /Hl ->.
- by move=> acc ci ρ pt brs -> /Hl ->.
- by move=> acc ρ defs i args -> /Hl -> /Hl ->.
- by move=> n acc ->.
Qed.

(** [reindex k] is an involution on values whose levels are below [k]. *)
Lemma reindex_invol k v : levels_lt k v -> reindex k (reindex k v) = v.
Proof.
move=> Hv; rw /reindex (ren_comp_all _ _).1.
have [H _] := ren_ext_lt_all k ((fun l => k - S l) \o (fun l => k - S l)) (fun l => l)
  ltac:(move=> l Hl /=; lia).
by rw (H _ Hv) (ren_val_id_all.1 v).
Qed.

Lemma reindex_invol_list k ρ :
  forallb (levels_lt k) ρ -> map (reindex k) (map (reindex k) ρ) = ρ.
Proof. by elim: ρ => //= v ρ IH /andP [/reindex_invol -> /IH ->]. Qed.

Lemma length_rel_env k : #|rel_env k| = k.
Proof. by rw /rel_env List.length_rev length_fresh. Qed.

Lemma levels_rel_env k : forallb (levels_lt k) (rel_env k).
Proof.
have := ok_fresh k 0 k (Nat.le_refl k).
by rw /rel_env forallb_rev ok_split => /andP [].
Qed.

Section VMConv.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ).
Variable (ge : glob_env).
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
have HT' : Σ ;;; Γ' |- subst (List.rev (rels #|Γ|)) 0 t : T by rw Ht.
have Hok := eval_ok_of_typed Σ wfΣ Γ' Hcc Hmk _ _ _ _ _ _ (eval_reindex #|Γ| _ _ _ He) El Hρ HT'.
have Hlρ := levels_rel_env #|Γ|.
have := (eval_ok_ren_all (ccode Σ) (fun l => #|Γ| - S l)).1 _ _ _ Hok.
rw -/(reindex #|Γ| _) (reindex_invol _ _ (eval_levels _ _ _ _ He Hlρ)).
by rw (_ : map _ _ = map (reindex #|Γ|) (map (reindex #|Γ|) (rel_env #|Γ|))) //
  reindex_invol_list.
Qed.

(** The L1 values a result word [r] of the C loop represents, on the
    program compiled from [lam]: [r] represents ([repr_val], in the final
    heap) an L2 value [w] related by [vrel] to [v]. *)
Definition reads (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word) (lam : lambda)
    (σ1 : Model.state) (r : Model.word) (v : Eval.value) : Prop :=
  let P := compile_program ge lam in
  exists w, Repr.repr_val acc_pc fw (Model.st_heap σ1) w r /\
    vrel ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot v w.

(** [slice_gen]'s argument for [vm_step_full], from [eval_ok] (rather than
    from typing under an index-based substitution). *)
Lemma side_reads ak acc_pc fw gdp lam ρ v sp a envv x σ0 σ1 r
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hok : eval_ok (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak lam ρ envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hprog_int32 : prog_int32 (pg_code P))
    (Hload : Repr.repr_state acc_pc fw σ0 (mkState (Cpos 0) sp a envv x))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hrun : relations.rtc (Model.vm_step_full (pg_code P) acc_pc gdp) σ0 σ1)
    (Hfinal : Model.final (pg_code P) σ1 r) :
  reads ak acc_pc fw lam σ1 r v.
Proof.
have [w [s2 [Hs2 [Hvw [Ew Hh2]]]]] :=
  compile_program_correct ge lam ak (ccode Σ) ρ v sp a envv x Hwf_lam Hok Hcs Hfv.
have [Hsafe _] := compile_program_safe ge lam ak (ccode Σ) ρ v sp a envv x Hwf_lam Hok Hcs Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have [s3 [Hs3 [Hh3 Hr3]]] :=
  vm_step_full_runs_refine acc_pc fw _ _ gdp Hprog_acc Hprog_int32
    (compile_program_tailcall ge Hgdc lam) _ _ _ _ Hload
    (SimFull.rtc_vm_step_gd _ _ _ _ _ _ _ Hgd Hrun) Hfinal Hsafe'.
have E : s2 = s3 := star_from_halt _ _ _ _ (star_halt_det _ _ _ _ _ Hs3 Hs2 Hh2) Hh3.
by subst s3 w; exists (st_accu s2).
Qed.

(** The precondition of the C loop ([vm_safe_full], Repr/Loop.v) for one
    side, up to the stack checks ([StackCheck.stack_ok], [Pending.depth_ok]) and
    hypotheses on the loaded state: the static part of [Safe.l2_ok] holds at the instruction
    boundaries of compiled code, given [Boundary.prog_small], [StaticSyn.wf_branches] and
    loaded values with no code pointer into the program ([CodeBound.nocode]), its other
    dynamic conditions on the run of compiled code ([compile_program_dyn]): the loop can be
    called on the loaded program. *)
Theorem side_pre Γ t lam ak acc_pc fw gdp cap sp a envv x σ0
    (Hwt : wt_in Σ Γ t) (Ho : is_open_term Γ t)
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hwf_lam : wf_lam #|Γ| lam)
    (Hterm : exists v, eval (ccode Σ) (rel_env #|Γ|) lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak lam (rel_env #|Γ|) envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
    (Hlk : Static.link_wf ge)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw σ0 (mkState (Cpos 0) sp a envv x))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x))
    (Hdepth : Pending.depth_ok (pg_code P) (pg_globals P) = true)
    (Hx0 : (x <= length sp)%nat) :
  Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0.
Proof.
have [v He] := Hterm.
have Hok := eval_ok_rel_env Γ t lam v (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ Htrans) He Hwt Ho.
have Hwf : wf_lam #|rel_env #|Γ| | lam by rw length_rel_env.
have [Hsafe _] := compile_program_safe ge lam ak (ccode Σ) _ v sp a envv x Hwf Hok Hcs Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x).
  move=> s1 /Hsafe [o Ho']; exists o; exact: step_complete.
have Hdyn := compile_program_dyn ge lam ak (ccode Σ) _ v sp a envv x Hwf Hok Hcs Hfv.
have Hl2 := Safe.l2_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb Hlk) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _ Hvb)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe'
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe' Hdyn).
have Hpend : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x) s -> Safe.l2_pending s.
  move=> s Hs q Hq.
  apply: (Pending.pending_run _ _ _ _ Hdepth (Pending.dinv_init _ _ _ Hdepth Hnocode erefl Hx0) _ Hs q Hq).
  move=> t1 Ht1. exact: Dyn.dyn_pam (Hdyn t1 Ht1).
exact: (Safe.vm_safe_full_of_l2 _ _ acc_pc fw gdp Hprog_acc (Boundary.prog_small_int32 _ Hsmall)
          (compile_program_tailcall ge Hgdc lam) (compile_program_noinfix ge Hgdc lam) cap σ0 _ Hload Hgd Hsafe'
          Hstk Hinit Hl2 Hpend).
Qed.

(** The statement before the linking of constant bodies: with no linked
    body ([ge_link ge = []]) the code image is the program's code alone. *)
Corollary side_pre_nolink (Hnl : ge_link ge = []) Γ t lam ak acc_pc fw gdp cap sp a envv x σ0
    (Hwt : wt_in Σ Γ t) (Ho : is_open_term Γ t)
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hwf_lam : wf_lam #|Γ| lam)
    (Hterm : exists v, eval (ccode Σ) (rel_env #|Γ|) lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak lam (rel_env #|Γ|) envv)
    (Hcs : const_slots ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ))
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
    (Hsmall : Boundary.prog_small (pg_code P))
    (Hload : Repr.repr_state acc_pc fw σ0 (mkState (Cpos 0) sp a envv x))
    (Hgd : repr_gd acc_pc fw (pg_globals P) gdp (Model.st_heap σ0))
    (Hstk : StackCheck.stack_ok (pg_code P) (pg_globals P) = true)
    (Hinit : StackCheck.inv (StackCheck.need_table (pg_code P)) (mkState (Cpos 0) sp a envv x) cap)
    (Hnocode : CodeBound.nocode (mkState (Cpos 0) sp a envv x))
    (Hdepth : Pending.depth_ok (pg_code P) (pg_globals P) = true)
    (Hx0 : (x <= length sp)%nat) :
  Safe.vm_safe_full (pg_code P) acc_pc gdp cap σ0.
Proof.
have Hlk : Static.link_wf ge by rw /Static.link_wf Hnl.
exact: side_pre Hwt Ho Htrans Hwf_lam Hterm Hfv Hcs Hvb Hprog_acc Hwfb Hlk Hsmall Hload Hgd Hstk
  Hinit Hnocode Hdepth Hx0.
Qed.

(** ** The main theorem *)

Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

Theorem vm_conv_sound Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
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
    (* loading *)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slots ge (pg_code P1) (pg_globals P1) (prog_lpos ge l1) ak1 noslot (ccode Σ))
    (Hcs2 : const_slots ge (pg_code P2) (pg_globals P2) (prog_lpos ge l2) ak2 noslot (ccode Σ))
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (* the C loop's postcondition, on each side *)
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (* the conversion test accepts the values of the terms read from the results *)
    (Hconv : forall v1 v2, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val Σ #|Γ| v1 v2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
have [_ [Ho1 Ho2]] := inv_scope _ _ HR _ _ _ HR12.
have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
have [v1 He1] := Hterm1; have [v2 He2] := Hterm2.
have Hok1 := eval_ok_rel_env Γ t1 l1 v1 (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ Htrans1) He1 Hw1 Ho1.
have Hok2 := eval_ok_rel_env Γ t2 l2 v2 (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ Htrans2) He2 Hw2 Ho2.
have Hwf1' : wf_lam #|rel_env #|Γ| | l1 by rw length_rel_env.
have Hwf2' : wf_lam #|rel_env #|Γ| | l2 by rw length_rel_env.
have Hr1 := side_reads ak1 acc1 fw1 gdp1 l1 _ v1 sp1 a1 envv1 x1 σ01 σ11 r1 Hwf1' Hok1 Hfv1 Hcs1
  Hprog_acc1 Hprog_int32_1 Hload1 Hgd1 Hrun1 Hfinal1.
have Hr2 := side_reads ak2 acc2 fw2 gdp2 l2 _ v2 sp2 a2 envv2 x2 σ02 σ12 r2 Hwf2' Hok2 Hfv2 Hcs2
  Hprog_acc2 Hprog_int32_2 Hload2 Hgd2 Hrun2 Hfinal2.
exact: (conv_term_sound Σ wfΣ R HR Hcc Halias Hmk Γ t1 t2 l1 l2 v1 v2 Htrans1 Htrans2 He1 He2 HR12
  (Hconv _ _ He1 He2 Hr1 Hr2)).
Qed.

(** Closed terms ([Γ = []]): the free-variable hypotheses [Hfv1], [Hfv2]
    are discharged ([fv_loaded_closed]), whatever the closure
    environments. *)
Corollary vm_conv_sound_closed t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (HR12 : R [] t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam 0 l1) (Hwf2 : wf_lam 0 l2)
    (Hterm1 : exists v1, eval (ccode Σ) [] l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) [] l2 v2)
    (Hcs1 : const_slots ge (pg_code P1) (pg_globals P1) (prog_lpos ge l1) ak1 noslot (ccode Σ))
    (Hcs2 : const_slots ge (pg_code P2) (pg_globals P2) (prog_lpos ge l2) ak2 noslot (ccode Σ))
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2, eval (ccode Σ) [] l1 v1 -> eval (ccode Σ) [] l2 v2 ->
       reads ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val Σ 0 v1 v2) :
  ∥ Σ ;;; [] |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound [] t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2
  (fv_loaded_closed ge ak1 l1 envv1 Hwf1) (fv_loaded_closed ge ak2 l2 envv2 Hwf2) Hcs1 Hcs2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End VMConv.

(** ** The typed instance

    [vm_conv_sound] for [R := R_vm] (Lambda/VmInv.v): the kernel's calls,
    two terms well typed in [Γ] with convertible types ([R_vm_same_type];
    two types are covered by [R_vm_types], with [vm_conv_sound] and
    [R_vm_vm_inv] directly). [vm_inv Σ R_vm] is [R_vm_vm_inv], under:
    - [mono_inds Σ]: the inductive types of [Σ] are monomorphic (the
      fragment only translates [tInd ind []]; deviation: universe-polymorphic
      inductive types are not supported);
    - [eta_meta Σ]: the facts about [R_vm] that need the metatheory of
      conversion with eta (relevance of eta-convertible types, product types
      of closures up to eta, injectivity of inductive types up to eta,
      uniqueness of types up to eta below rigid terms), which MetaRocq does
      not provide; see [VmInv.eta_meta]. *)
Section Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ).
Variable (ge : glob_env).
Hypothesis (Hgdc : const_gd_ok ge).
Context (Hmono : mono_inds Σ) (Heta : eta_meta Σ).

Theorem vm_conv_sound_typed Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (* two terms with convertible types *)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (* the code the VM compiles, in the fragment *)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (* the compiler's side conditions *)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (* L1 termination *)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (* loading *)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slots ge (pg_code P1) (pg_globals P1) (prog_lpos ge l1) ak1 noslot (ccode Σ))
    (Hcs2 : const_slots ge (pg_code P2) (pg_globals P2) (prog_lpos ge l2) ak2 noslot (ccode Σ))
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (* the C loop's postcondition, on each side *)
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (* the conversion test accepts the values of the terms read from the results *)
    (Hconv : forall v1 v2, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads ge ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ge ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val Σ #|Γ| v1 v2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound Σ wfΣ Hmk ge Hgdc (R_vm Σ) (R_vm_vm_inv Σ wfΣ Hmono Heta) Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  (R_vm_same_type Σ Γ t1 t2 T1 T2 Hty1 Hty2 HT) Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2 Hcs1 Hcs2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

Corollary vm_conv_sound_typed_closed t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (Hty1 : Σ ;;; [] |- t1 : T1) (Hty2 : Σ ;;; [] |- t2 : T2) (HT : Σ ;;; [] |- T1 =s T2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam 0 l1) (Hwf2 : wf_lam 0 l2)
    (Hterm1 : exists v1, eval (ccode Σ) [] l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) [] l2 v2)
    (Hcs1 : const_slots ge (pg_code P1) (pg_globals P1) (prog_lpos ge l1) ak1 noslot (ccode Σ))
    (Hcs2 : const_slots ge (pg_code P2) (pg_globals P2) (prog_lpos ge l2) ak2 noslot (ccode Σ))
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2, eval (ccode Σ) [] l1 v1 -> eval (ccode Σ) [] l2 v2 ->
       reads ge ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ge ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val Σ 0 v1 v2) :
  ∥ Σ ;;; [] |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound_closed Σ wfΣ Hmk ge Hgdc (R_vm Σ) (R_vm_vm_inv Σ wfΣ Hmono Heta) t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  (R_vm_same_type Σ [] t1 t2 T1 T2 Hty1 Hty2 HT) Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hcs1 Hcs2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End Typed.

(** ** The typed instance, from the eta inversion hypotheses

    [vm_conv_sound_typed] with [eta_meta Σ] replaced by what
    [VmEta.eta_meta_of_inv] derives it from:
    - [eta_inv Σ] (Spec/EtaInv.v): relevance, product shape, injectivity
      and discrimination of products and applied inductive types, all up
      to eta for well-typed types; standard corollaries of Church–Rosser
      with eta postponement on domain-erased terms, not provided by
      MetaRocq;
    - [VmEta.clos_prod Σ]: terms denoted by closures have product types;
      proved from [wf Σ] ([VmEta.clos_prod_of_wf]: closures denote
      functions, [Otr.lam_like]), see [vm_conv_sound_typed_inv''] below;
    - [VmEta.case_bodies_meta Σ]: the typing of the return types and
      branches of two matches below spine-convertible scrutinees (no new
      eta metatheory); proved from [mono_inds Σ] and [eta_inv Σ] in
      VmEtaCase.v, see [vm_conv_sound_typed_inv'] below. *)
Section TypedInv.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ).
Variable (ge : glob_env).
Hypothesis (Hgdc : const_gd_ok ge).
Context (Hmono : mono_inds Σ) (Hinv : eta_inv Σ) (Hclos : clos_prod Σ)
  (Hcase : case_bodies_meta Σ).

Theorem vm_conv_sound_typed_inv Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (* two terms with convertible types *)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (* the code the VM compiles, in the fragment *)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (* the compiler's side conditions *)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (* L1 termination *)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (* loading *)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slots ge (pg_code P1) (pg_globals P1) (prog_lpos ge l1) ak1 noslot (ccode Σ))
    (Hcs2 : const_slots ge (pg_code P2) (pg_globals P2) (prog_lpos ge l2) ak2 noslot (ccode Σ))
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (* the C loop's postcondition, on each side *)
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (* the conversion test accepts the values of the terms read from the results *)
    (Hconv : forall v1 v2, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads ge ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ge ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val Σ #|Γ| v1 v2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound_typed Σ wfΣ Hmk ge Hgdc Hmono (eta_meta_of_inv Σ wfΣ Hinv Hmono Hclos Hcase)
  Γ t1 t2 T1 T2 l1 l2 ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  Hty1 Hty2 HT Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2 Hcs1 Hcs2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End TypedInv.

(** ** The typed instance without [case_bodies_meta]

    [vm_conv_sound_typed_inv] with [VmEta.case_bodies_meta Σ] discharged
    ([VmEtaCase.case_bodies_meta_of_inv], from [mono_inds Σ] and
    [eta_inv Σ]). *)
Section TypedInv'.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ).
Variable (ge : glob_env).
Hypothesis (Hgdc : const_gd_ok ge).
Context (Hmono : mono_inds Σ) (Hinv : eta_inv Σ) (Hclos : clos_prod Σ).

Theorem vm_conv_sound_typed_inv' Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (* two terms with convertible types *)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (* the code the VM compiles, in the fragment *)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (* the compiler's side conditions *)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (* L1 termination *)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (* loading *)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slots ge (pg_code P1) (pg_globals P1) (prog_lpos ge l1) ak1 noslot (ccode Σ))
    (Hcs2 : const_slots ge (pg_code P2) (pg_globals P2) (prog_lpos ge l2) ak2 noslot (ccode Σ))
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (* the C loop's postcondition, on each side *)
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (* the conversion test accepts the values of the terms read from the results *)
    (Hconv : forall v1 v2, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads ge ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ge ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val Σ #|Γ| v1 v2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound_typed Σ wfΣ Hmk ge Hgdc Hmono (eta_meta_of_inv' Σ wfΣ Hmono Hinv Hclos)
  Γ t1 t2 T1 T2 l1 l2 ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  Hty1 Hty2 HT Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2 Hcs1 Hcs2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End TypedInv'.

(** ** The typed instance from the eta metatheory alone

    [vm_conv_sound_typed_inv'] with [VmEta.clos_prod Σ] discharged
    ([VmEta.clos_prod_of_wf]): closures denote only functions
    ([Otr.lam_like]), whose types reduce to products. The hypotheses are
    [wf Σ], [mono_inds Σ] (monomorphic inductive types), [eta_inv Σ] (the
    standard inversion properties of eta-conversion, Spec/EtaInv.v), the
    typing of the two terms with convertible types, and the side conditions
    of the VM run. They are no longer contradictory: [R_vm] is an
    invariant of the conversion test under the same hypotheses
    ([VmEtaCase.R_vm_vm_inv_of_inv]), where before the restriction of
    closures [vm_inv Σ R_vm] was false for every [Σ]. *)
Section TypedInv''.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ).
Variable (ge : glob_env).
Hypothesis (Hgdc : const_gd_ok ge).
Context (Hmono : mono_inds Σ) (Hinv : eta_inv Σ).

Theorem vm_conv_sound_typed_inv'' Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
    (P1 := compile_program ge l1) (P2 := compile_program ge l2)
    (* two terms with convertible types *)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (* the code the VM compiles, in the fragment *)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (* the compiler's side conditions *)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (* L1 termination *)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (* loading *)
    (Hfv1 : fv_loaded ge ak1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge ak2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slots ge (pg_code P1) (pg_globals P1) (prog_lpos ge l1) ak1 noslot (ccode Σ))
    (Hcs2 : const_slots ge (pg_code P2) (pg_globals P2) (prog_lpos ge l2) ak2 noslot (ccode Σ))
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 σ01 (mkState (Cpos 0) sp1 a1 envv1 x1))
    (Hload2 : Repr.repr_state acc2 fw2 σ02 (mkState (Cpos 0) sp2 a2 envv2 x2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 (Model.st_heap σ02))
    (* the C loop's postcondition, on each side *)
    (Hrun1 : relations.rtc (Model.vm_step_full (pg_code P1) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (Model.vm_step_full (pg_code P2) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (* the conversion test accepts the values of the terms read from the results *)
    (Hconv : forall v1 v2, eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads ge ak1 acc1 fw1 l1 σ11 r1 v1 -> reads ge ak2 acc2 fw2 l2 σ12 r2 v2 ->
       conv_val Σ #|Γ| v1 v2) :
  ∥ Σ ;;; Γ |- t1 =η t2 ∥.
Proof.
exact: (vm_conv_sound_typed Σ wfΣ Hmk ge Hgdc Hmono (eta_meta_of_inv'' Σ wfΣ Hmono Hinv)
  Γ t1 t2 T1 T2 l1 l2 ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 σ02 σ12 r2
  Hty1 Hty2 HT Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2 Hcs1 Hcs2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End TypedInv''.

