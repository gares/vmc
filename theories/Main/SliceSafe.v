(** * The precondition of the C dispatch loop for compiled programs

    [vm_safe_full_compiled]: for a typed term [t] translated to [lam] and
    compiled to [P] (the hypotheses of [Slice.slice_theorem_full]), an L3
    state [σ0] loading the initial L2 state and the global data satisfies
    [Safe.vm_safe_full], the hypothesis of the dispatch loop for the full
    machine (Refine/Safe.v), provided the code passes the static stack
    check ([StackCheck.stack_ok]), the loaded state satisfies its
    invariant with the initial capacity [cap] ([StackCheck.inv]), and the
    loaded [rocq_extra_args] counts words of the loaded stack
    ([x ≤ length sp]). Then [rocq_extra_args] is at most the stack size on
    the reachable L2 states ([SimProgram.compile_program_pending], from
    the L1–L2 simulation), hence below [Types.stack_max], which
    bounds the ghost capacity of the loop's runs (the stack array fits in
    memory), and so fits in a tagged integer ([Progress.l2_extra]). The
    other dynamic conditions ([Safe.l2_dyn_ok]: PUSHACCMANY
    copying values, [Boundary.l2_dyn] of [l2_instr]) hold on the run of
    compiled code ([compile_program_dyn_typed], Machine/Dyn.v,
    [Safe.l2_dyn_ok_of_dyn]). The static conditions of [l2_instr]
    hold at the instruction boundaries of compiled code
    ([Static.compiled_lcheck], [Safe.l2_ok_of_bound]), given the bound
    [Boundary.prog_small] on the words of the code, [StaticSyn.wf_branches]
    (PUSHFIELDS has a positive operand), and loaded values with no code
    pointer into the program ([CodeBound.nocode]). L2 safety, the other
    premise of [Safe.vm_safe_full_of_l2], comes from the L1–L2 simulation
    ([compile_program_correct_typed]), and [gd_tailcall] from
    [Slice.compile_program_tailcall] (given [Slice.const_gd_ok] on the
    global data of the constants, [Hgdc]).

    Hypotheses on the global constants: [Hmk] ([masks_ok Σ]: no compiled
    body has a mask of unused parameters, or [Σ] has a constant constructor
    of tag 0, Denote.v), [Hcs] (the loaded global data of every constant the program
    names is related to its L1 value, [const_slots], on the linked
    code image [P], see Slice.v), [Hvb] (the code pointers of the global
    data of the constants point to instruction boundaries of the image,
    the premise of [Static.globals_vb]: closures into the code of the
    linked bodies satisfy it), [Hlk] ([Static.link_wf]: the linked bodies
    satisfy the compiler's side conditions, as [Hwf_lam] and [Hwfb] for
    the program, so that the static checks of Compile/Static.v cover
    their code). [vm_safe_full_compiled_nolink] is the statement with no
    linked body. *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping.
From VMC.Machine Require Import Values Machine.
From VMC.Machine Require StackCheck CodeBound Dyn.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimTyped.
From VMC.Compile Require StaticSyn Static.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Denote Optimize OtrInst OptimizeCorrect
  Ctable CtableSound.
From VMC.Repr Require Model.
From VMC.Repr Require Loop LoopCofix ModelInt63 ModelParrayStep LoopInt63 GC.
From VMC.Refine Require Repr Safe SafeCofix SimInt63 SimParray SafeParray Boundary ProgCheck AdoptInv.
From VMC.Main Require Import Slice.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** ** The precondition of the C loop from the one without arrays

    On a run that never reaches the adoption of a literal, [vm_step_pa]
    makes the steps of [vm_step_pi]: its calls of arrays are excluded by
    [vm_safe_pi], whose opcodes ([loop_ops_pi]) have none. *)
Lemma handler_pa_pi prog lit acc gdp op σ σ' :
  ModelParrayStep.handler_pa prog lit acc gdp op σ σ' ->
  ~ ModelParrayStep.adopt_at prog lit op σ -> ModelParrayStep.camlcall_kn op = None ->
  ModelInt63.handler_pi prog acc gdp op σ σ'.
Proof.
case=> [? ? ? _ //|pc stk env x h k war d l b Hl Ho _ _ _ _ Hna|? k nt ? ? Hk _ _]; last by rw Hk.
by case: Hna.
Qed.

Lemma loop_ops_pi_kn op : stdpp.base.elem_of op ModelInt63.loop_ops_pi -> ModelParrayStep.camlcall_kn op = None.
Proof. case: op => // /base.list_elem_of_In /=; intuition discriminate. Qed.

Lemma vm_safe_pi_pa prog lit acc gdp cap σ0 :
  ModelInt63.vm_safe_pi prog acc gdp cap σ0 ->
  (forall σ c, relations.rtc (ModelInt63.cap_step_pi prog acc gdp) (σ0, cap) (σ, c) ->
     (Z.of_nat c < VMC.Repr.Types.stack_max)%Z ->
     forall op, Model.operand prog (Model.st_pc σ) = Some (Z.of_nat (Opcodes.opcode_number op)) ->
       ~ ModelParrayStep.adopt_at prog lit op (Loop.fetched σ)) ->
  ModelParrayStep.vm_safe_pa prog lit acc gdp cap σ0.
Proof.
move=> Hs0 Hna. move: Hs0. rw ModelInt63.vm_safe_pi_unseal ModelParrayStep.vm_safe_pa_unseal => Hs.
have Hkn : forall σ c op, relations.rtc (ModelInt63.cap_step_pi prog acc gdp) (σ0, cap) (σ, c) ->
    (Z.of_nat c < VMC.Repr.Types.stack_max)%Z ->
    Model.operand prog (Model.st_pc σ) = Some (Z.of_nat (Opcodes.opcode_number op)) ->
    ModelParrayStep.camlcall_kn op = None.
{ move=> σ c op Hr Hb Hop. case: (Hs _ _ Hr Hb) => _ [[Hf _]|[op' [? [Hin [Hop' _]]]]].
  - rw Hop in Hf. case: Hf => /Nat2Z.inj E. by have -> := Opcodes.opcode_number_inj op Opcodes.STOP E.
  - rw Hop in Hop'. case: Hop' => /Nat2Z.inj E. rw (Opcodes.opcode_number_inj _ _ E). exact: loop_ops_pi_kn. }
have Hrun : forall y, relations.rtc (ModelParrayStep.cap_step_pa prog lit acc gdp) (σ0, cap) y ->
    (Z.of_nat y.2 < VMC.Repr.Types.stack_max)%Z -> relations.rtc (ModelInt63.cap_step_pi prog acc gdp) (σ0, cap) y.
{ apply: (relations.rtc_ind_r (R := ModelParrayStep.cap_step_pa prog lit acc gdp)
    (fun y => (Z.of_nat y.2 < VMC.Repr.Types.stack_max)%Z ->
       relations.rtc (ModelInt63.cap_step_pi prog acc gdp) (σ0, cap) y)).
  { move=> _. exact: relations.rtc_refl. }
  move=> [σ c] [σ' c'] _ Hst IH /= Hb.
  have Hc : (c <= c')%nat by inversion Hst; subst; [exact: Capacity.check_bump_ge|lia].
  have Hb' : (Z.of_nat c < VMC.Repr.Types.stack_max)%Z by lia.
  have Hr : relations.rtc (ModelInt63.cap_step_pi prog acc gdp) (σ0, cap) (σ, c) by exact: IH.
  eapply relations.rtc_r; first exact Hr.
  inversion Hst as [? ? op ? Hop Hh|]; subst; last exact: ModelInt63.cappi_gc.
  have Hna1 := Hna _ _ Hr Hb' _ Hop. have Hk1 := Hkn _ _ _ Hr Hb' Hop.
  apply: ModelInt63.cappi_handler Hop _. exact: handler_pa_pi Hh Hna1 Hk1. }
move=> σ c Hr0 Hb. have Hr := Hrun _ Hr0 Hb.
case: (Hs _ _ Hr Hb) => Hcap [Hf|[op [σ1 [Hin [Hop [Hh [Hc [Hcf [Hn Hp]]]]]]]]]; split=> //; first by left.
have Hk := loop_ops_pi_kn _ Hin. have Hna' := Hna _ _ Hr Hb _ Hop.
right. exists op, σ1.
refine (conj _ (conj Hop (conj (ModelParrayStep.hpa_pi _ _ _ _ _ _ _ Hna' Hh) (conj _ (conj Hcf (conj _ _)))))).
- apply/list_basics.list.elem_of_app. by left.
- split=> // k nt. by rw Hk.
- move=> Hne σ'' H. exact: Hn Hne σ'' (handler_pa_pi _ _ _ _ _ _ _ H Hna' Hk).
- move=> σ'' H. exact: Hp _ (handler_pa_pi _ _ _ _ _ _ _ H Hna' Hk).
Qed.

Lemma vm_safe_full_pa (prog : code) acc gdp cap σ0 :
  Loop.vm_safe_full prog acc gdp cap σ0 ->
  VMC.Refine.Sim.adopt_free prog (Model.vm_step_full prog acc gdp) σ0 ->
  ModelParrayStep.vm_safe_pa prog (clit prog) acc gdp cap σ0.
Proof.
move=> Hs Hf. apply: vm_safe_pi_pa (LoopInt63.vm_safe_full_pi _ _ _ _ _ Hs) _.
move=> σ c Hr Hb op Hop.
have Hfull := LoopInt63.reach_pi_full _ _ _ _ _ σ c Hs (ex_intro _ c (conj (le_n c) (conj Hb Hr))).
exact: Hf _ Hfull op Hop.
Qed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** The dynamic condition of [SafeCofix.l2_instr_co] for MAKESWITCHBLOCK
    and PROJ: an accumulator whose atom is a cofixpoint atom has at most
    [2^31 - 2] arguments (forcing it, the C passes [nargs + 1] to
    [rocq_ensure_stack] as an [int]). *)
Definition co_args_ok (s : state) : Prop :=
  forall atom args, sfield (st_store s) (st_accu s) 2 = Some atom ->
    tag_of atom = Some atom_cofix_tag -> accu_args (st_store s) (st_accu s) = Some args ->
    (Z.of_nat (length args) <= 2 ^ 31 - 2)%Z.

(** It holds at a MAKESWITCHBLOCK or PROJ that steps, in a state that
    meets [Dyn.dyn]: the arguments of the forced accumulator are none or
    as many as a word of the code ([Dyn.co_args_code], the GRAB operand
    of the body), which [Boundary.prog_small] bounds by [2^29]. On the
    runs of compiled code, [Dyn.dyn] comes from the L1–L2 simulation
    ([compile_program_dyn_typed], [SimProgram.compile_program_dyn]). *)
Lemma co_args_of_dyn (prog : code) gd s o p op :
  Boundary.prog_small prog -> step_rel prog gd s o -> Dyn.dyn prog s -> st_pc s = Cpos p ->
  Machine.fetch prog p = Some (Z.of_nat (Opcodes.opcode_number op)) ->
  op = Opcodes.MAKESWITCHBLOCK \/ op = Opcodes.PROJ -> co_args_ok s.
Proof.
move=> Hs Ho Hdy Hpc Hf Hops.
move: (step_sound _ _ _ _ Ho); rw /step Hpc.
case Hd: decode => [[i p']|] // _.
have := Hdy i p'; rw Hpc => /(_ Hd) Hdi.
have Hco : Dyn.co_args_code prog s.
{ move: Hd Hdi; rw /decode Hf opcode_of_word_number.
  case: Hops => -> /=;
  repeat (case: fetch_count => [?|] //=); repeat (case: fetch => [?|] //=);
  move=> [<- _] /=; [move=> [_ [_ H]] | move=> [_ [_ [_ H]]]]; exact: H. }
move=> atom args H1 H2 H3.
case: (Hco _ _ H1 H2 H3) => [->|[q Hq]] /=; first lia.
have := Boundary.small_fetch _ Hs _ _ Hq. lia.
Qed.

(** The conditions of the cofixpoint handlers that L2 does not check
    ([SafeCofix.l2_instr_co]), and of the checks of primitive integers
    ([SimInt63.l2_instr_pi]: the operand is non-negative, the arguments
    are not return addresses). The static ones, of CLOSURECOFIX (the
    labels of its tables are in the code, its sizes fit an [int]), hold at
    the instruction boundaries of code that passes the static check of
    Machine/CodeBound.v, as [Safe.l2_ok_of_bound] for the other
    instructions: [CodeBound.binv_star] puts the pc in [B],
    [CodeBound.lcheck] at a CLOSURECOFIX puts the labels of its two
    tables in [B], hence in the code, and [Boundary.prog_small] bounds its
    operands. As for [Safe.l2_ok_of_bound], the run is safe (the
    instruction decodes); the operand of a check, decoded as a count
    ([fetch_count]), is then non-negative. The dynamic one, of MAKESWITCHBLOCK and PROJ,
    is [co_args_ok], from [Dyn.dyn] on the run ([Hdyn], [co_args_of_dyn]);
    so is the one of a check ([SimInt63Ret.l2_noret]). *)
Lemma l2_instr_pi_of_bound (B : Z -> bool) {na} (prog : code) gd s0 :
  (forall q, B q = true -> CodeBound.lcheck B na gd prog q) ->
  (forall q, B q = true -> (0 <= q <= Z.of_nat (length prog))%Z) ->
  Boundary.prog_small prog -> forallb (CodeBound.vb B) gd = true -> CodeBound.binv B s0 ->
  VMC.Refine.Sim.safe prog gd s0 ->
  (forall s, star prog gd s0 s -> Dyn.dyn prog s) ->
  forall s, star prog gd s0 s -> forall op p, st_pc s = Cpos p ->
    Model.operand prog p = Some (Z.of_nat (Opcodes.opcode_number op)) ->
    PrimArray.camlcall_of_opcode op = None -> SimInt63.l2_instr_pi prog op p s.
Proof.
move=> Hc Hr Hs Hgd Hb0 Hsafe Hdyn s Hst op p Hpc Hop Ecc.
have Hb := CodeBound.binv_star B na prog gd Hc Hgd _ _ Hb0 Hst.
have Hp : B p = true by move: (CodeBound.bi_pc _ _ Hb); rw Hpc.
have Ha : op = Opcodes.MAKESWITCHBLOCK \/ op = Opcodes.PROJ -> co_args_ok s.
  have [o Ho] := Hsafe s Hst.
  apply: (co_args_of_dyn _ _ _ _ _ _ Hs Ho (Hdyn s Hst) Hpc).
  by rw VMC.Refine.Sim.fetch_operand.
rw /SimInt63.l2_instr_pi.
case: op Hop Ha Ecc => Hop Ha /= Ecc; rw /SafeCofix.l2_instr_co //; try discriminate Ecc;
  try (apply: Ha; by [left|right]); last first.
(* CHECK<OP>INT63: the instruction decodes, so its operand is a count;
   the arguments of the twenty binary ones are not return addresses
   ([Dyn.dyn]) *)
1-30: have [o Ho] := Hsafe s Hst; move: (step_sound _ _ _ _ Ho); rw /step Hpc;
  case Hd: decode => [[i p']|] // _; have Hdi := Hdyn s Hst i p'; rw Hpc in Hdi;
  have {}Hdi := Hdi Hd; move: Hd.
1-30: rw /decode VMC.Refine.Sim.fetch_operand.
1-30: rw Hop opcode_of_word_number /=.
1-30: case E: fetch_count => [k|] //= [Ei _]; subst i;
  first [(split; [move=> n Hn; have := Boundary.count_op _ _ _ _ E Hn; lia | exact: Hdi])
        |(move=> n Hn; have := Boundary.count_op _ _ _ _ E Hn; lia)].
have [o Ho] := Hsafe s Hst.
move: (step_sound _ _ _ _ Ho); rw /step Hpc.
case Hd: decode => [[i p']|] // _.
have := Hc _ Hp; rw /CodeBound.lcheck Hd.
have Hf : fetch prog p = Some (Z.of_nat (Opcodes.opcode_number Opcodes.CLOSURECOFIX)) by rw VMC.Refine.Sim.fetch_operand.
move: Hd; rw /decode Hf opcode_of_word_number /=.
case E1: fetch_count => [nf|] //=. case E2: fetch_count => [nv|] //=.
case E3: fetch_count => [st|] //=. case E4: fetch_labels => [tl|] //=.
case E5: fetch_labels => [ls|] //= [<- _] [_ [Htl Hls]].
move=> nf' nv' st' H1 H2 H3. have Enf := Boundary.count_op _ _ _ _ E1 H1. subst nf'.
rw Nat2Z.id. split.
  by have := Boundary.small_op _ Hs _ _ H1; have := Boundary.small_op _ Hs _ _ H2; lia.
move=> j Hj.
have [o1 [F1 L1]] := Boundary.fetch_labels_in _ _ _ _ _ E4 j Hj.
have [o2 [F2 L2]] := Boundary.fetch_labels_in _ _ _ _ _ E5 j Hj.
rw Nat.add_0_l in F1 F2.
rw (Boundary.lbl_at_fetch _ _ _ _ F1) (Boundary.lbl_at_fetch _ _ _ _ F2).
have Hb1 : B (p + 1 + 3 + o1)%Z = true.
{ move/forallb_forall: Htl. apply. apply/stdpp.base.list_elem_of_In.
  exact: list_basics.list.list_elem_of_lookup_2 L1. }
have Hb2 : B (p + 1 + 3 + Z.of_nat nf + o2)%Z = true.
{ move/forallb_forall: Hls. apply. apply/stdpp.base.list_elem_of_In.
  exact: list_basics.list.list_elem_of_lookup_2 L2. }
have := Hr _ Hb1. have := Hr _ Hb2. lia.
Qed.

(** The same with the calls of primitive arrays ([SafeParray.l2_pa_ok]),
    whose condition is [Dyn.ccall_dyn]. *)
Lemma l2_pa_ok_of_bound (B : Z -> bool) {na} (prog : code) gd s0 :
  (forall q, B q = true -> CodeBound.lcheck B na gd prog q) ->
  (forall q, B q = true -> (0 <= q <= Z.of_nat (length prog))%Z) ->
  Boundary.prog_small prog -> forallb (CodeBound.vb B) gd = true -> CodeBound.binv B s0 ->
  VMC.Refine.Sim.safe prog gd s0 ->
  (forall s, star prog gd s0 s -> Dyn.dyn prog s) ->
  (forall s, star prog gd s0 s -> Dyn.ccall_dyn prog s) ->
  forall s, star prog gd s0 s -> SafeParray.l2_pa_ok prog s.
Proof.
move=> Hc Hr Hs Hgd Hb0 Hsafe Hdyn Hcc s Hst op p Hpc Hop.
rw /SafeParray.l2_instr_pa.
case Ek: (PrimArray.camlcall_of_opcode op) => [k|]; last first.
  exact: (l2_instr_pi_of_bound B prog gd s0 Hc Hr Hs Hgd Hb0 Hsafe Hdyn s Hst op p Hpc Hop Ek).
move=> ys sp' Hpop.
have [o Ho] := Hsafe s Hst.
have Hd := VMC.Refine.SimParray.decode_camlcall_pos _ _ _ _ Hop Ek.
move: (step_sound _ _ _ _ Ho); rw /step Hpc Hd.
case Ef: fetch => [ofs|] //=. case Ec: fetch_count => [n|] //= _.
apply: (Hcc s Hst k (p + 1 + ofs)%Z n (p + 1 + 2)%Z _ _ _ Hpop).
by rw Hpc Hd Ef Ec.
Qed.

Section SliceSafe.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge : glob_env) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word).
Context {GG : ge_global ge}.
Hypothesis (Hgdc : const_gd_ok ge).

(** The hypothesis of the C loop with the handlers of primitive arrays
    ([ModelParrayStep.vm_safe_pa]): no restriction on the instructions of
    the run; the bound on the arguments of a forced cofixpoint accumulator
    ([co_args_ok]) and the tested arguments of the calls of arrays
    ([Dyn.ccall_dyn]) hold on the run of compiled code ([Dyn.dyn],
    [l2_pa_ok_of_bound]). The adoption of the array literals needs the
    computed check [ProgCheck.lit_check] of the code and no dangling
    pointer in the initial state ([Hptrs], [AdoptInv.adopt_inv_run]). The
    run starts with a store [sto] of cells, described by the world [W] and
    placed in the heap by the location map [m]. *)
Theorem vm_safe_pi_compiled gdp cap t σ T lam ρ v sp a envv x W sto m σ0
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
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
have Hcc := @ccode_soundness PT _ Σ wfΣ.
have Halias := @ccode_alias_ok PT _ Σ wfΣ.
have [_ Hsafe] := compile_program_correct_typed Σ wfΣ Γ ge ak Hcc Halias Hmk HPT (MB := MB) (SR := SR) (CB := CB) (UB := UB) (GG := GG)
  t σ T lam ρ v sp a envv x W sto Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hsto Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have Hdyn := compile_program_dyn_typed Σ wfΣ Γ ge ak Hcc Halias Hmk HPT (MB := MB) (SR := SR) (CB := CB) (UB := UB) (GG := GG) t σ T lam ρ v sp a envv x W sto
  Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hsto Hfv.
have Hok := eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT (MB := MB) (SR := SR) (CB := CB) _ _ _ _ _ _ Hterm
  (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ Htyped) Htrans) Hsubst
  (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ Htyped).
have Hacc := compile_program_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf_lam Hok
  (denote_cur_inst Σ _ _ Hsubst) Hcs Hsto Hfv.
have Hl2 := Safe.l2_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb Hlk) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _ Hvb)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe'
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe' Hdyn).
have Hpend : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s -> Safe.l2_pending s.
  move=> s Hs q _.
  exact: (compile_program_pending (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hx0 Hwf_lam Hok (denote_cur_inst Σ _ _ Hsubst) Hcs Hsto Hfv s Hs).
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

(** The precondition [Safe.vm_safe_full] of the loop without cofixpoint
    handlers: the same, for a run that executes no
    cofixpoint instruction ([Hnocofix], [Safe.l2_nocofix_ok]: no
    CLOSURECOFIX, no SETFIELD, no MAKESWITCHBLOCK or PROJ on a cofixpoint
    accumulator). It holds of a term whose evaluation neither builds nor
    forces a cofixpoint; it is a hypothesis on the run, which the loop
    with the cofixpoint handlers ([vm_safe_pi_compiled]) does not need. So
    is [Hadopt]: the run never reaches the adoption of an array literal
    ([Sim.adopt_free]). With [Hadopt], it implies the precondition
    [ModelParrayStep.vm_safe_pa] of the C loop ([vm_safe_full_pa]:
    [vm_safe_full_compiled_pa]). *)
Theorem vm_safe_full_compiled gdp cap t σ T lam ρ v sp a envv x W sto m σ0
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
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
have Hcc := @ccode_soundness PT _ Σ wfΣ.
have Halias := @ccode_alias_ok PT _ Σ wfΣ.
have [_ Hsafe] := compile_program_correct_typed Σ wfΣ Γ ge ak Hcc Halias Hmk HPT (MB := MB) (SR := SR) (CB := CB) (UB := UB) (GG := GG)
  t σ T lam ρ v sp a envv x W sto Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hsto Hfv.
have Hsafe' : VMC.Refine.Sim.safe (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto).
  move=> s1 /Hsafe [o Ho]; exists o; exact: step_complete.
have Hdyn := compile_program_dyn_typed Σ wfΣ Γ ge ak Hcc Halias Hmk HPT (MB := MB) (SR := SR) (CB := CB) (UB := UB) (GG := GG) t σ T lam ρ v sp a envv x W sto
  Htrans Hterm Hsubst Htyped Hwf_lam Hcs Hsto Hfv.
have Hok := eval_ok_of_typed Σ wfΣ Γ Hcc Hmk HPT (MB := MB) (SR := SR) (CB := CB) _ _ _ _ _ _ Hterm
  (vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (typing_subst_insts_ok _ wfΣ _ _ _ _ Htyped) Htrans) Hsubst
  (typing_typing_x (R := prim_rules) (wfΣ := wfΣ) _ _ _ _ Htyped).
have Hacc := compile_program_accu_ok (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hwf_lam Hok
  (denote_cur_inst Σ _ _ Hsubst) Hcs Hsto Hfv.
have Hl2 := Safe.l2_ok_of_bound (Static.bset ge lam) (pg_code P) (pg_globals P) _
  (Static.compiled_lcheck ge lam _ Hwf_lam Hwfb Hlk) (Static.bset_range ge lam) Hsmall
  (Static.globals_vb ge lam _ Hvb)
  (CodeBound.binv_nocode _ _ 0 Hnocode erefl (Static.bset_0 ge lam)) Hsafe'
  (Safe.l2_dyn_ok_of_dyn _ _ _ Hsmall Hsafe' Hdyn).
have Hpend : forall s, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x sto) s -> Safe.l2_pending s.
  move=> s Hs q _.
  exact: (compile_program_pending (UB := ccode_univs_bounded Σ UB) (GG := GG) ge lam ak (ccode Σ) ρ v sp a envv x W sto Hx0 Hwf_lam Hok (denote_cur_inst Σ _ _ Hsubst) Hcs Hsto Hfv s Hs).
exact: (Safe.vm_safe_full_of_l2 _ _ acc_pc fw gdp Hprog_acc (Boundary.prog_small_int32 _ Hsmall)
          (compile_program_tailcall ge Hgdc lam) cap σ0 _ Hload Hgd Hadopt Hsafe'
          Hstk Hinit Hl2 Hpend Hacc Hnocofix).
Qed.

(** The statement before the linking of constant bodies: with no linked
    body ([ge_link ge = []]) the code image is the program's code alone. *)
Corollary vm_safe_full_compiled_nolink (Hnl : ge_link ge = []) gdp cap t σ T lam ρ v sp a envv x W sto m σ0
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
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
have Hlk : Static.link_wf ge by rw /Static.link_wf Hnl.
exact: vm_safe_full_compiled Htrans Hsubst Htyped Hwf_lam Hterm Hfv Hcs Hsto Hvb Hprog_acc Hwfb Hlk
  Hsmall Hload Hgd Hstk Hinit Hnocode Hx0 Hnocofix Hadopt.
Qed.

(** [vm_safe_full_compiled] and [vm_safe_full_compiled_nolink] with the
    precondition of the C loop, by [vm_safe_full_pa]. *)
Corollary vm_safe_full_compiled_pa gdp cap t σ T lam ρ v sp a envv x W sto m σ0
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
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
Proof using wfΣ Hmk HPT CB UB MB SR GG Hgdc.
apply: (vm_safe_full_pa (pg_code P) acc_pc gdp cap σ0 _ Hadopt).
exact: (vm_safe_full_compiled gdp cap t σ T lam ρ v sp a envv x W sto m σ0 Htrans Hsubst Htyped Hwf_lam
  Hterm Hfv Hcs Hsto Hvb Hprog_acc Hwfb Hlk Hsmall Hload Hgd Hstk Hinit Hnocode Hx0 Hnocofix Hadopt).
Qed.

Corollary vm_safe_full_compiled_nolink_pa (Hnl : ge_link ge = []) gdp cap t σ T lam ρ v sp a envv x W sto m σ0
    (Htrans : vm_lambda_of_term Σ (ccode Σ) t = Some lam)
    (Hsubst : Forall2 (denote Σ) ρ σ)
    (Htyped : Σ ;;; Γ |- subst σ 0 t : T)
    (Hwf_lam : wf_lam #|ρ| lam)
    (Hterm : eval (ccode Σ) ρ lam v)
    (P := compile_program ge lam)
    (Hfv : fv_loaded ge ak W lam ρ envv)
    (Hcs : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W)
    (Hsto : store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) W sto)
    (Hvb : forall kn, CodeBound.vb (Static.bset ge lam) (ge_const_val ge kn))
    (Hprog_acc : prog_acc acc_pc (pg_code P))
    (Hwfb : StaticSyn.wf_branches lam)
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
Proof using wfΣ Hmk HPT CB UB MB SR GG Hgdc.
apply: (vm_safe_full_pa (pg_code P) acc_pc gdp cap σ0 _ Hadopt).
exact: (vm_safe_full_compiled_nolink Hnl gdp cap t σ T lam ρ v sp a envv x W sto m σ0 Htrans Hsubst Htyped
  Hwf_lam Hterm Hfv Hcs Hsto Hvb Hprog_acc Hwfb Hsmall Hload Hgd Hstk Hinit Hnocode Hx0 Hnocofix Hadopt).
Qed.

End SliceSafe.

End PrimTable.
