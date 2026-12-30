(** * The dispatch loop of the verified interpreter on the machine with
    primitive integers

    The verified loop ([rocq_interprete_slice], c/src/vm_loop.c) dispatches
    the handlers of the machine with cofixpoints ([handler_co],
    ModelCofix.v) and those of the operations on primitive integers
    ([handler_i], ModelInt63.v: CHECK<OP>INT63, c/src/vm_int63.c). Its
    hypothesis is [ModelInt63.vm_safe_pi], on the runs of [cap_step_pi]:
    the opcodes are those of [loop_ops_pi]; a check that calls the constant
    of its operation grows the stack and ends with the stack check of
    APPLY2 ([goto check_stack]), as a step that forces a cofixpoint
    ([ModelInt63.grows]).

    This file mirrors the part of LoopCofix.v about the loop, for that
    machine: the run of the loop ([reach_pi]: the ghost capacity of
    [cap_step_pi]), the hypothesis as an assertion ([vm_run_pi]), the
    lemmas that extend the run by a handler step or a collection, the
    preconditions of the handlers of checks ([pre_int63]), and the tactics
    of the side conditions of the dispatch functions ([vm_loop_pre_pi],
    [vm_loop_post_pi], the [rc::tactics] of vm_loop.c). A handler of
    [handler_co] runs at an opcode that is not a check
    ([handler_co_not_int]): the lemmas on those steps give the
    [handler_co] step and [c_ok_co] that the preconditions of LoopCofix.v
    ([pre_MAKESWITCHBLOCK_co], ...) and Loop.v ([vm_pre_solve]) take.

    The hypothesis of the loop on the machine with cofixpoints
    ([LoopCofix.vm_safe_co]), and so the one on the full machine
    ([Loop.vm_safe_full]), implies [vm_safe_pi] ([vm_safe_co_pi],
    [vm_safe_full_pi]): a run of [cap_step_pi] from such a state makes no
    check, and the run of the loop is then a run of [vm_step_full]
    ([reach_pi_full]). *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Spec Require PrimOps.
From VMC.Machine Require Import Opcodes Capacity PrimInt.
From VMC.Repr Require Import Model ModelExt ModelExt2 ModelSlice ModelClosure ModelY ModelFix ModelCofix
  Types Rules Loop LoopCofix ModelInst ModelInt63 RulesInt63Spec RulesInt63GSpec.
Local Open Scope Z_scope.

(** ** The opcodes of the checks *)

(** A step of [handler_co] is not a check; a step of [handler_i] is. *)
Lemma handler_co_not_int prog acc gdp op σ σ' :
  handler_co prog acc gdp op σ σ' → prim_op_of_opcode op = None.
Proof.
  case=> [ [ [H|H] | H] | H]; inversion H; subst;
    repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end; reflexivity.
Qed.

Lemma handler_co_not_int_g prog acc gdp op σ σ' :
  handler_co prog acc gdp op σ σ' → prim_op_of_opcode_g op = None.
Proof.
  case=> [ [ [H|H] | H] | H]; inversion H; subst;
    repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end; reflexivity.
Qed.

Lemma handler_i_int prog acc gdp op σ σ' :
  handler_i prog acc gdp op σ σ' →
  is_Some (prim_op_of_opcode op) ∨ is_Some (prim_op_of_opcode_g op).
Proof. case=> *; [left|left|right|right|right]; eexists; eassumption. Qed.

(** A step of [handler_u] is SUBSTINSTANCE, not a check. *)
Lemma handler_u_not_int prog gdp op σ σ' :
  handler_u prog gdp op σ σ' → op = SUBSTINSTANCE ∧ prim_op_of_opcode op = None ∧ prim_op_of_opcode_g op = None.
Proof. by move=> /handler_u_op ->. Qed.

Lemma handler_co_not_inst prog acc gdp op σ σ' :
  handler_co prog acc gdp op σ σ' → op ≠ SUBSTINSTANCE.
Proof.
  move=> + E; subst op. case=> [ [ [H|H] | H] | H]; inversion H; subst;
    repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end.
Qed.

Lemma int63_ops_int op : op ∈ int63_ops → is_Some (prim_op_of_opcode op) ∨ is_Some (prim_op_of_opcode_g op).
Proof.
  have HF : Forall (λ o, is_Some (prim_op_of_opcode o) ∨ is_Some (prim_op_of_opcode_g o)) int63_ops.
  { rw /int63_ops.
    repeat (apply Forall_cons; split; first by first [left; eexists; reflexivity | right; eexists; reflexivity]).
    exact: Forall_nil_2. }
  move=> H. move: HF => /Forall_forall. exact.
Qed.

(** For a step that is not a check, [grows] is [forces]. *)
Lemma not_grows op σ σ' : prim_op_of_opcode op = None → prim_op_of_opcode_g op = None →
  ¬ LoopCofix.forces op σ σ' → ¬ grows op σ σ'.
Proof.
  move=> Hp Hg Hf [H|[Hin _]]; first exact: Hf H.
  case: (int63_ops_int _ Hin) => -[? E]; [by rw Hp in E|by rw Hg in E].
Qed.

(** [σ] is reached from [σ0], as [LoopCofix.reach], by the runs of
    [cap_step_pi]. *)
Definition reach_pi (prog : list Z) (acc : Z) (gdp : iroots) (cap0 : nat) (σ0 σ : state) (m : nat) : Prop :=
  ∃ c, (c ≤ m)%nat ∧ Z.of_nat c < stack_max ∧ rtc (cap_step_pi prog acc gdp) (σ0, cap0) (σ, c).

(** The hypothesis of the loop as an assertion, as [LoopCofix.vm_run]. *)
Section run.
  Context `{!typeG Σ}.
  Definition vm_run_pi (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : iProp Σ :=
    ⌜vm_safe_pi prog acc gdp cap σ0⌝.

  Definition FindVmRunPi := {| fic_A := list Z * Z * iroots * nat * state;
                               fic_Prop '(p, a, g, c, s) := vm_run_pi p a g c s; |}.
  Global Instance related_to_vm_run_pi A (prog : A → list Z) acc gdp cap s :
    RelatedTo (λ x : A, vm_run_pi (prog x) (acc x) (gdp x) (cap x) (s x)) := {| rt_fic := FindVmRunPi |}.
  Lemma find_in_context_vm_run_pi T :
    find_in_context FindVmRunPi T :- pattern: prog acc gdp cap s, vm_run_pi prog acc gdp cap s;
      return T (prog, acc, gdp, cap, s).
  Proof. iDestruct 1 as (prog acc gdp cap s) "[Hb HT]". iExists (prog, acc, gdp, cap, s). iFrame. Qed.
  Definition find_in_context_vm_run_pi_inst := [instance find_in_context_vm_run_pi with FICSyntactic].
  Global Existing Instance find_in_context_vm_run_pi_inst | 1.
  Lemma subsume_vm_run_pi A M p1 a1 g1 c1 s1 (p2 : A → list Z) a2 g2 c2 s2 T :
    (∃ x, ⌜p1 = p2 x⌝ ∗ ⌜a1 = a2 x⌝ ∗ ⌜g1 = g2 x⌝ ∗ ⌜c1 = c2 x⌝ ∗ ⌜s1 = s2 x⌝ ∗ T x)
    ⊢ subsume (vm_run_pi p1 a1 g1 c1 s1) M (λ x, vm_run_pi (p2 x) (a2 x) (g2 x) (c2 x) (s2 x)) T.
  Proof. iIntros "(% & -> & -> & -> & -> & -> & ?) ? !>". iExists _. iFrame. Qed.
  Definition subsume_vm_run_pi_inst := [instance subsume_vm_run_pi].
  Global Existing Instance subsume_vm_run_pi_inst.
End run.
Global Typeclasses Opaque vm_run_pi.

(** The opcode numbers of [loop_ops_pi]. *)
Definition loop_numbers_pi : list Z := (λ o, Z.of_nat (opcode_number o)) <$> loop_ops_pi.
Lemma loop_numbers_pi_spec op : op ∈ loop_ops_pi → Z.of_nat (opcode_number op) ∈ loop_numbers_pi.
Proof. move=> H. rw /loop_numbers_pi. exact: (list_elem_of_fmap_2 (λ o, Z.of_nat (opcode_number o))). Qed.

(** The largest number of [loop_ops_pi] (CHECKTAIL0INT63). *)
Definition loop_max_pi : Z := 113.
Lemma loop_numbers_pi_range : Forall (λ m, 0 ≤ m ≤ loop_max_pi) loop_numbers_pi.
Proof. apply (bool_decide_unpack _). by vm_compute. Qed.

Lemma not_loop_number_pi n lo hi :
  lo < n ∨ n < 0 → n ≤ hi ∨ loop_max_pi < n →
  n ∉ filter (λ m, lo < m ≤ hi) loop_numbers_pi → n ∉ loop_numbers_pi.
Proof.
  move=> Hlo Hhi Hf Hn. apply: Hf. apply/list_elem_of_filter. split; [|done].
  move: loop_numbers_pi_range => /Forall_forall /(_ n Hn). rw /loop_max_pi in Hhi *. lia.
Qed.

Lemma not_loop_number_pi_big n : loop_max_pi < n → n ∉ loop_numbers_pi.
Proof.
  move=> Hn Hin. move: loop_numbers_pi_range => /Forall_forall /(_ n Hin). lia.
Qed.

(** The hypothesis of the loop at one state [σ] of ghost capacity [c]:
    the body of [ModelInt63.vm_safe_pi_def]. *)
Definition safe_at_pi (prog : list Z) (acc : Z) (gdp : iroots) (σ : state) (c : nat) : Prop :=
    (length σ.(st_stack) + 6 ≤ c)%nat ∧
    (final prog σ σ.(st_accu) ∨
     ∃ op σ', op ∈ loop_ops_pi ∧ operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
              handler_pi prog acc gdp op (fetched σ) σ' ∧ c_ok_pi prog op (fetched σ) ∧
              (op = CLOSURECOFIX → ∀ nf, operand prog (σ.(st_pc) + 1) = Some nf →
                 (length σ.(st_stack) + (Z.to_nat nf + 2) + 6 ≤ c)%nat) ∧
              (op ≠ RESTART → ∀ σ'', handler_pi prog acc gdp op (fetched σ) σ'' →
                 ¬ grows op σ σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat) ∧
              (∀ σ'', handler_pi prog acc gdp op (fetched σ) σ'' →
                 0 ≤ σ''.(st_pc) ∧ (Z.to_nat σ''.(st_pc) < length prog)%nat)).

(** The hypothesis at [σ], for a ghost capacity at most [m]: what the
    lemmas on one handler step below use. *)
Definition safe_here_pi (prog : list Z) (acc : Z) (gdp : iroots) (σ : state) (m : nat) : Prop :=
  ∃ c, (c ≤ m)%nat ∧ Z.of_nat c < stack_max ∧ safe_at_pi prog acc gdp σ c.

Lemma safe_here_of_pi prog acc gdp cap σ0 σ m :
  vm_safe_pi prog acc gdp cap σ0 → reach_pi prog acc gdp cap σ0 σ m → safe_here_pi prog acc gdp σ m.
Proof.
  rw vm_safe_pi_unseal => Hs [c [Hc [Hb Hr]]]. exists c. split_and! => //. exact: Hs _ _ Hr Hb.
Qed.

Section loop.
  Context (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  Lemma reach_pi_refl : Z.of_nat cap < stack_max → reach_pi prog acc gdp cap σ0 σ0 cap.
  Proof. move=> Hb. exists cap. split_and!; [lia|done|exact: rtc_refl]. Qed.

  (** The ghost run is a run of the machine with primitive integers. *)
  Lemma cap_rtc_pi (x y : state * nat) :
    rtc (cap_step_pi prog acc gdp) x y → rtc (vm_step_pi prog acc gdp) x.1 y.1.
  Proof.
    elim=> [z|z1 z2 z3 H12 _ IH]; first exact: rtc_refl.
    apply: rtc_l; last exact: IH. exact: cap_step_pi_vm_step H12.
  Qed.

  Lemma reach_pi_rtc σ m : reach_pi prog acc gdp cap σ0 σ m → rtc (vm_step_pi prog acc gdp) σ0 σ.
  Proof. move=> [c [_ [_ Hr]]]. exact: (cap_rtc_pi _ _ Hr). Qed.

  Lemma safe_cap_pi pc stk a e x h m :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    (length stk + 6 ≤ m)%nat.
  Proof. move=> [c [Hc [Hb Hs]]]. case: Hs => /= ? _. lia. Qed.

  Lemma safe_pc_pi pc stk a e x h m :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc ∧ (Z.to_nat pc < length prog)%nat.
  Proof.
    move=> [c [_ [Hb Hs]]]. have [n Hn] : ∃ n, operand prog pc = Some n.
    { case: Hs => _ [[/= Hf _] |[op' [σ' [_ [/= Ho _]]]]]; eauto. }
    case: (operand_inv _ _ _ Hn) => ? Hl. split; [done|]. exact: lookup_lt_Some Hl.
  Qed.

  (** The handler of [op] at [pc] can run: the step of [vm_safe_pi]. *)
  Lemma safe_step_gen pc stk a e x h m op :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ STOP →
    ∃ σ', handler_pi prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok_pi prog op (St (pc + 1) stk a e x h).
  Proof.
    move=> [c [_ [Hb Hs]]] Hpc Hop Hne. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: Hs => _ [[/= Hf _] |[op' [σ' [_ [/= Ho [Hh [Hc _]]]]]]].
    - rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq. exfalso. apply: Hne. exact: opcode_number_inj.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. rw (opcode_number_inj _ _ Heq). by exists σ'.
  Qed.

  (** ... as a step of [handler_co] for an opcode that is not a check ... *)
  Lemma safe_step_pi pc stk a e x h m op :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ STOP →
    prim_op_of_opcode op = None → prim_op_of_opcode_g op = None → op ≠ SUBSTINSTANCE →
    ∃ σ', handler_co prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok_co prog op (St (pc + 1) stk a e x h).
  Proof.
    move=> Hs Hpc Hop Hne Hp Hg Hu.
    case: (safe_step_gen _ _ _ _ _ _ _ op Hs Hpc Hop Hne) => σ' [[Hh|[Hh|Hh]] [Hc _]].
    - by exists σ'.
    - destruct (handler_i_int _ _ _ _ _ _ Hh) as [[y Ey] | [y Ey]]; [by rw Hp in Ey|by rw Hg in Ey].
    - by case: (handler_u_not_int _ _ _ _ _ Hh).
  Qed.

  (** ... as a step of [handler_u] for SUBSTINSTANCE. *)
  Lemma safe_step_u pc stk a e x h m :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number SUBSTINSTANCE)) →
    ∃ σ', handler_u prog gdp SUBSTINSTANCE (St (pc + 1) stk a e x h) σ'.
  Proof.
    move=> Hs Hpc Hop.
    case: (safe_step_gen _ _ _ _ _ _ _ SUBSTINSTANCE Hs Hpc Hop ltac:(discriminate)) => σ' [[Hh|[Hh|Hh]] _].
    - by case: (handler_co_not_inst _ _ _ _ _ _ Hh).
    - by destruct (handler_i_int _ _ _ _ _ _ Hh) as [[y Ey] | [y Ey]]; discriminate Ey.
    - by exists σ'.
  Qed.

  (** ... and as a step of [handler_i] for a check. *)
  Lemma safe_step_i pc stk a e x h m op :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    is_Some (prim_op_of_opcode op) →
    ∃ σ', handler_i prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok_i prog op (St (pc + 1) stk a e x h).
  Proof.
    move=> Hs Hpc Hop [po Hp].
    have Hne : op ≠ STOP by move=> E; subst op; discriminate Hp.
    case: (safe_step_gen _ _ _ _ _ _ _ op Hs Hpc Hop Hne) => σ' [[Hh|[Hh|Hh]] [_ [Hc _]]].
    - by rw (handler_co_not_int _ _ _ _ _ _ Hh) in Hp.
    - by exists σ'.
    - by case: (handler_u_not_int _ _ _ _ _ Hh) => _ [E _]; rw E in Hp.
  Qed.

  (** ... and for one of the ten other operations. *)
  Lemma safe_step_ig pc stk a e x h m op :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    is_Some (prim_op_of_opcode_g op) →
    ∃ σ', handler_i prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok_ig prog op (St (pc + 1) stk a e x h).
  Proof.
    move=> Hs Hpc Hop [po Hp].
    have Hne : op ≠ STOP by move=> E; subst op; discriminate Hp.
    case: (safe_step_gen _ _ _ _ _ _ _ op Hs Hpc Hop Hne) => σ' [[Hh|[Hh|Hh]] [_ [_ Hc]]].
    - by rw (handler_co_not_int_g _ _ _ _ _ _ Hh) in Hp.
    - by exists σ'.
    - by case: (handler_u_not_int _ _ _ _ _ Hh) => _ [_ E]; rw E in Hp.
  Qed.

  (** The opcode at [pc] is not one of the loop: unreachable. *)
  Lemma safe_default_pi pc stk a e x h m n :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some n →
    n ≠ Z.of_nat (opcode_number STOP) →
    (∀ op, op ∈ loop_ops_pi → n ≠ Z.of_nat (opcode_number op)) → False.
  Proof.
    move=> [c [_ [Hb Hs]]] Hpc Hn Hstop Hops. have Hn' := operand_lookup prog _ _ Hpc Hn.
    case: Hs => _ [[/= Hf _] |[op' [σ' [Hin [/= Ho _]]]]].
    - rw Hn' in Hf. case: Hf => ?. by apply: Hstop.
    - rw Hn' in Ho. case: Ho => ?. by apply: (Hops op').
  Qed.

  Lemma safe_default_pi' pc stk a e x h m n :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    prog !! Z.to_nat pc = Some n → n ≠ Z.of_nat (opcode_number STOP) → n ∉ loop_numbers_pi → False.
  Proof.
    move=> Hs Hn Hstop Hl. have [Hpc _] := safe_pc_pi _ _ _ _ _ _ _ Hs.
    apply: (safe_default_pi _ _ _ _ _ _ _ _ Hs Hpc Hn Hstop) => op Hop Heq.
    apply: Hl. rw Heq. exact: loop_numbers_pi_spec.
  Qed.

  (** Extending the run: collections, then a handler step. *)
  Lemma gc_rtc_pc_pi p σ1 σ2 c :
    rtc (gc_step_full gdp) σ1 σ2 →
    rtc (cap_step_pi prog acc gdp) (with_pc p σ1, c) (with_pc p σ2, c).
  Proof.
    elim=> [σ|σa σb σc [Hc Heq] _ IH]; [done|].
    apply: rtc_l; [|exact: IH]. apply: cappi_gc. split; [exact Hc|].
    rw Heq. by case: σa {Hc Heq IH}.
  Qed.

  Lemma reach_step_pi pc stk a e x h h1 op σ' m m' :
    reach_pi prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    rtc (gc_step_full gdp) (St (pc + 1) stk a e x h) (St (pc + 1) stk a e x h1) →
    handler_pi prog acc gdp op (St (pc + 1) stk a e x h1) σ' →
    (check_bump op (op_size prog pc) (length stk) (length σ'.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pi prog acc gdp cap σ0 σ' m'.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hpc Hop Hgc Hh Hm Hm'. have Hop' := operand_lookup prog _ _ Hpc Hop.
    exists (check_bump op (op_size prog pc) (length stk) (length σ'.(st_stack)) c).
    have Hle := check_bump_mono op (op_size prog pc) (length stk) (length σ'.(st_stack)) _ _ Hc.
    split; first lia. split; first lia.
    apply: rtc_trans; [exact: Hr|].
    apply: rtc_trans; [exact: (gc_rtc_pc_pi pc _ _ c Hgc)|].
    apply: rtc_once. exact: (cappi_handler _ _ _ (St pc stk a e x h1) σ' op c Hop' Hh).
  Qed.

  (** A collection after the step (the signal check of [check_stack]). *)
  Lemma reach_collect_pi pc stk a e x h h2 m :
    reach_pi prog acc gdp cap σ0 (St pc stk a e x h) m → collect (a :: e :: stk ++ ir_list gdp) h h2 →
    reach_pi prog acc gdp cap σ0 (St pc stk a e x h2) m.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hcl. exists c. split_and! => //. apply: rtc_r; [exact: Hr|].
    apply: cappi_gc. by split.
  Qed.

  (** The state after a handler step that is not a check (other than
      RESTART's) leaves six free stack words. *)
  Lemma safe_next_pi pc stk a e x h m op σ' :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ RESTART →
    handler_co prog acc gdp op (St (pc + 1) stk a e x h) σ' →
    ¬ LoopCofix.forces op (St pc stk a e x h) σ' → (length σ'.(st_stack) + 6 ≤ m)%nat.
  Proof.
    move=> [c [Hc [Hb Hs]]] Hpc Hop Hne Hh Hf'. have Hop' := operand_lookup prog _ _ Hpc Hop.
    have Hp := handler_co_not_int _ _ _ _ _ _ Hh.
    case: Hs => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [_ [Hn _]]]]]]]]].
    - exfalso. move: Hh. rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq.
      have -> : op = STOP by apply: opcode_number_inj; exact Heq.
      destruct 1 as [[[H | H] | H] | H]; inversion H; subst;
        repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      have := Hn Hne _ (or_introl Hh) (not_grows _ _ _ Hp (handler_co_not_int_g _ _ _ _ _ _ Hh) Hf'). lia.
  Qed.

  (** ... and its [pc] is in the bytecode (BRANCH). *)
  Lemma safe_next_pc_pi pc stk a e x h m op σ' :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    handler_pi prog acc gdp op (St (pc + 1) stk a e x h) σ' →
    0 ≤ σ'.(st_pc) ∧ (Z.to_nat σ'.(st_pc) < length prog)%nat.
  Proof.
    move=> [c [Hc [Hb Hs]]] Hpc Hop Hh. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: Hs => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [_ [_ Hn]]]]]]]]].
    - exfalso. move: Hh. rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq.
      have -> : op = STOP by apply: opcode_number_inj; exact Heq.
      case=> [Hh|[Hh|Hh]]; last (by case: (handler_u_not_int _ _ _ _ _ Hh));
        first last; first by destruct (handler_i_int _ _ _ _ _ _ Hh) as [[y Ey] | [y Ey]]; discriminate Ey.
      destruct Hh as [[[H | H] | H] | H]; inversion H; subst;
        repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      exact: Hn Hh.
  Qed.

  (** The handler step of [op] as [handler_x] (LoopCofix.safe_step_x). *)
  Lemma safe_step_x_pi pc stk a e x h m op :
    op = PUSHFIELDS ∨ op = PUSHACCMANY →
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    ∃ σ', handler_x prog op (St (pc + 1) stk a e x h) σ' ∧ (length σ'.(st_stack) + 6 ≤ m)%nat.
  Proof.
    move=> Hin Hs Hpc Hop. have Hne : op ≠ STOP by case: Hin => ->.
    have Hnr : op ≠ RESTART by case: Hin => ->.
    case: (safe_step_pi _ _ _ _ _ _ _ op Hs Hpc Hop Hne ltac:(by case: Hin => ->) ltac:(by case: Hin => ->)
             ltac:(by case: Hin => ->))
      => σ' [Hh _].
    have Hc := safe_next_pi _ _ _ _ _ _ _ _ _ Hs Hpc Hop Hnr Hh
      (not_forces op _ _ ltac:(by case: Hin => ->) ltac:(by case: Hin => ->)).
    destruct Hh as [[[Hh | Hh] | Hh] | Hh]; [exfalso|by exists σ'|exfalso|exfalso];
    case: Hin => ?; subst; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  Qed.

  (** The handler step of [op] as [handler_y] (LoopCofix.safe_step_y). *)
  Lemma safe_step_y_pi pc stk a e x h m op :
    op ∈ [BRANCH; PUSHENVACCMANY; ENSURESTACKCAPACITY; GETGLOBAL; PUSHGETGLOBAL] →
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    ∃ σ', handler_y prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok prog op (St (pc + 1) stk a e x h) ∧
      (length σ'.(st_stack) + 6 ≤ m)%nat ∧ 0 ≤ σ'.(st_pc) ∧ (Z.to_nat σ'.(st_pc) < length prog)%nat.
  Proof.
    move=> Hin Hs Hpc Hop. have Hne : op ≠ STOP by move=> ?; subst; mem_inv Hin.
    have Hnr : op ≠ RESTART by move=> ?; subst; mem_inv Hin.
    have Hp : prim_op_of_opcode op = None by mem_inv Hin.
    have Hg : prim_op_of_opcode_g op = None by mem_inv Hin.
    case: (safe_step_pi _ _ _ _ _ _ _ op Hs Hpc Hop Hne Hp Hg ltac:(by move=> ?; subst; mem_inv Hin)) => σ' [Hh Hc].
    have Hcap := safe_next_pi _ _ _ _ _ _ _ _ _ Hs Hpc Hop Hnr Hh
      (not_forces op _ _ ltac:(by move=> ?; subst; mem_inv Hin) ltac:(by move=> ?; subst; mem_inv Hin)).
    have Hpc' := safe_next_pc_pi _ _ _ _ _ _ _ _ _ Hs Hpc Hop (or_introl Hh).
    destruct Hh as [[[Hh | Hh] | Hh] | Hh]; [exfalso|exfalso|(exists σ'; split; [done|split; [exact: (proj1 Hc)|done]])|exfalso];
    mem_inv Hin; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  Qed.

  (** The capacity preconditions of PUSHFIELDS, PUSHACCMANY and
      PUSHENVACCMANY (c/src/vm_ext.h), for the state before the fetch. *)
  Lemma safe_cap_PUSHFIELDS_pi pc stk a e x h m :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number PUSHFIELDS)) →
    (length (take (Z.to_nat (prog !!! Z.to_nat (pc + 1))) (env_fields h a) ++ stk) + 3 ≤ m)%nat.
  Proof.
    move=> Hs Hpc Hop.
    case: (safe_step_x_pi _ _ _ _ _ _ _ PUSHFIELDS ltac:(by left) Hs Hpc Hop) => σ' [Hh Hc].
    have {}Hc : (length σ'.(st_stack) + 3 ≤ m)%nat by lia.
    inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    match goal with H : operand _ _ = Some _ |- _ => case: (operand_inv _ _ _ H) => _ Hn end.
    rw (list_lookup_total_correct _ _ _ Hn) /env_fields /=.
    match goal with H : h !! _ = Some _ |- _ => rw H end. exact Hc.
  Qed.

  Lemma safe_cap_PUSHACCMANY_pi pc stk a e x h m :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number PUSHACCMANY)) →
    (length (pushaccmany_stk (prog !!! Z.to_nat (pc + 1)) (prog !!! Z.to_nat (pc + 1 + 1)) a stk) + 3 ≤ m)%nat.
  Proof.
    move=> Hs Hpc Hop.
    case: (safe_step_x_pi _ _ _ _ _ _ _ PUSHACCMANY ltac:(by right) Hs Hpc Hop) => σ' [Hh Hc].
    have {}Hc : (length σ'.(st_stack) + 3 ≤ m)%nat by lia.
    inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    do 2 match goal with H : operand _ _ = Some _ |- _ =>
      case: (operand_inv _ _ _ H) => _ ?; clear H end.
    repeat match goal with H : prog !! ?i = Some _ |- context [prog !!! ?i] =>
      rw (list_lookup_total_correct _ _ _ H) end.
    exact Hc.
  Qed.

  Lemma safe_cap_PUSHENVACCMANY_pi pc stk a e x h m :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number PUSHENVACCMANY)) →
    (length stk + Z.to_nat (prog !!! Z.to_nat (pc + 1 + 1)) + 6 ≤ m)%nat.
  Proof.
    move=> Hs Hpc Hop.
    case: (safe_step_y_pi _ _ _ _ _ _ _ PUSHENVACCMANY ltac:(by apply list_elem_of_further; left) Hs Hpc Hop)
      => σ' [Hh [_ [Hc _]]].
    inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
    do 2 match goal with H : operand _ _ = Some _ |- _ =>
      case: (operand_inv _ _ _ H) => _ ?; clear H end;
    repeat match goal with H : prog !! ?i = Some _ |- context [prog !!! ?i] =>
      rw (list_lookup_total_correct _ _ _ H) end;
    move: Hc => /=; rw length_app length_take length_drop /=; lia.
  Qed.

  Lemma reach_gc_pi σ σ' m : reach_pi prog acc gdp cap σ0 σ m → rtc (gc_step_full gdp) σ σ' →
    reach_pi prog acc gdp cap σ0 σ' m.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hg. exists c. split_and! => //.
    apply: rtc_trans; [exact: Hr|]. elim: Hg {Hr} => [σa|σa σb σc Hab _ IH]; first exact: rtc_refl.
    apply: rtc_l; [|exact: IH]. exact: cappi_gc.
  Qed.

  (** A handler of the machine with cofixpoints between collections
      ([co_run]: MAKESWITCHBLOCK, PROJ, CLOSURECOFIX). *)
  Lemma reach_co_run_pi pc stk a e x h op σ2 m m' :
    reach_pi prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    co_run prog acc gdp op (St (pc + 1) stk a e x h) σ2 →
    (check_bump op (op_size prog pc) (length stk) (length σ2.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pi prog acc gdp cap σ0 σ2 m'.
  Proof.
    move=> Hr Hpc Hop [σa [σb [Ha [Hh Hb]]]] Hm Hm'.
    have Ea := gc_rtc_eq _ _ _ Ha. have Eb := gc_rtc_eq _ _ _ Hb.
    rw Ea /= in Ha Hh. have Es : σ2.(st_stack) = σb.(st_stack) by rw Eb; case: σb {Eb Hh Hb}.
    rw Es in Hm.
    have Hrb := reach_step_pi _ _ _ _ _ _ _ _ _ _ _ Hr Hpc Hop Ha (or_introl Hh) Hm Hm'.
    exact: reach_gc_pi Hrb Hb.
  Qed.

  (** A check, then the collections of its stack check ([i_run], the
      postcondition of the handlers of vm_int63.h). *)
  Lemma reach_i_run pc stk a e x h op σ2 m m' :
    reach_pi prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    i_run prog acc gdp op (St (pc + 1) stk a e x h) σ2 →
    (check_bump op (op_size prog pc) (length stk) (length σ2.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pi prog acc gdp cap σ0 σ2 m'.
  Proof.
    move=> Hr Hpc Hop [σb [Hh Hb]] Hm Hm'.
    have Eb := gc_rtc_eq _ _ _ Hb.
    have Es : σ2.(st_stack) = σb.(st_stack) by rw Eb; case: σb {Eb Hh Hb}.
    rw Es in Hm.
    have Hrb := reach_step_pi _ _ _ _ _ _ _ _ _ _ _ Hr Hpc Hop (rtc_refl _ _) (or_intror (or_introl Hh)) Hm Hm'.
    exact: reach_gc_pi Hrb Hb.
  Qed.

  (** The same for the ten other operations: collections (the allocation
      of the result), the step, collections ([i_run_g], the postcondition
      of their handlers in vm_int63.h). *)
  Lemma reach_i_run_g pc stk a e x h op σ2 m m' :
    reach_pi prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    i_run_g prog acc gdp op (St (pc + 1) stk a e x h) σ2 →
    (check_bump op (op_size prog pc) (length stk) (length σ2.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach_pi prog acc gdp cap σ0 σ2 m'.
  Proof.
    move=> Hr Hpc Hop [σa [σb [Ha [Hh Hb]]]] Hm Hm'.
    have Ea := gc_rtc_eq _ _ _ Ha. have Eb := gc_rtc_eq _ _ _ Hb.
    rw Ea /= in Ha Hh. have Es : σ2.(st_stack) = σb.(st_stack) by rw Eb; case: σb {Eb Hh Hb}.
    rw Es in Hm.
    have Hrb := reach_step_pi _ _ _ _ _ _ _ _ _ _ _ Hr Hpc Hop Ha (or_intror (or_introl Hh)) Hm Hm'.
    exact: reach_gc_pi Hrb Hb.
  Qed.

  (** The capacity precondition of CLOSURECOFIX (c/src/vm_cofix.h). *)
  Lemma safe_cap_CLOSURECOFIX_pi pc stk a e x h m nf :
    safe_here_pi prog acc gdp (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CLOSURECOFIX)) →
    operand prog (pc + 1) = Some nf →
    (length stk + (Z.to_nat nf + 2) + 6 ≤ m)%nat.
  Proof.
    move=> [c [Hc [Hb Hs]]] Hpc Hop Hnf. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: Hs => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [Hn _]]]]]]]].
    - rw Hop' in Hf. by case: Hf.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq.
      have Eop := opcode_number_inj CLOSURECOFIX op' Heq. subst op'.
      have := Hn eq_refl _ Hnf. lia.
  Qed.
End loop.

(** The capacity after a check: unchanged, or the stack check of APPLY2
    after a call of the constant (the stack grows). *)
Lemma bump_int63 prog pc op n n' m m' :
  is_Some (prim_op_of_opcode op) ∨ is_Some (prim_op_of_opcode_g op) →
  (m ≤ m')%nat → ((n < n')%nat → (n' + 256 ≤ m')%nat) →
  (check_bump op (op_size prog pc) n n' m ≤ m')%nat.
Proof.
  move=> Hp Hm Hn.
  destruct op; try (case: Hp => -[po Hp]; discriminate Hp); rw /check_bump /stack_threshold;
    case: Nat.ltb_spec => H; first [lia | have := Hn H; lia].
Qed.

(** ** Preconditions of the handlers *)

(** The precondition of CLOSURECOFIX (c/src/vm_cofix.h), with its
    capacity, as [LoopCofix.pre_CLOSURECOFIX_co]. *)
Lemma pre_CLOSURECOFIX_pi prog acc gdp L pc stk a e x h σ' :
  safe_here_pi prog acc gdp (St pc stk a e x h) (vl_cap L) →
  0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CLOSURECOFIX)) →
  handler_co prog acc gdp CLOSURECOFIX (St (pc + 1) stk a e x h) σ' →
  c_ok_co prog CLOSURECOFIX (St (pc + 1) stk a e x h) →
  ∃ nf nv st, operand prog (pc + 1) = Some nf ∧ operand prog (pc + 1 + 1) = Some nv ∧
    operand prog (pc + 1 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf + nv + 3 < 2 ^ 31 ∧
    (Z.to_nat (pc + 1 + 3 + 2 * nf) ≤ length prog)%nat ∧
    (Z.to_nat nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧
    (Z.to_nat nf + 8 ≤ stack_free L stk)%nat ∧
    ∀ j, (j < Z.to_nat nf)%nat →
      0 ≤ lbl_at prog (pc + 1 + 3) j ≤ Z.of_nat (length prog) ∧
      0 ≤ lbl_at prog (pc + 1 + 3 + nf) j ≤ Z.of_nat (length prog).
Proof.
  move=> Hs Hpc Hop Hh [_ Hz]. case: Hh => [ [ [Hh | Hh] | Hh] | Hh].
  1-3: exfalso; inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  inversion Hh; subst.
  match goal with
  | Hnf : operand _ (pc + 1) = Some ?nf, Hnv : operand _ (pc + 1 + 1) = Some ?nv,
    Hst : operand _ (pc + 1 + 2) = Some ?st |- _ =>
      have [Hb Hl] := Hz _ _ _ Hnf Hnv Hst;
      have Hcap := safe_cap_CLOSURECOFIX_pi _ _ _ _ _ _ _ _ _ _ nf Hs Hpc Hop Hnf;
      case: (operand_inv _ _ _ Hnf) => _ ?; case: (operand_inv _ _ _ Hnv) => _ ?;
      case: (operand_inv _ _ _ Hst) => _ ?;
      exists nf, nv, st
  end.
  rw /stack_free. split_and!; (done || lia || idtac).
Qed.

(** What the fallback of a check needs ([apply2_pre]), from the premises
    of [hi_apply] or [hi_apply_g]. *)
Lemma apply2_pre_of prog gdp pc stk a e x h n bg gbl g c :
  0 ≤ pc → operand prog pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg → h !! bg = Some gbl →
  ordinary_block gbl →
  gbl.(blk_fields) !! Z.to_nat n = Some g → closure_code (St pc stk a e x h) g = Some c →
  0 ≤ x ≤ tagged_max → apply2_pre prog gdp pc h x.
Proof.
  move=> Hpc Ho Hn0 Hg Hb Hgo Hf Hcc Hx.
  case: (closure_code_inv_o _ _ _ Hcc) => b [k [bl [Eg [Hk [Hbl [Hbo Hc']]]]]].
  case: (operand_inv _ _ _ Ho) => _ Hl0. subst g.
  exists n, bg, gbl, b, k, bl, c. simpl in Hbl. do 11 (split; first done). done.
Qed.

(** The precondition of the handlers of the checks (c/src/vm_int63.h),
    from the step of [handler_i] and [c_ok_i]: the operand, the arguments
    (not return addresses), and, when they are not both immediates, what
    the call of the constant needs ([apply2_pre]). *)
Lemma pre_int63 prog acc gdp op pc stk a e x h σ' :
  is_Some (prim_op_of_opcode op) →
  0 ≤ pc → handler_i prog acc gdp op (St pc stk a e x h) σ' → c_ok_i prog op (St pc stk a e x h) →
  ∃ n y rest, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ stk = y :: rest ∧
    (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧
    (¬ (is_long a ∧ is_long y) → apply2_pre prog gdp pc h x).
Proof.
  move=> Hp Hpc Hh Hc.
  case: (Hc Hp) => [[n [Hn _]] [[Hx0 Hx1] [Hne [Ha Hy]]]] /=.
  simpl in Hn, Hx0, Hx1, Hne, Ha, Hy.
  case: (operand_inv _ _ _ Hn) => _ Hl. clear Hc.
  case: stk Hh Hne Hy => [|y rest] Hh Hne Hy; first done.
  exists n, y, rest. split_and!; try done.
  { move=> c E. subst y. exact: (Hy c rest). }
  move=> Hnl. case: Hp => pop Hp. inversion Hh; subst.
  - exfalso. apply: Hnl. simplify_eq. by split.
  - by eapply apply2_pre_of; eauto.
  - exfalso; match goal with H : prim_op_of_opcode_g op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ Hp) in H end.
  - exfalso; match goal with H : prim_op_of_opcode_g op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ Hp) in H end.
  - exfalso; match goal with H : prim_op_of_opcode_g op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ Hp) in H end.
Qed.

(** The same for the ten other operations, by their arity, from
    [c_ok_ig]: the fallback calls the constant with APPLY1, APPLY2 or
    APPLY3, which need the same as [apply2_pre]. *)
Lemma pre_int63_g1 prog acc gdp op pop pc stk a e x h σ' :
  prim_op_of_opcode_g op = Some pop → PrimOps.prim_arity pop = 1%nat →
  0 ≤ pc → handler_i prog acc gdp op (St pc stk a e x h) σ' → c_ok_ig prog op (St pc stk a e x h) →
  ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ (∀ c, a ≠ WRet c) ∧
    (¬ is_long a → apply2_pre prog gdp pc h x).
Proof.
  move=> Hp Har Hpc Hh Hc.
  case: (Hc _ Hp) => [[n [Hn _]] [[Hx0 Hx1] [Hlen [Ha Hy]]]] /=.
  simpl in Hn, Hx0, Hx1, Hlen, Ha, Hy.
  case: (operand_inv _ _ _ Hn) => _ Hl. clear Hc.
  exists n. split_and!; try done.
  move=> Hnl. inversion Hh; subst.
  - exfalso. match goal with H : prim_op_of_opcode op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ H) in Hp end.
  - exfalso. match goal with H : prim_op_of_opcode op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ H) in Hp end.
  - exfalso. by apply: Hnl.
  - exfalso. by apply: Hnl.
  - by eapply apply2_pre_of; eauto.
Qed.

Lemma pre_int63_g2 prog acc gdp op pop pc stk a e x h σ' :
  prim_op_of_opcode_g op = Some pop → PrimOps.prim_arity pop = 2%nat →
  0 ≤ pc → handler_i prog acc gdp op (St pc stk a e x h) σ' → c_ok_ig prog op (St pc stk a e x h) →
  ∃ n y rest, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ stk = y :: rest ∧
    (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧
    (¬ (is_long a ∧ is_long y) → apply2_pre prog gdp pc h x).
Proof.
  move=> Hp Har Hpc Hh Hc.
  case: (Hc _ Hp) => [[n [Hn _]] [[Hx0 Hx1] [Hlen [Ha Hy]]]] /=.
  simpl in Hn, Hx0, Hx1, Hlen, Ha, Hy. rw Har /= in Hlen Hy.
  case: (operand_inv _ _ _ Hn) => _ Hl. clear Hc.
  case: stk Hh Hlen Hy => [|y rest] Hh Hlen Hy; first by simpl in Hlen; lia.
  exists n, y, rest. split_and!; try done.
  { move=> c E. subst y. apply: (Hy c). by left. }
  move=> Hnl. inversion Hh; subst.
  - exfalso. match goal with H : prim_op_of_opcode op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ H) in Hp end.
  - exfalso. match goal with H : prim_op_of_opcode op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ H) in Hp end.
  - exfalso. match goal with
    | H : prim_op_of_opcode_g op = Some ?p', HL : length ?bs = _, HS : _ = map WInt ?bs ++ _ |- _ =>
        rw Hp in H; case: H => ?; subst p'; rw Har in HL;
        destruct bs as [|b1 [|? ?]]; simpl in HL, HS; try lia;
        injection HS => _ ?; subst; by apply: Hnl
    end.
  - exfalso. match goal with
    | H : prim_op_of_opcode_g op = Some ?p', HL : length ?bs = _, HS : _ = map WInt ?bs ++ _ |- _ =>
        rw Hp in H; case: H => ?; subst p'; rw Har in HL;
        destruct bs as [|b1 [|? ?]]; simpl in HL, HS; try lia;
        injection HS => _ ?; subst; by apply: Hnl
    end.
  - by eapply apply2_pre_of; eauto.
Qed.

Lemma pre_int63_g3 prog acc gdp op pop pc stk a e x h σ' :
  prim_op_of_opcode_g op = Some pop → PrimOps.prim_arity pop = 3%nat →
  0 ≤ pc → handler_i prog acc gdp op (St pc stk a e x h) σ' → c_ok_ig prog op (St pc stk a e x h) →
  ∃ n y1 y2 rest, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ stk = y1 :: y2 :: rest ∧
    (∀ c, a ≠ WRet c) ∧ (∀ c, y1 ≠ WRet c) ∧ (∀ c, y2 ≠ WRet c) ∧
    (¬ (is_long a ∧ is_long y1 ∧ is_long y2) → apply2_pre prog gdp pc h x).
Proof.
  move=> Hp Har Hpc Hh Hc.
  case: (Hc _ Hp) => [[n [Hn _]] [[Hx0 Hx1] [Hlen [Ha Hy]]]] /=.
  simpl in Hn, Hx0, Hx1, Hlen, Ha, Hy. rw Har /= in Hlen Hy.
  case: (operand_inv _ _ _ Hn) => _ Hl. clear Hc.
  case: stk Hh Hlen Hy => [|y1 [|y2 rest]] Hh Hlen Hy; try by simpl in Hlen; lia.
  exists n, y1, y2, rest. split_and!; try done.
  { move=> c E. subst y1. apply: (Hy c). by left. }
  { move=> c E. subst y2. apply: (Hy c). by right; left. }
  move=> Hnl. inversion Hh; subst.
  - exfalso. match goal with H : prim_op_of_opcode op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ H) in Hp end.
  - exfalso. match goal with H : prim_op_of_opcode op = Some _ |- _ => by rw (prim_op_of_opcode_disj _ _ H) in Hp end.
  - exfalso. match goal with
    | H : prim_op_of_opcode_g op = Some ?p', HL : length ?bs = _, HS : _ = map WInt ?bs ++ _ |- _ =>
        rw Hp in H; case: H => ?; subst p'; rw Har in HL;
        destruct bs as [|b1 [|b2 [|? ?]]]; simpl in HL, HS; try lia;
        injection HS => _ ? ?; subst; by apply: Hnl
    end.
  - exfalso. match goal with
    | H : prim_op_of_opcode_g op = Some ?p', HL : length ?bs = _, HS : _ = map WInt ?bs ++ _ |- _ =>
        rw Hp in H; case: H => ?; subst p'; rw Har in HL;
        destruct bs as [|b1 [|b2 [|? ?]]]; simpl in HL, HS; try lia;
        injection HS => _ ? ?; subst; by apply: Hnl
    end.
  - by eapply apply2_pre_of; eauto.
Qed.

(** ** The hypothesis on the machine with cofixpoints

    From a state of [vm_safe_co], the runs of [cap_step_pi] are runs of
    [cap_step_co]: the opcode of every reachable state is one of
    [loop_ops_co], none of which is a check. *)
Section co.
  Context (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  Lemma cap_pi_co y :
    vm_safe_co prog acc gdp cap σ0 → rtc (cap_step_pi prog acc gdp) (σ0, cap) y →
    Z.of_nat y.2 < stack_max → rtc (cap_step_co prog acc gdp) (σ0, cap) y.
  Proof.
    rw vm_safe_co_unseal => Hs Hr0.
    move: y Hr0. apply: (rtc_ind_r (R := cap_step_pi prog acc gdp)
      (λ y, Z.of_nat y.2 < stack_max → rtc (cap_step_co prog acc gdp) (σ0, cap) y)).
    { move=> _. exact: rtc_refl. }
    move=> [σ c] [σ' c'] Hr Hst IH Hb.
    have Hcc : (c ≤ c')%nat.
    { inversion Hst; subst; [exact: check_bump_ge|lia]. }
    have Hr' := IH ltac:(simpl in *; lia).
    apply: rtc_r; first exact: Hr'.
    inversion Hst as [σa σb op c0 Hop Hh|σa σb c0 Hgc]; subst; last exact: capco_gc.
    apply: capco_handler; first exact: Hop.
    case: Hh => [Hh|Hh]; first exact: Hh. exfalso.
    have Hp : (prim_op_of_opcode op <> None \/ prim_op_of_opcode_g op <> None) \/ op = SUBSTINSTANCE.
    { case: Hh => Hh; last by right; exact: handler_u_op Hh.
      by left; destruct (handler_i_int _ _ _ _ _ _ Hh) as [[y Ey] | [y Ey]]; [left|right]; rw Ey. }
    case: (Hs _ _ Hr' ltac:(simpl in *; lia)) => _ [ [/= Hf _] | [op' [σ1 [_ [/= Ho [Hh1 _]]]]]].
    - rw Hop in Hf. case: Hf => /Nat2Z.inj Heq.
      have E : op = STOP by apply: opcode_number_inj; exact Heq.
      subst op. by case: Hp => [ [H | H] | H].
    - rw Hop in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      case: Hp => [Hp|E]; last exact: handler_co_not_inst _ _ _ _ _ _ Hh1 E.
      by rw (handler_co_not_int _ _ _ _ _ _ Hh1) (handler_co_not_int_g _ _ _ _ _ _ Hh1) in Hp; case: Hp.
  Qed.

  Lemma vm_safe_co_pi : vm_safe_co prog acc gdp cap σ0 → vm_safe_pi prog acc gdp cap σ0.
  Proof.
    move=> Hs. have Hs' := Hs. move: Hs'. rw vm_safe_co_unseal vm_safe_pi_unseal => Hs' σ c Hr Hb.
    have Hr' := cap_pi_co (σ, c) Hs Hr Hb.
    case: (Hs' _ _ Hr' Hb) => Hcap [Hf | [op [σ1 [Hin [Ho [Hh [Hc [Hcf [Hn Hp]]]]]]]]]; split=> //; first by left.
    right. exists op, σ1.
    have Hpo := handler_co_not_int _ _ _ _ _ _ Hh.
    have Hco : ∀ σ'', handler_pi prog acc gdp op (Loop.fetched σ) σ'' → handler_co prog acc gdp op (Loop.fetched σ) σ''.
    { move=> σ'' [H|[H|H]] //; last by case: (handler_co_not_inst _ _ _ _ _ _ Hh (handler_u_op _ _ _ _ _ H)).
      destruct (handler_i_int _ _ _ _ _ _ H) as [[y Ey] | [y Ey]].
      - by rw Hpo in Ey.
      - by rw (handler_co_not_int_g _ _ _ _ _ _ Hh) in Ey. }
    split_and!.
    - rw /loop_ops_pi. apply/elem_of_app. by left.
    - exact: Ho.
    - by left.
    - split=> //. split; first by move=> [? E]; rw Hpo in E.
      move=> pg E. by rw (handler_co_not_int_g _ _ _ _ _ _ Hh) in E.
    - exact: Hcf.
    - move=> Hne σ'' H Hg. apply: Hn Hne _ (Hco _ H) _. move=> Hf. apply: Hg. by left.
    - move=> σ'' H. exact: Hp _ (Hco _ H).
  Qed.

  Lemma vm_safe_full_pi : vm_safe_full prog acc gdp cap σ0 → vm_safe_pi prog acc gdp cap σ0.
  Proof. move=> Hs. apply: vm_safe_co_pi. exact: vm_safe_full_co. Qed.

  (** The run of the loop from a state of [vm_safe_full] is a run of the
      full machine. *)
  Lemma reach_pi_full σ m :
    vm_safe_full prog acc gdp cap σ0 → reach_pi prog acc gdp cap σ0 σ m → rtc (vm_step_full prog acc gdp) σ0 σ.
  Proof.
    move=> Hs [c [Hc [Hb Hr]]].
    have Hr' := cap_pi_co (σ, c) (vm_safe_full_co _ _ _ _ _ Hs) Hr Hb.
    apply: (reach_full _ _ _ _ _ σ c Hs). exists c. by split_and!.
  Qed.
End co.

(** ** Tactics of the side conditions of the dispatch functions

    As [LoopCofix.vm_loop_pre] and [LoopCofix.vm_loop_post], for the
    hypothesis [vm_safe_pi] and the run [reach_pi].

    The preconditions that [vm_safe_pi] gives at the current state
    ([safe_here_pi]), as the tactic of the dispatch functions under the
    hypothesis of a loop with more handlers (LoopParray.v) also derives
    them; the [default] case is the caller's. *)
Ltac vm_loop_pre_core :=
  match goal with
  | Hs : safe_here_pi ?prog ?acc ?gdp (St ?pc ?stk ?a ?e ?x ?h) ?m |- ?G =>
    lazymatch G with
    | rtc _ _ _ => fail
    | final _ _ _ => fail
    | _ ≠ Z.of_nat (opcode_number _) =>
        (* not STOP (dispatch) *)
        simpl; lia
    | (_ ≤ stack_free _ _)%nat =>
        (* capacity *)
        have := safe_cap_pi _ _ _ _ _ _ _ _ _ _ Hs; rw /stack_free; lia
    | context [vl_cap _] =>
        first
          [ (* capacity, after unfolding *)
            have := safe_cap_pi _ _ _ _ _ _ _ _ _ _ Hs; rw ?/stack_free; lia
          | (* the precondition of CLOSURECOFIX, which states its capacity *)
            match goal with
            | Hl : prog !! Z.to_nat pc = Some 47 |- _ =>
                let Hh := fresh "Hh" in let Hc := fresh "Hc" in let Hpc := fresh "Hpc" in
                destruct (safe_pc_pi _ _ _ _ _ _ _ _ _ _ Hs) as [Hpc _];
                destruct (safe_step_pi _ _ _ _ _ _ _ _ _ _ CLOSURECOFIX Hs Hpc Hl
                            ltac:(discriminate) ltac:(reflexivity) ltac:(reflexivity) ltac:(discriminate)) as [? [Hh Hc]];
                solve [eapply pre_CLOSURECOFIX_pi; [exact Hs | exact Hpc | exact Hl | exact Hh | exact Hc]]
            end
          | (* capacity after the step (PUSHFIELDS, RESTART, PUSHACCMANY) *)
            match goal with
            | Hl : prog !! Z.to_nat pc = Some ?k |- _ =>
                let op := vm_loop_op k in
                let Hpc := fresh "Hpc" in
                destruct (safe_pc_pi _ _ _ _ _ _ _ _ _ _ Hs) as [Hpc _];
                lazymatch op with
                | PUSHFIELDS => have := safe_cap_PUSHFIELDS_pi _ _ _ _ _ _ _ _ _ _ Hs Hpc Hl
                | PUSHACCMANY => have := safe_cap_PUSHACCMANY_pi _ _ _ _ _ _ _ _ _ _ Hs Hpc Hl
                | PUSHENVACCMANY => have := safe_cap_PUSHENVACCMANY_pi _ _ _ _ _ _ _ _ _ _ Hs Hpc Hl
                end;
                (* as the side-condition solvers normalize the goal *)
                let E1 := fresh "E1" in let E2 := fresh "E2" in
                assert (E1 : Z.to_nat (pc + 1) = (Z.to_nat pc + 1)%nat) by lia;
                assert (E2 : Z.to_nat (pc + 1 + 1) = (Z.to_nat pc + 1 + 1)%nat) by lia;
                rw ?E2 ?E1 ?length_app ?length_take ?length_drop ?length_cons => ?; lia
            end ]
    | _ =>
        first
          [ (* the location and length of the bytecode (the global [accumulate]) *)
            assumption
          | (* the precondition of the handler *)
            match goal with
            | Hl : prog !! Z.to_nat pc = Some ?k |- _ =>
                let op := vm_loop_op k in
                let Hh := fresh "Hh" in let Hc := fresh "Hc" in let Hpc := fresh "Hpc" in
                destruct (safe_pc_pi _ _ _ _ _ _ _ _ _ _ Hs) as [Hpc _];
                let po := eval vm_compute in (prim_op_of_opcode op) in
                let pg := eval vm_compute in (prim_op_of_opcode_g op) in
                (* undo the normalization of the operand's position *)
                let E1 := fresh "E1" in
                assert (E1 : Z.to_nat (pc + 1) = (Z.to_nat pc + 1)%nat) by lia;
                lazymatch po with
                | Some _ =>
                    (* a check *)
                    destruct (safe_step_i _ _ _ _ _ _ _ _ _ _ op Hs Hpc Hl ltac:(by eexists))
                      as [? [Hh Hc]];
                    rw -?E1; solve [eapply (pre_int63 _ _ _ op); [by eexists | lia | exact Hh | exact Hc]]
                | None =>
                lazymatch pg with
                | Some _ =>
                    (* one of the ten other operations, by its arity *)
                    destruct (safe_step_ig _ _ _ _ _ _ _ _ _ _ op Hs Hpc Hl ltac:(by eexists))
                      as [? [Hh Hc]];
                    rw -?E1;
                    first [ solve [eapply (pre_int63_g1 _ _ _ op); [reflexivity | reflexivity | lia | exact Hh | exact Hc]]
                          | solve [eapply (pre_int63_g2 _ _ _ op); [reflexivity | reflexivity | lia | exact Hh | exact Hc]]
                          | solve [eapply (pre_int63_g3 _ _ _ op); [reflexivity | reflexivity | lia | exact Hh | exact Hc]] ]
                | None =>
                lazymatch op with
                | SUBSTINSTANCE =>
                    destruct (safe_step_u _ _ _ _ _ _ _ _ _ _ Hs Hpc Hl) as [? Hh];
                    rw -?E1; solve [eapply handler_u_pre; exact Hh]
                | _ =>
                destruct (safe_step_pi _ _ _ _ _ _ _ _ _ _ op Hs Hpc Hl ltac:(discriminate)
                            ltac:(reflexivity) ltac:(reflexivity) ltac:(discriminate)) as [? [Hh Hc]];
                first
                  [ (* the handlers with cases in handler_z *)
                    lazymatch op with
                    | MAKESWITCHBLOCK => solve [eapply pre_MAKESWITCHBLOCK_co; [exact Hpc | exact Hh | exact Hc]]
                    | PROJ => solve [eapply pre_PROJ_co; [exact Hpc | exact Hh | exact Hc]]
                    | SETFIELD => solve [eapply pre_SETFIELD_co; exact Hh]
                    | CLOSURECOFIX =>
                        solve [eapply pre_CLOSURECOFIX_pi;
                               [exact Hs | exact Hpc | exact Hl | exact Hh | exact Hc]]
                    end
                  | let Hcz := fresh "Hcz" in
                    destruct Hc as [Hc Hcz];
                    destruct Hh as [[[Hh | Hh] | Hh] | Hh];
                    first [ vm_pre_solve op Hh Hc | vm_absurd Hh
                          | lazymatch op with
                            | BRANCH =>
                                (* the target of the jump: the pc of a reachable state *)
                                let Hn := fresh "Hn" in
                                have Hn := safe_next_pc_pi _ _ _ _ _ _ _ _ _ _ BRANCH _ Hs Hpc Hl
                                             (or_introl (or_introl (or_intror Hh)));
                                solve [eapply pre_BRANCH; [exact Hh | exact (proj1 Hn) | exact (proj2 Hn)]]
                            end ] ]
                end
                end
                end
            end
          | (* pc in the bytecode *)
            have [? ?] := safe_pc_pi _ _ _ _ _ _ _ _ _ _ Hs; lia
          | (* capacity, after unfolding *)
            have := safe_cap_pi _ _ _ _ _ _ _ _ _ _ Hs; rw ?/stack_free; lia ]
    end
  end.

Ltac vm_loop_pre_pi :=
  vm_prog_eq;
  match goal with
  | Hs : vm_safe_pi ?prog ?acc ?gdp ?cap ?σ0, Hr : reach_pi ?prog ?acc ?gdp ?cap ?σ0 (St ?pc ?stk ?a ?e ?x ?h) ?m |- ?G =>
    lazymatch G with
    | rtc _ _ _ => fail
    | reach_pi _ _ _ _ _ _ _ => fail
    | final _ _ _ => fail
    | vm_unreachable =>
        (* the default case: [n] is none of the loop's numbers *)
        exfalso;
        match goal with
        | Hl : prog !! Z.to_nat pc = Some ?n |- _ =>
            apply: (safe_default_pi' _ _ _ _ _ _ _ _ _ _ n (safe_here_of_pi _ _ _ _ _ _ _ Hs Hr) Hl); [simpl; lia|];
            first
              [ apply: not_loop_number_pi_big; unfold loop_max_pi; lia
              | let hi := lazymatch goal with
                          | H : context [n ≤ ?hi] |- _ => hi | _ => constr:(loop_max_pi) end in
                let lo := lazymatch goal with
                          | H : context [?lo < n] |- _ => lo | _ => constr:(-1) end in
                apply: (not_loop_number_pi n lo hi); [lia | unfold loop_max_pi; lia |];
                vm_compute filter;
                repeat (apply (proj2 (not_elem_of_cons _ _ _)); split; [assumption|]);
                apply not_elem_of_nil ]
        end
    | _ => let Hsh := fresh "Hsh" in have Hsh := safe_here_of_pi _ _ _ _ _ _ _ Hs Hr; vm_loop_pre_core
    end
  end.

(** [0 ≤ pc] for the current state. *)
Ltac vm_pc_nonneg_pi :=
  match goal with
  | Hs : vm_safe_pi _ _ _ _ _, Hr : reach_pi _ _ _ _ _ _ _ |- _ =>
      have [? _] := safe_pc_pi _ _ _ _ _ _ _ _ _ _ (safe_here_of_pi _ _ _ _ _ _ _ Hs Hr); simpl; lia
  end.

(** The capacity after a case, as [LoopCofix.vm_bump], and after a check. *)
Ltac vm_bump_pi :=
  first [ rw /op_size /check_bump /stack_threshold /=; rw ?Nat.ltb_irrefl;
          rw ?length_app ?length_cons ?length_drop ?length_take ?length_map /=; lia
        | eapply bump_ensure;
            [ vm_pc_nonneg_pi
            | (* the operand, read at an equal position *)
              match goal with H : ?l !! ?i = Some _ |- ?l !! ?j = Some _ =>
                let E := fresh "E" in assert (E : j = i) by lia; rw E; exact H end
            | rw /stack_threshold; lia | simpl; lia ]
        | eapply bump_force; [first [by left | by right] | eassumption | eassumption]
        | eapply bump_int63; [first [left; by eexists | right; by eexists] | eassumption | eassumption] ].

(** The loop invariant after a case. *)
Ltac vm_reach_step_pi :=
  match goal with
  | H : handler _ ?op _ _ |- _ =>
      eapply (reach_step_pi _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; left; left; left; exact H | vm_bump_pi | vm_stack_max ]
  | H : handler_x _ ?op _ _ |- _ =>
      eapply (reach_step_pi _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; left; left; right; exact H | vm_bump_pi | vm_stack_max ]
  | H : handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step_pi _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; left; right; exact H | vm_bump_pi | vm_stack_max ]
  | H : ∀ _ : Z, handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step_pi _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; left; right; exact (H _) | vm_bump_pi | vm_stack_max ]
  | H : ∀ _ : Z, handler_z _ _ _ ?op _ _ |- _ =>
      eapply (reach_step_pi _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; right; exact (H _) | vm_bump_pi | vm_stack_max ]
  | H : handler_z _ _ _ ?op _ _ |- _ =>
      (* CLOSURECOFIX: collections, the step, collections *)
      eapply (reach_co_run_pi _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption
        | eexists _, _; split; [eassumption | split; [right; exact H | eassumption]]
        | vm_bump_pi | vm_stack_max ]
  | H : co_run _ _ _ ?op _ _ |- _ =>
      eapply (reach_co_run_pi _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption | exact H | vm_bump_pi | vm_stack_max ]
  | H : handler_u _ _ ?op _ _ |- _ =>
      eapply (reach_step_pi _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | right; right; exact H | vm_bump_pi | vm_stack_max ]
  | H : ∀ _ : Z, i_run _ _ _ ?op _ _ |- _ =>
      (* a check: its step, then the collections of its stack check *)
      eapply (reach_i_run _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption | exact (H _) | vm_bump_pi | vm_stack_max ]
  | H : ∀ _ : Z, i_run_g _ _ _ ?op _ _ |- _ =>
      (* one of the ten other operations: collections, its step, collections *)
      eapply (reach_i_run_g _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg_pi | eassumption | exact (H _) | vm_bump_pi | vm_stack_max ]
  end.

Ltac vm_loop_post_pi :=
  vm_prog_eq;
  first [ congruence | vm_stack_refl
        | (* STOP: the state before the fetch is final *)
          match goal with
          | |- final _ _ _ => split; [apply: operand_lookup; [vm_pc_nonneg_pi|eassumption] | done]
          end
        | (* the loop's postcondition, from its invariant *)
          match goal with
          | |- rtc (vm_step_pi _ _ _) _ _ => eapply reach_pi_rtc; eassumption
          end
        | (* the loop's invariant, initially *)
          match goal with
          | |- reach_pi _ _ _ _ ?σ ?σ _ => apply: reach_pi_refl; vm_stack_max
          end
        | simpl in *;
          first [ done | lia
                | eapply reach_collect_pi;
                    [vm_reach_step_pi
                    | first [ eassumption
                            | (* the roots, up to the association of [++] *)
                              eapply collect_sub; [eassumption | set_solver] ] ]
                | vm_reach_step_pi ] ].

(** The precondition of the [default] case is solved before the generic
    solvers (which are slow on it) see it. *)
Ltac sidecond_hook ::=
  try (lazymatch goal with |- vm_unreachable => solve [first [vm_loop_pre_pi | vm_loop_pre]] end).
