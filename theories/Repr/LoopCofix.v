(** * The dispatch loop of the verified interpreter on the machine with
    cofixpoints

    [Loop.vm_safe_full] is the hypothesis of the loop on the runs of the
    full machine [vm_step_full], whose handlers are those of
    [handler_full]. The verified loop ([rocq_interprete_slice],
    c/src/vm_loop.c) also dispatches CLOSURECOFIX, SETFIELD and the
    cofixpoint cases of MAKESWITCHBLOCK and PROJ: its hypothesis is
    [vm_safe_co], on the runs of the machine with cofixpoints
    ([vm_step_co], ModelCofix.v). It differs from [vm_safe_full] on three
    points, which follow rocq_interp.c:

    - the opcodes are those of [loop_ops_co];
    - CLOSURECOFIX pushes [accu], the type vector and one accumulator for
      each cofixpoint before it pops its free variables
      (rocq_interp.c:916-972): [nfuncs + 2] more words are free before it
      (vmbytegen.ml counts them: [set_max_stack_size cenv
      (sz + fv.size + ndef + 2)]);
    - a step that forces a cofixpoint (MAKESWITCHBLOCK or PROJ that makes
      the stack grow) pushes a frame of three words, within the six free
      words, then checks the stack ([CHECK_STACK(nargs + 1)],
      rocq_interp.c:1164, 1293) before it pushes the arguments and the
      accumulator: as for RESTART, the six free words are not required of
      the state after the handler (the check of APPLY that ends the
      handler, [goto check_stack], gives them: [check_bump]). The body of
      a cofixpoint, which the step enters, was compiled with four more
      stack words than its arity ([set_max_stack_size env_body
      (arity + 4)], vmbytegen.ml:692).

    The file also has the run of the loop ([reach]: the ghost capacity of
    [cap_step_co]), the lemmas that extend it by a handler step or a
    collection, the preconditions of the handlers with cofixpoint cases,
    and the tactics of the side conditions of the dispatch functions
    ([rc::tactics] of vm_loop.c). *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Capacity.
From VMC.Repr Require Import Model ModelExt ModelExt2 ModelSlice ModelClosure ModelY ModelFix ModelCofix
  Types Rules Loop.
Local Open Scope Z_scope.

(** The opcodes of the machine with cofixpoints. *)
Definition loop_ops_co : list opcode := loop_ops ++ [CLOSURECOFIX; SETFIELD].

(** [σ'] is reached from [σ] by forcing a cofixpoint. *)
Definition forces (op : opcode) (σ σ' : state) : Prop :=
  (op = MAKESWITCHBLOCK ∨ op = PROJ) ∧ (length σ.(st_stack) < length σ'.(st_stack))%nat.

Definition vm_safe_co_def (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : Prop :=
  ∀ σ c, rtc (cap_step_co prog acc gdp) (σ0, cap) (σ, c) → Z.of_nat c < stack_max →
    (length σ.(st_stack) + 6 ≤ c)%nat ∧
    (final prog σ σ.(st_accu) ∨
     ∃ op σ', op ∈ loop_ops_co ∧ operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
              handler_co prog acc gdp op (fetched σ) σ' ∧ c_ok_co prog op (fetched σ) ∧
              (op = CLOSURECOFIX → ∀ nf, operand prog (σ.(st_pc) + 1) = Some nf →
                 (length σ.(st_stack) + (Z.to_nat nf + 2) + 6 ≤ c)%nat) ∧
              (op ≠ RESTART → ∀ σ'', handler_co prog acc gdp op (fetched σ) σ'' →
                 ¬ forces op σ σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat) ∧
              (∀ σ'', handler_co prog acc gdp op (fetched σ) σ'' →
                 0 ≤ σ''.(st_pc) ∧ (Z.to_nat σ''.(st_pc) < length prog)%nat)).
(* Sealed, so that the generic side-condition solvers do not explore it. *)
Definition vm_safe_co_aux : seal (@vm_safe_co_def). Proof. by eexists. Qed.
Definition vm_safe_co := vm_safe_co_aux.(unseal).
Lemma vm_safe_co_unseal : @vm_safe_co = @vm_safe_co_def.
Proof. exact: vm_safe_co_aux.(seal_eq). Qed.

Lemma not_forces op σ σ' : op ≠ MAKESWITCHBLOCK → op ≠ PROJ → ¬ forces op σ σ'.
Proof. by move=> H1 H2 [[E|E] _]. Qed.

(** [σ] is reached from [σ0], with initial capacity [cap0], with a ghost
    capacity at most [m] (the loop: the capacity [vl_cap L] of the current
    layout) and below [stack_max] (the stack array fits in memory: so does
    the ghost capacity, which the layout's bounds). *)
Definition reach (prog : list Z) (acc : Z) (gdp : iroots) (cap0 : nat) (σ0 σ : state) (m : nat) : Prop :=
  ∃ c, (c ≤ m)%nat ∧ Z.of_nat c < stack_max ∧ rtc (cap_step_co prog acc gdp) (σ0, cap0) (σ, c).

(** The hypothesis of the loop as an assertion, so that the dispatch
    functions find the initial state and the bytecode by unification. *)
Section run.
  Context `{!typeG Σ}.
  Definition vm_run (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : iProp Σ :=
    ⌜vm_safe_co prog acc gdp cap σ0⌝.

  (* A [fic_A] of its own, so that the search is not confused with the
     searches for other assertions (e.g. [heap_own]). *)
  Definition FindVmRun := {| fic_A := list Z * Z * iroots * nat * state;
                             fic_Prop '(p, a, g, c, s) := vm_run p a g c s; |}.
  Global Instance related_to_vm_run A (prog : A → list Z) acc gdp cap s :
    RelatedTo (λ x : A, vm_run (prog x) (acc x) (gdp x) (cap x) (s x)) := {| rt_fic := FindVmRun |}.
  Lemma find_in_context_vm_run T :
    find_in_context FindVmRun T :- pattern: prog acc gdp cap s, vm_run prog acc gdp cap s;
      return T (prog, acc, gdp, cap, s).
  Proof. iDestruct 1 as (prog acc gdp cap s) "[Hb HT]". iExists (prog, acc, gdp, cap, s). iFrame. Qed.
  Definition find_in_context_vm_run_inst := [instance find_in_context_vm_run with FICSyntactic].
  Global Existing Instance find_in_context_vm_run_inst | 1.
  Lemma subsume_vm_run A M p1 a1 g1 c1 s1 (p2 : A → list Z) a2 g2 c2 s2 T :
    (∃ x, ⌜p1 = p2 x⌝ ∗ ⌜a1 = a2 x⌝ ∗ ⌜g1 = g2 x⌝ ∗ ⌜c1 = c2 x⌝ ∗ ⌜s1 = s2 x⌝ ∗ T x)
    ⊢ subsume (vm_run p1 a1 g1 c1 s1) M (λ x, vm_run (p2 x) (a2 x) (g2 x) (c2 x) (s2 x)) T.
  Proof. iIntros "(% & -> & -> & -> & -> & -> & ?) ? !>". iExists _. iFrame. Qed.
  Definition subsume_vm_run_inst := [instance subsume_vm_run].
  Global Existing Instance subsume_vm_run_inst.

  (* [alloc_global l] up to an equality of locations: the loop passes the
     atom table of its initial layout to the dispatch functions, which state
     it for their own layout (with the same atom table). *)
  Definition FindAllocGlobal := {| fic_A := loc; fic_Prop l := alloc_global l; |}.
  Global Instance related_to_alloc_global A (l : A → loc) :
    RelatedTo (λ x : A, alloc_global (l x)) := {| rt_fic := FindAllocGlobal |}.
  Lemma find_in_context_alloc_global T :
    find_in_context FindAllocGlobal T :- pattern: l, alloc_global l; return T l.
  Proof. iDestruct 1 as (l) "[Hb HT]". iExists l. iFrame. Qed.
  Definition find_in_context_alloc_global_inst := [instance find_in_context_alloc_global with FICSyntactic].
  Global Existing Instance find_in_context_alloc_global_inst | 1.
  Lemma subsume_alloc_global A M l1 (l2 : A → loc) T :
    (∃ x, ⌜l1 = l2 x⌝ ∗ T x) ⊢ subsume (alloc_global l1) M (λ x, alloc_global (l2 x)) T.
  Proof. iIntros "(% & -> & ?) ? !>". iExists _. iFrame. Qed.
  Definition subsume_alloc_global_inst := [instance subsume_alloc_global].
  Global Existing Instance subsume_alloc_global_inst.
End run.
Global Typeclasses Opaque vm_run.

(** The opcode numbers of [loop_ops_co]. *)
Definition loop_numbers : list Z := (λ o, Z.of_nat (opcode_number o)) <$> loop_ops_co.
Lemma loop_numbers_spec op : op ∈ loop_ops_co → Z.of_nat (opcode_number op) ∈ loop_numbers.
Proof. move=> H. rw /loop_numbers. exact: (list_elem_of_fmap_2 (λ o, Z.of_nat (opcode_number o))). Qed.
Lemma loop_numbers_eq :
  loop_numbers = ltac:(let l := eval vm_compute in loop_numbers in exact l).
Proof. by vm_compute. Qed.

(** The largest number of [loop_ops_co]. *)
Definition loop_max : Z := 83.
Lemma loop_numbers_range : Forall (λ m, 0 ≤ m ≤ loop_max) loop_numbers.
Proof. apply (bool_decide_unpack _). by vm_compute. Qed.

(** A number outside [loop_numbers]: below [lo] or above [hi], or none of
    the loop's numbers in between (a computed list). *)
Lemma not_loop_number n lo hi :
  lo < n ∨ n < 0 → n ≤ hi ∨ loop_max < n →
  n ∉ filter (λ m, lo < m ≤ hi) loop_numbers → n ∉ loop_numbers.
Proof.
  move=> Hlo Hhi Hf Hn. apply: Hf. apply/list_elem_of_filter. split; [|done].
  move: loop_numbers_range => /Forall_forall /(_ n Hn). rw /loop_max in Hhi *. lia.
Qed.

Lemma not_loop_number_big n : loop_max < n → n ∉ loop_numbers.
Proof.
  move=> Hn Hin. move: loop_numbers_range => /Forall_forall /(_ n Hin). lia.
Qed.


Section loop.
  Context (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  Lemma reach_refl : Z.of_nat cap < stack_max → reach prog acc gdp cap σ0 σ0 cap.
  Proof. move=> Hb. exists cap. split_and!; [lia|done|exact: rtc_refl]. Qed.

  Lemma reach_le σ m m' : reach prog acc gdp cap σ0 σ m → (m ≤ m')%nat → reach prog acc gdp cap σ0 σ m'.
  Proof. move=> [c [Hc [Hb Hr]]] Hm. exists c. split_and!; [lia|done|done]. Qed.

  (** The ghost run is a run of the machine with cofixpoints. *)
  Lemma cap_rtc (x y : state * nat) :
    rtc (cap_step_co prog acc gdp) x y → rtc (vm_step_co prog acc gdp) x.1 y.1.
  Proof.
    elim=> [z|z1 z2 z3 H12 _ IH]; first exact: rtc_refl.
    apply: rtc_l; last exact: IH.
    case: H12 => [σa σb op c2 Hop Hh|σa σb c2 Hgc]; [left; by exists op | by right].
  Qed.

  Lemma reach_rtc σ m : reach prog acc gdp cap σ0 σ m → rtc (vm_step_co prog acc gdp) σ0 σ.
  Proof. move=> [c [_ [_ Hr]]]. exact: (cap_rtc _ _ Hr). Qed.

  Lemma safe_cap pc stk a e x h m :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    (length stk + 6 ≤ m)%nat.
  Proof. rw vm_safe_co_unseal => Hs [c [Hc [Hb Hr]]]. case: (Hs _ _ Hr Hb) => /= ? _. lia. Qed.

  (** A reachable state has an opcode at [pc]. *)
  Lemma safe_pc pc stk a e x h m :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc ∧ (Z.to_nat pc < length prog)%nat.
  Proof.
    rw vm_safe_co_unseal => Hs [c [_ [Hb Hr]]]. have [n Hn] : ∃ n, operand prog pc = Some n.
    { case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [_ [/= Ho _]]]]]; eauto. }
    case: (operand_inv _ _ _ Hn) => ? Hl. split; [done|]. exact: lookup_lt_Some Hl.
  Qed.

  (** The opcode at [pc] is [op]: the handler of [op] can run. *)
  Lemma safe_step pc stk a e x h m op :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ STOP →
    ∃ σ', handler_co prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok_co prog op (St (pc + 1) stk a e x h).
  Proof.
    rw vm_safe_co_unseal => Hs [c [_ [Hb Hr]]] Hpc Hop Hne. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [_ [/= Ho [Hh [Hc _]]]]]]].
    - rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq. exfalso. apply: Hne. exact: opcode_number_inj.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. rw (opcode_number_inj _ _ Heq). by exists σ'.
  Qed.

  (** The opcode at [pc] is not one of the loop: unreachable. *)
  Lemma safe_default pc stk a e x h m n :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some n →
    n ≠ Z.of_nat (opcode_number STOP) →
    (∀ op, op ∈ loop_ops_co → n ≠ Z.of_nat (opcode_number op)) → False.
  Proof.
    rw vm_safe_co_unseal => Hs [c [_ [Hb Hr]]] Hpc Hn Hstop Hops. have Hn' := operand_lookup prog _ _ Hpc Hn.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [Hin [/= Ho _]]]]].
    - rw Hn' in Hf. case: Hf => ?. by apply: Hstop.
    - rw Hn' in Ho. case: Ho => ?. by apply: (Hops op').
  Qed.

  Lemma safe_default' pc stk a e x h m n :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    prog !! Z.to_nat pc = Some n → n ≠ Z.of_nat (opcode_number STOP) → n ∉ loop_numbers → False.
  Proof.
    move=> Hs Hr Hn Hstop Hl. have [Hpc _] := safe_pc _ _ _ _ _ _ _ Hs Hr.
    apply: (safe_default _ _ _ _ _ _ _ _ Hs Hr Hpc Hn Hstop) => op Hop Heq.
    apply: Hl. rw Heq. exact: loop_numbers_spec.
  Qed.

  (** Extending the run: collections, then a handler step. *)
  Definition with_pc (p : Z) (σ : state) : state :=
    St p σ.(st_stack) σ.(st_accu) σ.(st_env) σ.(st_extra) σ.(st_heap).

  Lemma gc_rtc_pc p σ1 σ2 c :
    rtc (gc_step_full gdp) σ1 σ2 → rtc (cap_step_co prog acc gdp) (with_pc p σ1, c) (with_pc p σ2, c).
  Proof.
    elim=> [σ|σa σb σc [Hc Heq] _ IH]; [done|].
    apply: rtc_l; [|exact: IH]. apply: capco_gc. split; [exact Hc|].
    rw Heq. by case: σa {Hc Heq IH}.
  Qed.

  (** The size operand of the handler of [op] at [pc]. *)
  Definition op_size (pc : Z) : Z := default 0 (operand prog (pc + 1)).

  Lemma reach_step pc stk a e x h h1 op σ' m m' :
    reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    rtc (gc_step_full gdp) (St (pc + 1) stk a e x h) (St (pc + 1) stk a e x h1) →
    handler_co prog acc gdp op (St (pc + 1) stk a e x h1) σ' →
    (check_bump op (op_size pc) (length stk) (length σ'.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach prog acc gdp cap σ0 σ' m'.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hpc Hop Hgc Hh Hm Hm'. have Hop' := operand_lookup prog _ _ Hpc Hop.
    exists (check_bump op (op_size pc) (length stk) (length σ'.(st_stack)) c).
    have Hle := check_bump_mono op (op_size pc) (length stk) (length σ'.(st_stack)) _ _ Hc.
    split; first lia. split; first lia.
    apply: rtc_trans; [exact: Hr|].
    apply: rtc_trans; [exact: (gc_rtc_pc pc _ _ c Hgc)|].
    apply: rtc_once. exact: (capco_handler _ _ _ (St pc stk a e x h1) σ' op c Hop' Hh).
  Qed.

  (** Roots given in another order or with repetitions. *)
  Lemma collect_sub ws ws' h h' :
    collect ws h h' → (∀ w, w ∈ ws' → w ∈ ws) → collect ws' h h'.
  Proof.
    move=> [R [HR [Hc ->]]] Hsub. exists R. split_and! => //. move=> w b Hw. apply: HR. by apply: Hsub.
  Qed.

  (** A collection after the step (the signal check of [check_stack]). *)
  Lemma reach_collect pc stk a e x h h2 m :
    reach prog acc gdp cap σ0 (St pc stk a e x h) m → collect (a :: e :: stk ++ ir_list gdp) h h2 →
    reach prog acc gdp cap σ0 (St pc stk a e x h2) m.
  Proof. move=> [c [Hc [Hb Hr]]] Hcl. exists c. split_and! => //. apply: rtc_r; [exact: Hr|]. apply: capco_gc. by split. Qed.

  (** The state after a handler step (other than RESTART's) leaves six free
      stack words (the capacity precondition of the handlers that push a
      number of words read from the bytecode or the heap). *)
  Lemma safe_next pc stk a e x h m op σ' :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ RESTART →
    handler_co prog acc gdp op (St (pc + 1) stk a e x h) σ' →
    ¬ forces op (St pc stk a e x h) σ' → (length σ'.(st_stack) + 6 ≤ m)%nat.
  Proof.
    rw vm_safe_co_unseal => Hs [c [Hc [Hb Hr]]] Hpc Hop Hne Hh Hf'. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [_ [Hn _]]]]]]]]].
    - exfalso. move: Hh. rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq.
      have -> : op = STOP by apply: opcode_number_inj; exact Heq.
      destruct 1 as [[[H | H] | H] | H]; inversion H; subst;
        repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      have := Hn Hne _ Hh Hf'. lia.
  Qed.

  (** ... and its [pc] is in the bytecode (BRANCH). *)
  Lemma safe_next_pc pc stk a e x h m op σ' :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    handler_co prog acc gdp op (St (pc + 1) stk a e x h) σ' →
    0 ≤ σ'.(st_pc) ∧ (Z.to_nat σ'.(st_pc) < length prog)%nat.
  Proof.
    rw vm_safe_co_unseal => Hs [c [Hc [Hb Hr]]] Hpc Hop Hh. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [_ [_ Hn]]]]]]]]].
    - exfalso. move: Hh. rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq.
      have -> : op = STOP by apply: opcode_number_inj; exact Heq.
      destruct 1 as [[[H | H] | H] | H]; inversion H; subst;
        repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      exact: Hn Hh.
  Qed.

  (** The handler step of [op] from a reachable state, as [handler_x]. *)
  Lemma safe_step_x pc stk a e x h m op :
    op = PUSHFIELDS ∨ op = PUSHACCMANY →
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    ∃ σ', handler_x prog op (St (pc + 1) stk a e x h) σ' ∧ (length σ'.(st_stack) + 6 ≤ m)%nat.
  Proof.
    move=> Hin Hs Hr Hpc Hop. have Hne : op ≠ STOP by case: Hin => ->.
    have Hnr : op ≠ RESTART by case: Hin => ->.
    case: (safe_step _ _ _ _ _ _ _ op Hs Hr Hpc Hop Hne) => σ' [Hh _].
    have Hc := safe_next _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hop Hnr Hh (not_forces op _ _ ltac:(by case: Hin => ->) ltac:(by case: Hin => ->)).
    destruct Hh as [[[Hh | Hh] | Hh] | Hh]; [exfalso|by exists σ'|exfalso|exfalso];
    case: Hin => ?; subst; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  Qed.

  (** The handler step of [op] from a reachable state, as [handler_y], with
      [c_ok], the capacity after the step, and the [pc] after the step in
      the bytecode. *)
  Lemma safe_step_y pc stk a e x h m op :
    op ∈ [BRANCH; PUSHENVACCMANY; ENSURESTACKCAPACITY; GETGLOBAL; PUSHGETGLOBAL] →
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    ∃ σ', handler_y prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok prog op (St (pc + 1) stk a e x h) ∧
      (length σ'.(st_stack) + 6 ≤ m)%nat ∧ 0 ≤ σ'.(st_pc) ∧ (Z.to_nat σ'.(st_pc) < length prog)%nat.
  Proof.
    move=> Hin Hs Hr Hpc Hop. have Hne : op ≠ STOP by move=> ?; subst; mem_inv Hin.
    have Hnr : op ≠ RESTART by move=> ?; subst; mem_inv Hin.
    case: (safe_step _ _ _ _ _ _ _ op Hs Hr Hpc Hop Hne) => σ' [Hh Hc].
    have Hcap := safe_next _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hop Hnr Hh
      (not_forces op _ _ ltac:(by move=> ?; subst; mem_inv Hin) ltac:(by move=> ?; subst; mem_inv Hin)).
    have Hpc' := safe_next_pc _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hop Hh.
    destruct Hh as [[[Hh | Hh] | Hh] | Hh]; [exfalso|exfalso|(exists σ'; split; [done|split; [exact: (proj1 Hc)|done]])|exfalso];
    mem_inv Hin; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  Qed.

  (** The capacity preconditions of PUSHFIELDS, PUSHACCMANY and
      PUSHENVACCMANY (c/src/vm_ext.h), for the state before the fetch. *)
  Lemma safe_cap_PUSHFIELDS pc stk a e x h m :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number PUSHFIELDS)) →
    (length (take (Z.to_nat (prog !!! Z.to_nat (pc + 1))) (env_fields h a) ++ stk) + 3 ≤ m)%nat.
  Proof.
    move=> Hs Hr Hpc Hop.
    case: (safe_step_x _ _ _ _ _ _ _ PUSHFIELDS ltac:(by left) Hs Hr Hpc Hop) => σ' [Hh Hc].
    have {}Hc : (length σ'.(st_stack) + 3 ≤ m)%nat by lia.
    inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    match goal with H : operand _ _ = Some _ |- _ => case: (operand_inv _ _ _ H) => _ Hn end.
    rw (list_lookup_total_correct _ _ _ Hn) /env_fields /=.
    match goal with H : h !! _ = Some _ |- _ => rw H end. exact Hc.
  Qed.

  Lemma safe_cap_PUSHACCMANY pc stk a e x h m :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number PUSHACCMANY)) →
    (length (pushaccmany_stk (prog !!! Z.to_nat (pc + 1)) (prog !!! Z.to_nat (pc + 1 + 1)) a stk) + 3 ≤ m)%nat.
  Proof.
    move=> Hs Hr Hpc Hop.
    case: (safe_step_x _ _ _ _ _ _ _ PUSHACCMANY ltac:(by right) Hs Hr Hpc Hop) => σ' [Hh Hc].
    have {}Hc : (length σ'.(st_stack) + 3 ≤ m)%nat by lia.
    inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    do 2 match goal with H : operand _ _ = Some _ |- _ =>
      case: (operand_inv _ _ _ H) => _ ?; clear H end.
    repeat match goal with H : prog !! ?i = Some _ |- context [prog !!! ?i] =>
      rw (list_lookup_total_correct _ _ _ H) end.
    exact Hc.
  Qed.

  Lemma safe_cap_PUSHENVACCMANY pc stk a e x h m :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number PUSHENVACCMANY)) →
    (length stk + Z.to_nat (prog !!! Z.to_nat (pc + 1 + 1)) + 6 ≤ m)%nat.
  Proof.
    move=> Hs Hr Hpc Hop.
    case: (safe_step_y _ _ _ _ _ _ _ PUSHENVACCMANY ltac:(by apply list_elem_of_further; left) Hs Hr Hpc Hop)
      => σ' [Hh [_ [Hc _]]].
    inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
    do 2 match goal with H : operand _ _ = Some _ |- _ =>
      case: (operand_inv _ _ _ H) => _ ?; clear H end;
    repeat match goal with H : prog !! ?i = Some _ |- context [prog !!! ?i] =>
      rw (list_lookup_total_correct _ _ _ H) end;
    move: Hc => /=; rw length_app length_take length_drop /=; lia.
  Qed.

  (** The capacity after ENSURESTACKCAPACITY. *)
  Lemma bump_ensure pc sz n n' m m' :
    0 ≤ pc + 1 → prog !! Z.to_nat (pc + 1) = Some sz →
    (n + Z.to_nat sz + stack_threshold ≤ m')%nat → (m ≤ m')%nat →
    (check_bump ENSURESTACKCAPACITY (op_size pc) n n' m ≤ m')%nat.
  Proof. move=> Hp Hs H1 H2. rw /op_size (operand_lookup prog _ _ Hp Hs) /=. lia. Qed.

  (** Collections keep everything but the heap. *)
  Lemma gc_rtc_eq σ σ' : rtc (gc_step_full gdp) σ σ' → σ' = with_heap σ σ'.(st_heap).
  Proof.
    elim=> [σa|σa σb σc [_ Eb] _ ->]; first by case: σa.
    rw Eb. by case: σa {Eb}.
  Qed.

  Lemma reach_gc σ σ' m : reach prog acc gdp cap σ0 σ m → rtc (gc_step_full gdp) σ σ' →
    reach prog acc gdp cap σ0 σ' m.
  Proof.
    move=> [c [Hc [Hb Hr]]] Hg. exists c. split_and! => //.
    apply: rtc_trans; [exact: Hr|]. elim: Hg {Hr} => [σa|σa σb σc Hab _ IH]; first exact: rtc_refl.
    apply: rtc_l; [|exact: IH]. exact: capco_gc.
  Qed.

  (** A handler of the machine with cofixpoints, between collections
      ([co_run], ModelCofix.v: MAKESWITCHBLOCK, PROJ). *)
  Lemma reach_co_run pc stk a e x h op σ2 m m' :
    reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    co_run prog acc gdp op (St (pc + 1) stk a e x h) σ2 →
    (check_bump op (op_size pc) (length stk) (length σ2.(st_stack)) m ≤ m')%nat →
    Z.of_nat m' < stack_max →
    reach prog acc gdp cap σ0 σ2 m'.
  Proof.
    move=> Hr Hpc Hop [σa [σb [Ha [Hh Hb]]]] Hm Hm'.
    have Ea := gc_rtc_eq _ _ Ha. have Eb := gc_rtc_eq _ _ Hb.
    rw Ea /= in Ha Hh. have Es : σ2.(st_stack) = σb.(st_stack) by rw Eb; case: σb {Eb Hh Hb}.
    rw Es in Hm.
    have Hrb := reach_step _ _ _ _ _ _ _ _ _ _ _ Hr Hpc Hop Ha Hh Hm Hm'.
    exact: reach_gc Hrb Hb.
  Qed.

  (** The capacity after MAKESWITCHBLOCK and PROJ: unchanged, or the stack
      check after forcing a cofixpoint. *)
  Lemma bump_force pc op n n' m m' :
    op = MAKESWITCHBLOCK ∨ op = PROJ → (m ≤ m')%nat → ((n < n')%nat → (n' + 256 ≤ m')%nat) →
    (check_bump op (op_size pc) n n' m ≤ m')%nat.
  Proof.
    move=> Hop Hm Hn. case: Hop => ->; rw /check_bump /stack_threshold;
      case: Nat.ltb_spec => H; [have := Hn H; lia|lia|have := Hn H; lia|lia].
  Qed.

  (** The capacity precondition of CLOSURECOFIX (c/src/vm_cofix.h). *)
  Lemma safe_cap_CLOSURECOFIX pc stk a e x h m nf :
    vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CLOSURECOFIX)) →
    operand prog (pc + 1) = Some nf →
    (length stk + (Z.to_nat nf + 2) + 6 ≤ m)%nat.
  Proof.
    rw vm_safe_co_unseal => Hs [c [Hc [Hb Hr]]] Hpc Hop Hnf. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [Hn _]]]]]]]].
    - rw Hop' in Hf. by case: Hf.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq.
      have Eop := opcode_number_inj CLOSURECOFIX op' Heq. subst op'.
      have := Hn eq_refl _ Hnf. lia.
  Qed.
End loop.

(** ** Preconditions of the handlers with cofixpoint cases (the
    [requires] of their C specifications, vm_force.h, vm_cofix.h) *)
Ltac tag_absurd := unfold Atom_cofix_tag, Atom_cofixevaluated_tag, Closure_tag in *; lia.

Lemma pre_MAKESWITCHBLOCK_co prog acc gdp pc stk a e x h σ' :
  0 ≤ pc →
  handler_co prog acc gdp MAKESWITCHBLOCK (St (pc + 1) stk a e x h) σ' →
  c_ok_co prog MAKESWITCHBLOCK (St (pc + 1) stk a e x h) →
  ∃ bm tm fm bat t afs, a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧
    h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧
    (t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
       ∃ tofs sofs annot sz bg gbl an,
       0 ≤ pc + 1 ∧ prog !! Z.to_nat (pc + 1) = Some tofs ∧ prog !! Z.to_nat (pc + 1 + 1) = Some sofs ∧
       prog !! Z.to_nat (pc + 1 + 2) = Some annot ∧ prog !! Z.to_nat (pc + 1 + 3) = Some sz ∧
       0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧
       0 ≤ pc + 1 + tofs ≤ Z.of_nat (length prog) ∧ 0 ≤ pc + 1 + 1 + sofs ≤ Z.of_nat (length prog) ∧
       ir_gdata gdp = WPtr bg ∧ h !! bg = Some gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧
       (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧
          (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat)) ∧
    (t = Atom_cofix_tag →
       ∃ sofs f bf k bl c, 0 ≤ pc + 1 ∧ prog !! Z.to_nat (pc + 1 + 1) = Some sofs ∧
       0 ≤ pc + 1 + 1 + sofs ≤ Z.of_nat (length prog) ∧ tm = Closure_tag ∧ bm ≠ bat ∧
       afs !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧
       bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧
       0 ≤ x ≤ tagged_max) ∧
    (t = Atom_cofixevaluated_tag →
       ∃ sofs r, 0 ≤ pc + 1 ∧ prog !! Z.to_nat (pc + 1 + 1) = Some sofs ∧
       0 ≤ pc + 1 + 1 + sofs ≤ Z.of_nat (length prog) ∧ afs !! 1%nat = Some r).
Proof.
  move=> Hpc Hh [Hc [Hz1 Hz2]]. case: Hh => [ [ [Hh | Hh] | Hh] | Hh].
  - exfalso. inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  - exfalso. inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  - destruct (pre_MAKESWITCHBLOCK prog acc gdp _ _ _ _ _ _ _ Hh Hc)
      as (tofs & sofs & annot & sz & bm & tm & fm & bat & t & afs & bg & gbl & an &
          ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & Ea & Hbm & Hfm & Hbat & Ht & Ht1 & Ht2 & Hg & Hgb & Han & Hsz).
    exists bm, tm, fm, bat, t, afs. split_and!; try done; try lia.
    move=> _ _; exists tofs, sofs, annot, sz, bg, gbl, an; split_and!; (done || lia).
  - simpl in Hz1, Hz2. inversion Hh; subst.
    + (* forcing *)
      match goal with
      | Hs : operand _ _ = Some ?so, Hbm : h !! ?bm = Some (Block ?tm ?fm), Hfm : ?fm !! 2%nat = Some (WPtr ?ba),
        Hba : h !! ?ba = Some (Block Atom_cofix_tag ?fa), Hfa : ?fa !! 0%nat = Some ?f,
        Hcl : closure_code _ ?f = Some ?c |- _ =>
          rename Hs into Hso; rename Hbm into Hbm'; rename Hfm into Hfm'; rename Hba into Hba';
          rename Hfa into Hfa'; rename Hcl into Hcl'
      end.
      have [Hx [Htm Hlen]] := Hz2 _ _ _ _ _ eq_refl Hbm' Hfm' Hba'.
      have Hsb := Hz1 _ Hso. case: (operand_inv _ _ _ Hso) => _ Hl.
      case: (closure_code_inv _ _ _ Hcl') => bf [k [bl [Ef [Hk [Hbf Hc']]]]].
      have Hne : bm ≠ ba.
      { move=> E. subst ba. rw Hbm' in Hba'. case: Hba' => Et _. tag_absurd. }
      exists bm, tm, fm, ba, Atom_cofix_tag, fa. split_and!; try done; try tag_absurd.
      all: first [ (move=> E; exfalso; exact: (E eq_refl))
                 | (move=> E; exfalso; move: E; tag_absurd)
                 | (move=> _; exists sofs, f, bf, k, bl, c; split_and!; (done || lia)) ].
    + (* evaluated *)
      match goal with
      | Hs : operand _ _ = Some ?so, Hbm : h !! ?bm = Some (Block ?tm ?fm), Hfm : ?fm !! 2%nat = Some (WPtr ?ba),
        Hba : h !! ?ba = Some (Block Atom_cofixevaluated_tag ?fa), Hfa : ?fa !! 1%nat = Some ?r |- _ =>
          rename Hs into Hso; rename Hbm into Hbm'; rename Hfm into Hfm'; rename Hba into Hba';
          rename Hfa into Hfa'
      end.
      have Hsb := Hz1 _ Hso. case: (operand_inv _ _ _ Hso) => _ Hl.
      exists bm, tm, fm, ba, Atom_cofixevaluated_tag, fa. split_and!; try done; try tag_absurd.
      all: first [ (move=> _ E; exfalso; exact: (E eq_refl))
                 | (move=> E; exfalso; move: E; tag_absurd)
                 | (move=> _; exists sofs, r; split_and!; (done || lia)) ].
Qed.

Lemma pre_PROJ_co prog acc gdp pc stk a e x h σ' :
  0 ≤ pc →
  handler_co prog acc gdp PROJ (St (pc + 1) stk a e x h) σ' →
  c_ok_co prog PROJ (St (pc + 1) stk a e x h) →
  ∃ n b tg fs, 0 ≤ pc + 1 ∧ prog !! Z.to_nat (pc + 1) = Some n ∧ 0 ≤ n ∧ a = WPtr b ∧
    h !! b = Some (Block tg fs) ∧ 0 ≤ tg < 256 ∧ proj_pre_co h b tg fs n (pc + 1) x.
Proof.
  move=> Hpc Hh [Hc [[n [Hn Hn0]] Hz2]]. case: Hh => [ [ [Hh | Hh] | Hh] | Hh].
  - exfalso. inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  - exfalso. inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  - destruct (pre_PROJ prog acc gdp _ _ _ _ _ _ _ Hh Hc) as (n' & b & tg & fs & ? & Hl & ? & Ea & Hb & Ht & HP1 & HP2).
    exists n', b, tg, fs. do 6 (split; first done). split; first done.
    move=> E. case: (HP2 E) => bat [t [afs [? [? [? [Hc1 Hc2]]]]]].
    exists bat, t, afs. do 3 (split; first done).
    split; move=> ?; contradiction.
  - simpl in Hz2. case: (operand_inv _ _ _ Hn) => _ Hl.
    inversion Hh; subst.
    + match goal with
      | Hbm : h !! ?bm = Some (Block Closure_tag ?fm), Hfm : ?fm !! 2%nat = Some (WPtr ?ba),
        Hba : h !! ?ba = Some (Block Atom_cofix_tag ?fa), Hfa : ?fa !! 0%nat = Some ?f,
        Hcl : closure_code _ ?f = Some ?c |- _ =>
          rename Hbm into Hbm'; rename Hfm into Hfm'; rename Hba into Hba'; rename Hfa into Hfa';
          rename Hcl into Hcl'
      end.
      have [Hx Hlen] := Hz2 _ _ _ _ eq_refl Hbm' Hfm' Hba'.
      case: (closure_code_inv _ _ _ Hcl') => bf [k [bl [Ef [Hk [Hbf Hc']]]]].
      have Hne : bm ≠ ba.
      { move=> E. subst ba. rw Hbm' in Hba'. case: Hba' => Et _. tag_absurd. }
      exists n, bm, Closure_tag, fm. do 6 (split; first (done || lia || (unfold Closure_tag; lia))).
      split; first (move=> E; exfalso; exact: (E eq_refl)).
      move=> _. exists ba, Atom_cofix_tag, fa. do 2 (split; first done).
      split; first (unfold Atom_cofix_tag; lia).
      split.
      * move=> _. exists f, bf, k, bl, c. split_and!; (done || lia).
      * move=> E. exfalso. move: E. tag_absurd.
    + match goal with
      | Hbm : h !! ?bm = Some (Block Closure_tag ?fm), Hfm : ?fm !! 2%nat = Some (WPtr ?ba),
        Hba : h !! ?ba = Some (Block Atom_cofixevaluated_tag ?fa), Hfa : ?fa !! 1%nat = Some ?r |- _ =>
          rename Hbm into Hbm'; rename Hfm into Hfm'; rename Hba into Hba'; rename Hfa into Hfa'
      end.
      exists n, bm, Closure_tag, fm. do 6 (split; first (done || lia || (unfold Closure_tag; lia))).
      split; first (move=> E; exfalso; exact: (E eq_refl)).
      move=> _. exists ba, Atom_cofixevaluated_tag, fa. do 2 (split; first done).
      split; first (unfold Atom_cofixevaluated_tag; lia).
      split.
      * move=> E. exfalso. move: E. tag_absurd.
      * move=> _. exists r. split; [lia|done].
Qed.

Lemma pre_SETFIELD_co prog acc gdp pc stk a e x h σ' :
  handler_co prog acc gdp SETFIELD (St pc stk a e x h) σ' →
  ∃ n b bl w rest, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
    a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat ∧ stk = w :: rest.
Proof.
  case=> [ [ [Hh | Hh] | Hh] | Hh]; inversion Hh; subst;
    repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  match goal with H : operand _ _ = Some _ |- _ => case: (operand_inv _ _ _ H) => ? ? end.
  do 5 eexists. split_and!; first [eassumption | reflexivity].
Qed.


(** The precondition of CLOSURECOFIX (c/src/vm_cofix.h), with its
    capacity ([vm_safe_co]'s condition on CLOSURECOFIX). *)
Lemma pre_CLOSURECOFIX_co prog acc gdp cap σ0 L pc stk a e x h σ' :
  vm_safe_co prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) (vl_cap L) →
  0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number CLOSURECOFIX)) →
  handler_co prog acc gdp CLOSURECOFIX (St (pc + 1) stk a e x h) σ' →
  c_ok_co prog CLOSURECOFIX (St (pc + 1) stk a e x h) →
  ∃ nf nv st, 0 ≤ pc + 1 ∧ prog !! Z.to_nat (pc + 1) = Some nf ∧ prog !! Z.to_nat (pc + 1 + 1) = Some nv ∧
    prog !! Z.to_nat (pc + 1 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf + nv + 3 < 2 ^ 31 ∧
    (Z.to_nat (pc + 1 + 3 + 2 * nf) ≤ length prog)%nat ∧
    (Z.to_nat nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧
    (Z.to_nat nf + 8 ≤ stack_free L stk)%nat ∧
    ∀ j, (j < Z.to_nat nf)%nat →
      0 ≤ lbl_at prog (pc + 1 + 3) j ≤ Z.of_nat (length prog) ∧
      0 ≤ lbl_at prog (pc + 1 + 3 + nf) j ≤ Z.of_nat (length prog).
Proof.
  move=> Hs Hr Hpc Hop Hh [_ Hz]. case: Hh => [ [ [Hh | Hh] | Hh] | Hh].
  1-3: exfalso; inversion Hh; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  inversion Hh; subst.
  match goal with
  | Hnf : operand _ (pc + 1) = Some ?nf, Hnv : operand _ (pc + 1 + 1) = Some ?nv,
    Hst : operand _ (pc + 1 + 2) = Some ?st |- _ =>
      have [Hb Hl] := Hz _ _ _ Hnf Hnv Hst;
      have Hcap := safe_cap_CLOSURECOFIX _ _ _ _ _ _ _ _ _ _ _ _ nf Hs Hr Hpc Hop Hnf;
      case: (operand_inv _ _ _ Hnf) => _ ?; case: (operand_inv _ _ _ Hnv) => _ ?;
      case: (operand_inv _ _ _ Hst) => _ ?;
      exists nf, nv, st
  end.
  rw /stack_free. split_and!; (done || lia || idtac).
Qed.

(** Preconditions of the handler called in a case: from [vm_safe_co]. The
    kind of side condition is read off its shape. *)
Ltac vm_loop_pre :=
  vm_prog_eq;
  match goal with
  | Hs : vm_safe_co ?prog ?acc ?gdp ?cap ?σ0, Hr : reach ?prog ?acc ?gdp ?cap ?σ0 (St ?pc ?stk ?a ?e ?x ?h) ?m |- ?G =>
    lazymatch G with
    | rtc _ _ _ => fail
    | reach _ _ _ _ _ _ _ => fail
    | final _ _ _ => fail
    | _ ≠ Z.of_nat (opcode_number _) =>
        (* not STOP (dispatch) *)
        simpl; lia
    | (_ ≤ stack_free _ _)%nat =>
        (* capacity *)
        have := safe_cap _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; rw /stack_free; lia
    | vm_unreachable =>
        (* the default case: [n] is none of the loop's numbers *)
        exfalso;
        match goal with
        | Hl : prog !! Z.to_nat pc = Some ?n |- _ =>
            apply: (safe_default' _ _ _ _ _ _ _ _ _ _ _ _ n Hs Hr Hl); [simpl; lia|];
            first
              [ apply: not_loop_number_big; rw /loop_max; lia
              | let hi := lazymatch goal with H : context [n ≤ ?hi] |- _ => hi end in
                let lo := lazymatch goal with
                          | H : context [?lo < n] |- _ => lo | _ => constr:(-1) end in
                apply: (not_loop_number n lo hi); [lia | lia |];
                vm_compute filter;
                repeat (apply (proj2 (not_elem_of_cons _ _ _)); split; [assumption|]);
                apply not_elem_of_nil ]
        end
    | context [vl_cap _] =>
        first
          [ (* capacity, after unfolding *)
            have := safe_cap _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; rw ?/stack_free; lia
          | (* the precondition of CLOSURECOFIX, which states its capacity *)
            match goal with
            | Hl : prog !! Z.to_nat pc = Some 47 |- _ =>
                let Hh := fresh "Hh" in let Hc := fresh "Hc" in let Hpc := fresh "Hpc" in
                destruct (safe_pc _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr) as [Hpc _];
                destruct (safe_step _ _ _ _ _ _ _ _ _ _ _ _ CLOSURECOFIX Hs Hr Hpc Hl ltac:(discriminate))
                  as [? [Hh Hc]];
                solve [eapply pre_CLOSURECOFIX_co; [exact Hs | exact Hr | exact Hpc | exact Hl | exact Hh | exact Hc]]
            end
          | (* capacity after the step (PUSHFIELDS, RESTART, PUSHACCMANY) *)
            match goal with
            | Hl : prog !! Z.to_nat pc = Some ?k |- _ =>
                let op := vm_loop_op k in
                let Hpc := fresh "Hpc" in
                destruct (safe_pc _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr) as [Hpc _];
                lazymatch op with
                | PUSHFIELDS => have := safe_cap_PUSHFIELDS _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl
                | PUSHACCMANY => have := safe_cap_PUSHACCMANY _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl
                | PUSHENVACCMANY => have := safe_cap_PUSHENVACCMANY _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl
                end;
                (* as the side-condition solvers normalize the goal *)
                rw ?length_app ?length_take ?length_drop ?length_cons => ?; lia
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
                destruct (safe_pc _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr) as [Hpc _];
                destruct (safe_step _ _ _ _ _ _ _ _ _ _ _ _ op Hs Hr Hpc Hl ltac:(discriminate)) as [? [Hh Hc]];
                first
                  [ (* the handlers with cases in handler_z *)
                    lazymatch op with
                    | MAKESWITCHBLOCK => solve [eapply pre_MAKESWITCHBLOCK_co; [exact Hpc | exact Hh | exact Hc]]
                    | PROJ => solve [eapply pre_PROJ_co; [exact Hpc | exact Hh | exact Hc]]
                    | SETFIELD => solve [eapply pre_SETFIELD_co; exact Hh]
                    | CLOSURECOFIX =>
                        solve [eapply pre_CLOSURECOFIX_co;
                               [exact Hs | exact Hr | exact Hpc | exact Hl | exact Hh | exact Hc]]
                    end
                  | let Hcz := fresh "Hcz" in
                    destruct Hc as [Hc Hcz];
                    destruct Hh as [[[Hh | Hh] | Hh] | Hh];
                    first [ vm_pre_solve op Hh Hc | vm_absurd Hh
                          | lazymatch op with
                            | BRANCH =>
                                (* the target of the jump: the pc of a reachable state *)
                                let Hn := fresh "Hn" in
                                have Hn := safe_next_pc _ _ _ _ _ _ _ _ _ _ _ _ BRANCH _ Hs Hr Hpc Hl
                                             (or_introl (or_intror Hh));
                                solve [eapply pre_BRANCH; [exact Hh | exact (proj1 Hn) | exact (proj2 Hn)]]
                            end ] ]
            end
          | (* pc in the bytecode *)
            have [? ?] := safe_pc _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; lia
          | (* capacity, after unfolding *)
            have := safe_cap _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; rw ?/stack_free; lia ]
    end
  end.

(** [0 ≤ pc] for the current state. *)
Ltac vm_pc_nonneg :=
  match goal with
  | Hs : vm_safe_co _ _ _ _ _, Hr : reach _ _ _ _ _ _ _ |- _ => have [? _] := safe_pc _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; simpl; lia
  end.

(** The capacity after a case: the stack checks (APPLY(n), APPTERM(n),
    RESTART, ENSURESTACKCAPACITY, MAKESWITCHBLOCK and PROJ forcing a
    cofixpoint) give it from their specifications, the other handlers
    keep it. *)
Ltac vm_bump :=
  first [ rw /op_size /check_bump /stack_threshold /=; rw ?Nat.ltb_irrefl;
          rw ?length_app ?length_cons ?length_drop ?length_take ?length_map /=; lia
        | eapply bump_ensure; [vm_pc_nonneg | eassumption | rw /stack_threshold; lia | simpl; lia]
        | eapply bump_force; [first [by left | by right] | eassumption | eassumption] ].

(** The bound on the capacity of the current layout: in [vm_mem]. *)
Ltac vm_stack_max := first [assumption | simpl; lia].

(** The loop invariant after a case. *)
Ltac vm_reach_step :=
  match goal with
  | H : handler _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; left; left; exact H | vm_bump | vm_stack_max ]
  | H : handler_x _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; left; right; exact H | vm_bump | vm_stack_max ]
  | H : handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; right; exact H | vm_bump | vm_stack_max ]
  | H : ∀ _ : Z, handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; right; exact (H _) | vm_bump | vm_stack_max ]
  | H : ∀ _ : Z, handler_z _ _ _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | right; exact (H _) | vm_bump | vm_stack_max ]
  | H : handler_z _ _ _ ?op _ _ |- _ =>
      (* CLOSURECOFIX: collections, the step, collections *)
      eapply (reach_co_run _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | eexists _, _; split; [eassumption | split; [right; exact H | eassumption]]
        | vm_bump | vm_stack_max ]
  | H : co_run _ _ _ ?op _ _ |- _ =>
      eapply (reach_co_run _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption | exact H | vm_bump | vm_stack_max ]
  end.

(** The step of the model, for the handlers whose specification states
    their effect and not a step of [handler] (one case per opcode). *)
Ltac vm_spec_step :=
  match goal with
  | Hr : reach _ _ _ _ _ (St ?pc ?stk ?a ?e ?x ?h) _, Hop : ?prog !! Z.to_nat ?pc = Some ?k |- _ =>
      lazymatch vm_loop_op k with
      | ACC =>
          match goal with
          | Hn : prog !! Z.to_nat (pc + 1) = Some ?n, H0 : 0 ≤ ?n, Hw : stk !! Z.to_nat ?n = Some ?w |- _ =>
              have ? := handler_acc prog (pc + 1) stk a e x h n w ltac:(vm_pc_nonneg) Hn H0 Hw
          end
      end
  end.

Ltac vm_loop_post :=
  vm_prog_eq;
  first [ congruence
        | (* STOP: the state before the fetch is final *)
          match goal with
          | |- final _ _ _ => split; [apply: operand_lookup; [vm_pc_nonneg|eassumption] | done]
          end
        | (* the loop's postcondition, from its invariant *)
          match goal with
          | |- rtc (vm_step_co _ _ _) _ _ => eapply reach_rtc; eassumption
          end
        | (* the loop's invariant, initially *)
          match goal with
          | |- reach _ _ _ _ ?σ ?σ _ => apply: reach_refl; vm_stack_max
          end
        | simpl in *; try vm_spec_step;
          first [ done | lia
                | eapply reach_collect;
                    [vm_reach_step
                    | first [ eassumption
                            | (* the roots, up to the association of [++] *)
                              eapply collect_sub; [eassumption | set_solver] ] ]
                | vm_reach_step ] ].

(** The precondition of the [default] case is solved before the generic
    solvers (which are slow on it) see it. *)
Ltac sidecond_hook ::=
  try (lazymatch goal with |- vm_unreachable => solve [vm_loop_pre] end).

(** ** The loop under [vm_safe_full]

    From a state of [vm_safe_full] (the hypothesis on the machine without
    cofixpoints, [Refine/Safe.v]), the machine with cofixpoints makes the
    same steps: the handlers of [handler_z] cannot run where those of
    [handler_full] do (CLOSURECOFIX and SETFIELD are not in [loop_ops];
    MAKESWITCHBLOCK and PROJ dispatch on the tag of the atom). So
    [vm_safe_full] gives [vm_safe_co], and the runs of the loop are runs
    of [vm_step_full]. *)
Ltac excl_tac :=
  simplify_eq;
  repeat match goal with
  | H : WPtr _ = WPtr _ |- _ => simplify_eq H
  | H1 : ?m !! ?k = Some _, H2 : ?m !! ?k = Some _ |- _ => rw H1 in H2; simplify_eq
  | H : word_tag _ (WPtr _) = Some _ |- _ => simpl in H
  | H : blk_tag <$> ?m !! ?b = Some _, H2 : ?m !! ?b = Some _ |- _ => rw H2 /= in H; simplify_eq
  end; simpl in *; try done.

Lemma hz_not_full prog acc gdp op σ σ1 σ2 :
  op ∈ loop_ops → handler_full prog acc gdp op σ σ1 → handler_z prog acc gdp op σ σ2 → False.
Proof.
  move=> Hin Hf Hz. inversion Hz; subst.
  1-2: by mem_inv Hin.
  all: case: Hf => [ [Hf | Hf] | Hf]; inversion Hf; subst;
    repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end; excl_tac.
Qed.

Lemma c_ok_z_full prog acc gdp op σ σ1 :
  op ∈ loop_ops → handler_full prog acc gdp op σ σ1 → c_ok prog op σ → c_ok_z prog op σ.
Proof.
  move=> Hin Hf Hc. destruct op; try exact I; try (by mem_inv Hin).
  all: case: Hf => [ [Hf | Hf] | Hf];
    try (exfalso; inversion Hf; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end; fail).
  all: inversion Hf; subst; repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end; rw /c_ok_z /=.
  all: first
    [ (* PROJ *)
      split; first (eexists; split; eassumption);
      move=> bm' fm' ba' fa' [<-] Hbm Hfm Hba; exfalso; excl_tac
    | (* MAKESWITCHBLOCK *)
      case: Hc => Hc1 _; split;
      [ move=> sofs' Hs';
        match goal with
        | H1 : operand _ _ = Some ?to, H2 : operand _ (_ + 1) = Some ?so, H4 : operand _ (_ + 3) = Some ?z |- _ =>
            rw H2 in Hs'; case: Hs' => <-; by have [? [? ?]] := Hc1 _ _ _ H1 H2 H4
        end
      | move=> bm' tm' fm' ba' fa' [<-] Hbm Hfm Hba; exfalso; excl_tac ] ].
Qed.

Section full.
  Context (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  Lemma cap_co_full y :
    vm_safe_full prog acc gdp cap σ0 → rtc (cap_step_co prog acc gdp) (σ0, cap) y →
    Z.of_nat y.2 < stack_max → rtc (cap_step prog acc gdp) (σ0, cap) y.
  Proof.
    rw vm_safe_full_unseal => Hs Hr0.
    move: y Hr0. apply: (rtc_ind_r (R := cap_step_co prog acc gdp)
      (λ y, Z.of_nat y.2 < stack_max → rtc (cap_step prog acc gdp) (σ0, cap) y)).
    { move=> _. exact: rtc_refl. }
    move=> [σ c] [σ' c'] Hr Hst IH Hb.
    have Hcc : (c ≤ c')%nat.
    { inversion Hst; subst; [exact: check_bump_ge|lia]. }
    have Hr' := IH ltac:(simpl in *; lia).
    apply: rtc_r; first exact: Hr'.
    inversion Hst as [σa σb op c0 Hop Hh|σa σb c0 Hgc]; subst; last exact: cap_gc.
    apply: cap_handler; first exact: Hop.
    case: (Hs _ _ Hr' ltac:(simpl in *; lia)) => _ [ [/= Hf _] | [op' [σ1 [Hin [/= Ho [Hh1 _]]]]]].
    - exfalso. rw Hop in Hf. case: Hf => /Nat2Z.inj Heq.
      have E : op = STOP by apply: opcode_number_inj; exact Heq.
      subst op. move: Hh => {Hop Hst Hr' Hr IH}. case=> [ [ [H | H] | H] | H]; inversion H; subst;
        repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - rw Hop in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      case: Hh => Hh; first exact: Hh.
      exfalso. exact: hz_not_full Hin Hh1 Hh.
  Qed.

  Lemma vm_safe_full_co : vm_safe_full prog acc gdp cap σ0 → vm_safe_co prog acc gdp cap σ0.
  Proof.
    move=> Hs. have Hs' := Hs. move: Hs'. rw vm_safe_full_unseal vm_safe_co_unseal => Hs' σ c Hr Hb.
    have Hr' := cap_co_full (σ, c) Hs Hr Hb.
    case: (Hs' _ _ Hr' Hb) => Hcap [Hf | [op [σ1 [Hin [Ho [Hh [Hc [Hn Hp]]]]]]]]; split=> //; first by left.
    right. exists op, σ1. have Hz := c_ok_z_full _ _ _ _ _ _ Hin Hh Hc.
    have Hfull : ∀ σ'', handler_co prog acc gdp op (fetched σ) σ'' → handler_full prog acc gdp op (fetched σ) σ''.
    { move=> σ'' [H|H] //. exfalso. exact: hz_not_full Hin Hh H. }
    split_and!.
    - rw /loop_ops_co. apply/elem_of_app. by left.
    - exact: Ho.
    - by left.
    - by split.
    - move=> E. subst op. by mem_inv Hin.
    - move=> Hne σ'' H _. exact: Hn Hne _ (Hfull _ H).
    - move=> σ'' H. exact: Hp _ (Hfull _ H).
  Qed.

  Lemma cap_rtc_full (x y : state * nat) :
    rtc (cap_step prog acc gdp) x y → rtc (vm_step_full prog acc gdp) x.1 y.1.
  Proof.
    elim=> [z|z1 z2 z3 H12 _ IH]; first exact: rtc_refl.
    apply: rtc_l; last exact: IH.
    case: H12 => [σa σb op c2 Hop Hh|σa σb c2 Hgc]; [left; by exists op | by right].
  Qed.

  (** The run of the loop is a run of the full machine. *)
  Lemma reach_full σ m :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 σ m → rtc (vm_step_full prog acc gdp) σ0 σ.
  Proof.
    move=> Hs [c [_ [Hb Hr]]]. exact: (cap_rtc_full _ _ (cap_co_full (σ, c) Hs Hr Hb)).
  Qed.
End full.
