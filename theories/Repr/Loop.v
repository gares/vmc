(** * The dispatch loop of the verified interpreter (c/src/vm_slice.c,
    [rocq_interprete_slice]): its hypothesis on the L3 run of the full
    machine ([vm_step_full], Model.v), the preconditions of the slice
    handlers derived from [Model.handler], and the lemmas that extend a run
    by one handler step or a collection. *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Capacity.
From VMC.Repr Require Import Model ModelExt ModelExt2 ModelSlice ModelClosure ModelY ModelFix Types Rules.
Local Open Scope Z_scope.

(** The state seen by a handler: [pc] past the opcode. *)
Definition fetched (σ : state) : state :=
  St (σ.(st_pc) + 1) σ.(st_stack) σ.(st_accu) σ.(st_env) σ.(st_extra) σ.(st_heap).

(** The opcodes dispatched by the loop to a C handler: those of [handler],
    [handler_x] and [handler_y]; the others go to the [default] case, which
    is unreachable by [vm_safe_full]. *)
Definition loop_ops : list opcode :=
  [ACC0; ACC1; ACC2; ACC3; ACC4; ACC5; ACC6; ACC7; ACC; PUSH;
   PUSHACC1; PUSHACC2; PUSHACC3; PUSHACC4; PUSHACC5; PUSHACC6; PUSHACC7; PUSHACC; PUSHACCMANY;
   POP; ENVACC0; ENVACC1; ENVACC2; ENVACC3; ENVACC;
   PUSHENVACC0; PUSHENVACC1; PUSHENVACC2; PUSHENVACC3; PUSHENVACC;
   PUSH_RETADDR; APPLY; APPLY1; APPLY2; APPLY3; APPLY4; APPTERM; APPTERM1; APPTERM2; APPTERM3;
   RETURN; RESTART; GRAB; CLOSURE; MAKEBLOCK; MAKEBLOCK1; MAKEBLOCK2; MAKEBLOCK3; MAKEBLOCK4;
   SWITCH; PUSHFIELDS; GETFIELD0; GETFIELD1; GETFIELD; PROJ; CONST0; CONST1; CONST2; CONST3;
   PUSHCONST0; PUSHCONST1; PUSHCONST2; PUSHCONST3; PUSHCONSTINT; CONSTINT; ACCUMULATE;
   MAKESWITCHBLOCK; MAKEACCU; BRANCH; PUSHENVACCMANY; ENSURESTACKCAPACITY; GETGLOBAL; PUSHGETGLOBAL;
   CLOSUREREC; GRABREC; OFFSETCLOSURE0; OFFSETCLOSURE1; OFFSETCLOSURE;
   PUSHOFFSETCLOSURE0; PUSHOFFSETCLOSURE1; PUSHOFFSETCLOSURE].

(** The run of the full machine with a ghost stack capacity
    (Machine/Capacity.v): a handler step of [op] from [σ] (at the opcode)
    raises the capacity [c] by [check_bump] (the stack checks after APPLY(n)
    and APPTERM(n), at the start of RESTART, and of ENSURESTACKCAPACITY,
    whose operand is at [pc + 1]); collections keep it. *)
Inductive cap_step (prog : list Z) (acc : Z) (gdp : iroots) : state * nat → state * nat → Prop :=
| cap_handler σ σ' op c :
    operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) →
    handler_full prog acc gdp op (fetched σ) σ' →
    cap_step prog acc gdp (σ, c)
      (σ', check_bump op (default 0 (operand prog (σ.(st_pc) + 1)))
             (length σ.(st_stack)) (length σ'.(st_stack)) c)
| cap_gc σ σ' c : gc_step_full gdp σ σ' → cap_step prog acc gdp (σ, c) (σ', c).

(** [σ] is reached from [σ0], with initial capacity [cap0], with a ghost
    capacity at most [m] (the loop: the capacity [vl_cap L] of the current
    layout) and below [stack_max] (the stack array fits in memory: so does
    the ghost capacity, which the layout's bounds). *)
Definition reach (prog : list Z) (acc : Z) (gdp : iroots) (cap0 : nat) (σ0 σ : state) (m : nat) : Prop :=
  ∃ c, (c ≤ m)%nat ∧ Z.of_nat c < stack_max ∧ rtc (cap_step prog acc gdp) (σ0, cap0) (σ, c).

(** Hypothesis of the loop on the run of the full machine from [σ0] with
    initial capacity [cap] (to be discharged by the layers above:
    [Refine/Safe.v], [vm_safe_full_of_l2]), with [acc] the static
    [accumulate] code and [gdp] the words [rocq_global_data] and
    [rocq_atom_tbl]: every reachable state leaves six free stack words
    below its ghost capacity (MAKESWITCHBLOCK
    pushes four words and its allocations use two more for [Setup_for_gc])
    and is either final or makes a handler step of the loop, within the
    conditions [c_ok] of the C code; the states after the handler (before
    the stack check of APPLY(n) and APPTERM(n)) leave six free words too,
    except after RESTART, whose check comes before its pushes, and their
    [pc] is in the bytecode. Only the
    runs whose ghost capacity stays below [stack_max] (Types.v) count: the
    C stack array has [vl_cap L] words, so the C cannot run the others (its
    [realloc_rocq_stack] raises [Out_of_memory] first). *)
Definition vm_safe_full_def (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : Prop :=
  ∀ σ c, rtc (cap_step prog acc gdp) (σ0, cap) (σ, c) → Z.of_nat c < stack_max →
    (length σ.(st_stack) + 6 ≤ c)%nat ∧
    (final prog σ σ.(st_accu) ∨
     ∃ op σ', op ∈ loop_ops ∧ operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
              handler_full prog acc gdp op (fetched σ) σ' ∧ c_ok prog op (fetched σ) ∧
              (op ≠ RESTART → ∀ σ'', handler_full prog acc gdp op (fetched σ) σ'' →
                 (length σ''.(st_stack) + 6 ≤ c)%nat) ∧
              (∀ σ'', handler_full prog acc gdp op (fetched σ) σ'' →
                 0 ≤ σ''.(st_pc) ∧ (Z.to_nat σ''.(st_pc) < length prog)%nat)).
(* Sealed, so that the generic side-condition solvers do not explore it. *)
Definition vm_safe_full_aux : seal (@vm_safe_full_def). Proof. by eexists. Qed.
Definition vm_safe_full := vm_safe_full_aux.(unseal).
Lemma vm_safe_full_unseal : @vm_safe_full = @vm_safe_full_def.
Proof. exact: vm_safe_full_aux.(seal_eq). Qed.

(** The hypothesis of the loop as an assertion, so that the dispatch
    functions find the initial state and the bytecode by unification. *)
Section run.
  Context `{!typeG Σ}.
  Definition vm_run (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : iProp Σ :=
    ⌜vm_safe_full prog acc gdp cap σ0⌝.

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


(** The opcode numbers of [loop_ops]. *)
Definition loop_numbers : list Z := (λ o, Z.of_nat (opcode_number o)) <$> loop_ops.
Lemma loop_numbers_spec op : op ∈ loop_ops → Z.of_nat (opcode_number op) ∈ loop_numbers.
Proof. move=> H. rw /loop_numbers. exact: (list_elem_of_fmap_2 (λ o, Z.of_nat (opcode_number o))). Qed.
Lemma loop_numbers_eq :
  loop_numbers = ltac:(let l := eval vm_compute in loop_numbers in exact l).
Proof. by vm_compute. Qed.

(** The largest number of [loop_ops]. *)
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

Lemma opcode_number_inj o1 o2 : opcode_number o1 = opcode_number o2 → o1 = o2.
Proof.
  move=> H. have := opcode_of_number_number o1. rw H opcode_of_number_number. by case.
Qed.

Section loop.
  Context (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state).

  Lemma reach_refl : Z.of_nat cap < stack_max → reach prog acc gdp cap σ0 σ0 cap.
  Proof. move=> Hb. exists cap. split_and!; [lia|done|exact: rtc_refl]. Qed.

  Lemma reach_le σ m m' : reach prog acc gdp cap σ0 σ m → (m ≤ m')%nat → reach prog acc gdp cap σ0 σ m'.
  Proof. move=> [c [Hc [Hb Hr]]] Hm. exists c. split_and!; [lia|done|done]. Qed.

  (** The ghost run is a run of the full machine. *)
  Lemma cap_rtc (x y : state * nat) :
    rtc (cap_step prog acc gdp) x y → rtc (vm_step_full prog acc gdp) x.1 y.1.
  Proof.
    elim=> [z|z1 z2 z3 H12 _ IH]; first exact: rtc_refl.
    apply: rtc_l; last exact: IH.
    case: H12 => [σa σb op c2 Hop Hh|σa σb c2 Hgc]; [left; by exists op | by right].
  Qed.

  Lemma reach_rtc σ m : reach prog acc gdp cap σ0 σ m → rtc (vm_step_full prog acc gdp) σ0 σ.
  Proof. move=> [c [_ [_ Hr]]]. exact: (cap_rtc _ _ Hr). Qed.

  Lemma safe_cap pc stk a e x h m :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    (length stk + 6 ≤ m)%nat.
  Proof. rw vm_safe_full_unseal => Hs [c [Hc [Hb Hr]]]. case: (Hs _ _ Hr Hb) => /= ? _. lia. Qed.

  (** A reachable state has an opcode at [pc]. *)
  Lemma safe_pc pc stk a e x h m :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc ∧ (Z.to_nat pc < length prog)%nat.
  Proof.
    rw vm_safe_full_unseal => Hs [c [_ [Hb Hr]]]. have [n Hn] : ∃ n, operand prog pc = Some n.
    { case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [_ [/= Ho _]]]]]; eauto. }
    case: (operand_inv _ _ _ Hn) => ? Hl. split; [done|]. exact: lookup_lt_Some Hl.
  Qed.

  (** The opcode at [pc] is [op]: the handler of [op] can run. *)
  Lemma safe_step pc stk a e x h m op :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ STOP →
    ∃ σ', handler_full prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok prog op (St (pc + 1) stk a e x h).
  Proof.
    rw vm_safe_full_unseal => Hs [c [_ [Hb Hr]]] Hpc Hop Hne. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [_ [/= Ho [Hh [Hc _]]]]]]].
    - rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq. exfalso. apply: Hne. exact: opcode_number_inj.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. rw (opcode_number_inj _ _ Heq). by exists σ'.
  Qed.

  (** The opcode at [pc] is not one of the loop: unreachable. *)
  Lemma safe_default pc stk a e x h m n :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some n →
    n ≠ Z.of_nat (opcode_number STOP) →
    (∀ op, op ∈ loop_ops → n ≠ Z.of_nat (opcode_number op)) → False.
  Proof.
    rw vm_safe_full_unseal => Hs [c [_ [Hb Hr]]] Hpc Hn Hstop Hops. have Hn' := operand_lookup prog _ _ Hpc Hn.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ' [Hin [/= Ho _]]]]].
    - rw Hn' in Hf. case: Hf => ?. by apply: Hstop.
    - rw Hn' in Ho. case: Ho => ?. by apply: (Hops op').
  Qed.

  Lemma safe_default' pc stk a e x h m n :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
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
    rtc (gc_step_full gdp) σ1 σ2 → rtc (cap_step prog acc gdp) (with_pc p σ1, c) (with_pc p σ2, c).
  Proof.
    elim=> [σ|σa σb σc [Hc Heq] _ IH]; [done|].
    apply: rtc_l; [|exact: IH]. apply: cap_gc. split; [exact Hc|].
    rw Heq. by case: σa {Hc Heq IH}.
  Qed.

  (** The size operand of the handler of [op] at [pc]. *)
  Definition op_size (pc : Z) : Z := default 0 (operand prog (pc + 1)).

  Lemma reach_step pc stk a e x h h1 op σ' m m' :
    reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    rtc (gc_step_full gdp) (St (pc + 1) stk a e x h) (St (pc + 1) stk a e x h1) →
    handler_full prog acc gdp op (St (pc + 1) stk a e x h1) σ' →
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
    apply: rtc_once. exact: (cap_handler _ _ _ (St pc stk a e x h1) σ' op c Hop' Hh).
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
  Proof. move=> [c [Hc [Hb Hr]]] Hcl. exists c. split_and! => //. apply: rtc_r; [exact: Hr|]. apply: cap_gc. by split. Qed.

  (** The state after a handler step (other than RESTART's) leaves six free
      stack words (the capacity precondition of the handlers that push a
      number of words read from the bytecode or the heap). *)
  Lemma safe_next pc stk a e x h m op σ' :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ RESTART →
    handler_full prog acc gdp op (St (pc + 1) stk a e x h) σ' → (length σ'.(st_stack) + 6 ≤ m)%nat.
  Proof.
    rw vm_safe_full_unseal => Hs [c [Hc [Hb Hr]]] Hpc Hop Hne Hh. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [Hn _]]]]]]]].
    - exfalso. move: Hh. rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq.
      have -> : op = STOP by apply: opcode_number_inj; exact Heq.
      destruct 1 as [[H | H] | H]; inversion H; subst;
        repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      have := Hn Hne _ Hh. lia.
  Qed.

  (** ... and its [pc] is in the bytecode (BRANCH). *)
  Lemma safe_next_pc pc stk a e x h m op σ' :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    handler_full prog acc gdp op (St (pc + 1) stk a e x h) σ' →
    0 ≤ σ'.(st_pc) ∧ (Z.to_nat σ'.(st_pc) < length prog)%nat.
  Proof.
    rw vm_safe_full_unseal => Hs [c [Hc [Hb Hr]]] Hpc Hop Hh. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ _ Hr Hb) => _ [[/= Hf _] |[op' [σ1 [_ [/= Ho [_ [_ [_ Hn]]]]]]]].
    - exfalso. move: Hh. rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq.
      have -> : op = STOP by apply: opcode_number_inj; exact Heq.
      destruct 1 as [[H | H] | H]; inversion H; subst;
        repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. have Eop := opcode_number_inj _ _ Heq. subst op'.
      exact: Hn Hh.
  Qed.

  (** The handler step of [op] from a reachable state, as [handler_x]. *)
  Lemma safe_step_x pc stk a e x h m op :
    op = PUSHFIELDS ∨ op = PUSHACCMANY →
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    ∃ σ', handler_x prog op (St (pc + 1) stk a e x h) σ' ∧ (length σ'.(st_stack) + 6 ≤ m)%nat.
  Proof.
    move=> Hin Hs Hr Hpc Hop. have Hne : op ≠ STOP by case: Hin => ->.
    have Hnr : op ≠ RESTART by case: Hin => ->.
    case: (safe_step _ _ _ _ _ _ _ op Hs Hr Hpc Hop Hne) => σ' [Hh _].
    have Hc := safe_next _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hop Hnr Hh.
    destruct Hh as [[Hh | Hh] | Hh]; [exfalso|by exists σ'|exfalso];
    case: Hin => ?; subst; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  Qed.

  (** The handler step of [op] from a reachable state, as [handler_y], with
      [c_ok], the capacity after the step, and the [pc] after the step in
      the bytecode. *)
  Lemma safe_step_y pc stk a e x h m op :
    op ∈ [MAKESWITCHBLOCK; BRANCH; PUSHENVACCMANY; ENSURESTACKCAPACITY; GETGLOBAL; PUSHGETGLOBAL] →
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    ∃ σ', handler_y prog acc gdp op (St (pc + 1) stk a e x h) σ' ∧ c_ok prog op (St (pc + 1) stk a e x h) ∧
      (length σ'.(st_stack) + 6 ≤ m)%nat ∧ 0 ≤ σ'.(st_pc) ∧ (Z.to_nat σ'.(st_pc) < length prog)%nat.
  Proof.
    move=> Hin Hs Hr Hpc Hop. have Hne : op ≠ STOP by move=> ?; subst; mem_inv Hin.
    have Hnr : op ≠ RESTART by move=> ?; subst; mem_inv Hin.
    case: (safe_step _ _ _ _ _ _ _ op Hs Hr Hpc Hop Hne) => σ' [Hh Hc].
    have Hcap := safe_next _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hop Hnr Hh.
    have Hpc' := safe_next_pc _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hop Hh.
    destruct Hh as [[Hh | Hh] | Hh]; [exfalso|exfalso|by exists σ'];
    mem_inv Hin; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
  Qed.

  (** The capacity preconditions of PUSHFIELDS, PUSHACCMANY and
      PUSHENVACCMANY (c/src/vm_ext.h), for the state before the fetch. *)
  Lemma safe_cap_PUSHFIELDS pc stk a e x h m :
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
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
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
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
    vm_safe_full prog acc gdp cap σ0 → reach prog acc gdp cap σ0 (St pc stk a e x h) m →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number PUSHENVACCMANY)) →
    (length stk + Z.to_nat (prog !!! Z.to_nat (pc + 1 + 1)) + 6 ≤ m)%nat.
  Proof.
    move=> Hs Hr Hpc Hop.
    case: (safe_step_y _ _ _ _ _ _ _ PUSHENVACCMANY ltac:(by do 2 apply list_elem_of_further; left) Hs Hr Hpc Hop)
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
End loop.

(** ** Preconditions of the slice handlers (the [requires] of their C
    specifications) from the handler relation. *)
Ltac pre_inv0 :=
  match goal with
  | H : handler _ _ _ _ |- _ => inversion H; subst; clear H
  end;
  repeat match goal with
  | H : (_, _) ∈ _ |- _ => mem_inv H
  | H : operand _ _ = Some _ |- _ => apply operand_inv in H; destruct H
  | H : closure_code _ _ = Some _ |- _ =>
      apply closure_code_inv in H; destruct H as (? & ? & ? & ? & ? & ? & ?); subst
  end; simpl in *.

(** Use [c_ok]'s condition on the first operand. *)
Ltac use_cok Hc :=
  match goal with
  | H1 : 0 ≤ ?pc, H2 : ?prog !! Z.to_nat ?pc = Some ?t |- _ =>
      have := Hc t (operand_lookup prog pc t H1 H2)
  end.

Section pre_slice.
  Context (prog : list Z).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  Lemma pre_ACC_n op n pc stk a e x h σ' :
    (op, n) ∈ [(ACC0, 0%nat); (ACC1, 1%nat); (ACC2, 2%nat); (ACC3, 3%nat);
               (ACC4, 4%nat); (ACC5, 5%nat); (ACC6, 6%nat); (ACC7, 7%nat)] →
    handler prog op (St pc stk a e x h) σ' → (n < length stk)%nat.
  Proof. move=> Hop Hh. mem_inv Hop; pre_inv0; by apply: lookup_lt_Some. Qed.

  Lemma pre_ACC pc stk a e x h σ' :
    handler prog ACC (St pc stk a e x h) σ' →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧ (Z.to_nat n < length stk)%nat.
  Proof. move=> Hh. pre_inv0. eexists; split_and!; try done. by apply: lookup_lt_Some. Qed.

  Lemma pre_MAKEBLOCK1 pc stk a e x h σ' :
    handler prog MAKEBLOCK1 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK1 (St pc stk a e x h) →
    ∃ tag, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256.
  Proof.
    move=> Hh Hc. pre_inv0. use_cok Hc => ?. eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_MAKEBLOCK2 pc stk a e x h σ' :
    handler prog MAKEBLOCK2 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK2 (St pc stk a e x h) →
    ∃ tag w1 stk', 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 stk]; [simpl in *; lia|].
    use_cok Hc => ?. do 3 eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_MAKEBLOCK3 pc stk a e x h σ' :
    handler prog MAKEBLOCK3 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK3 (St pc stk a e x h) →
    ∃ tag w1 w2 stk', 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 stk]]; [simpl in *; lia..|].
    use_cok Hc => ?. do 4 eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_MAKEBLOCK4 pc stk a e x h σ' :
    handler prog MAKEBLOCK4 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK4 (St pc stk a e x h) →
    ∃ tag w1 w2 w3 stk', 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256 ∧
      stk = w1 :: w2 :: w3 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 stk]]]; [simpl in *; lia..|].
    use_cok Hc => ?. do 5 eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_APPLY pc stk a e x h σ' :
    handler prog APPLY (St pc stk a e x h) σ' → c_ok prog APPLY (St pc stk a e x h) →
    ∃ n b k bl c, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 < n ∧
      a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c).
  Proof.
    move=> Hh Hc. pre_inv0. use_cok Hc => ?. do 5 eexists; split_and!; try done.
  Qed.

  Lemma pre_APPLY1 pc stk a e x h σ' :
    handler prog APPLY1 (St pc stk a e x h) σ' → c_ok prog APPLY1 (St pc stk a e x h) →
    ∃ w1 stk' b k bl c, stk = w1 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 stk]; [simpl in *; lia|].
    do 6 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY2 pc stk a e x h σ' :
    handler prog APPLY2 (St pc stk a e x h) σ' → c_ok prog APPLY2 (St pc stk a e x h) →
    ∃ w1 w2 stk' b k bl c, stk = w1 :: w2 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 stk]]; [simpl in *; lia..|].
    do 7 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY3 pc stk a e x h σ' :
    handler prog APPLY3 (St pc stk a e x h) σ' → c_ok prog APPLY3 (St pc stk a e x h) →
    ∃ w1 w2 w3 stk' b k bl c, stk = w1 :: w2 :: w3 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 stk]]]; [simpl in *; lia..|].
    do 8 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY4 pc stk a e x h σ' :
    handler prog APPLY4 (St pc stk a e x h) σ' → c_ok prog APPLY4 (St pc stk a e x h) →
    ∃ w1 w2 w3 w4 stk' b k bl c, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 [|w4 stk]]]]; [simpl in *; lia..|].
    do 9 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_RETURN pc stk a e x h σ' :
    handler prog RETURN (St pc stk a e x h) σ' →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat ∧
      (0 < x → ∃ b k bl c, a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧
         bl.(blk_fields) !! Z.to_nat k = Some (WCode c)) ∧
      (x ≤ 0 → ∃ c e' x' rest, drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest).
  Proof.
    move=> Hh. pre_inv0.
    - eexists; split_and!; try done; [move=> _; by do 4 eexists|lia].
    - match goal with H : drop _ _ = _ |- _ => have := f_equal length H end.
      rw length_drop /= => ?.
      eexists; split_and!; try done; [lia|lia|move=> _; by do 4 eexists].
  Qed.
End pre_slice.

(** ** Tactics for the side conditions of the loop ([rc::tactics]) *)

(** The opcode of the current case: the context has [prog !! pc = Some k]
    for the literal [k] of the [case] label. *)
Ltac vm_loop_op k :=
  let o := eval vm_compute in (opcode_of_number (Z.to_nat k)) in
  lazymatch o with Some ?op => constr:(op) end.

Ltac vm_prog_eq :=
  repeat match goal with
  | H : vl_prog ?L = vl_prog ?L0, H' : context [vl_prog ?L] |- _ =>
      lazymatch type of H' with vl_prog L = _ => fail | _ => rw H in H' end
  | H : vl_prog ?L = vl_prog ?L0 |- context [vl_prog ?L] => rw H
  | H : vl_atoms ?L = vl_atoms ?L0 |- context [vl_atoms ?L] => rw H
  | H : vl_gdp ?L = ?g, H' : context [vl_gdp ?L] |- _ =>
      lazymatch type of H' with vl_gdp L = _ => fail | _ => rw H in H' end
  | H : vl_gdp ?L = ?g |- context [vl_gdp ?L] => rw H
  | H : ∃ _, rtc _ _ _ ∧ _ |- _ => destruct H as (? & ? & ?)
  end.

(** The precondition lemma of a handler with an operand-free table of its
    own (the others are the [pre_*_n] lemmas of a table of opcodes). *)
Ltac vm_pre_lemma op :=
  lazymatch op with
  | ACC => constr:(pre_ACC) | RETURN => constr:(pre_RETURN) | GETFIELD => constr:(pre_GETFIELD)
  | POP => constr:(pre_POP) | PUSHACC => constr:(pre_PUSHACC) | ACCUMULATE => constr:(pre_ACCUMULATE)
  | MAKEBLOCK => constr:(pre_MAKEBLOCK) | MAKEBLOCK1 => constr:(pre_MAKEBLOCK1)
  | MAKEBLOCK2 => constr:(pre_MAKEBLOCK2) | MAKEBLOCK3 => constr:(pre_MAKEBLOCK3)
  | MAKEBLOCK4 => constr:(pre_MAKEBLOCK4) | APPLY => constr:(pre_APPLY) | APPLY1 => constr:(pre_APPLY1)
  | APPLY2 => constr:(pre_APPLY2) | APPLY3 => constr:(pre_APPLY3) | APPLY4 => constr:(pre_APPLY4)
  | CONSTINT => constr:(pre_CONSTINT) | PUSHCONSTINT => constr:(pre_PUSHCONSTINT)
  | PUSH_RETADDR => constr:(pre_PUSH_RETADDR) | APPTERM => constr:(pre_APPTERM)
  | APPTERM1 => constr:(pre_APPTERM1) | APPTERM2 => constr:(pre_APPTERM2)
  | APPTERM3 => constr:(pre_APPTERM3) | GRAB => constr:(pre_GRAB) | CLOSURE => constr:(pre_CLOSURE)
  | SWITCH => constr:(pre_SWITCH) | PUSHFIELDS => constr:(pre_PUSHFIELDS)
  | RESTART => constr:(pre_RESTART) | PUSHACCMANY => constr:(pre_PUSHACCMANY)
  | GETGLOBAL => constr:(pre_GETGLOBAL) | PUSHGETGLOBAL => constr:(pre_PUSHGETGLOBAL)
  | ENSURESTACKCAPACITY => constr:(pre_ENSURESTACKCAPACITY)
  | PUSHENVACCMANY => constr:(pre_PUSHENVACCMANY) | MAKESWITCHBLOCK => constr:(pre_MAKESWITCHBLOCK)
  | MAKEACCU => constr:(pre_MAKEACCU) | PROJ => constr:(pre_PROJ)
  | GRABREC => constr:(pre_GRABREC) | CLOSUREREC => constr:(pre_CLOSUREREC)
  end.

(** The precondition of the handler of [op] from its step [Hh] and [c_ok]. *)
Ltac vm_pre_solve op Hh Hc :=
  first [ solve [ let L := vm_pre_lemma op in eapply L; first [exact Hh | exact Hc] ]
        | solve [ eapply (pre_ACC_n _ op); [vm_in | exact Hh] ]
        | solve [ eapply (pre_PUSHACC_n _ op); [vm_in | exact Hh] ]
        | solve [ eapply (pre_ENVACC_n _ op); [vm_in | exact Hh] ]
        | solve [ eapply (pre_GETFIELD_n _ op); [vm_in | exact Hh] ]
        | solve [ eapply pre_ENVACC; [by left | exact Hh | exact Hc] ]
        | solve [ eapply pre_ENVACC; [by right | exact Hh | exact Hc] ]
        | solve [ eapply (pre_ENVACC_n_y _ _ _ op); [vm_in | exact Hh] ]
        | solve [ eapply pre_ENVACC_y; [by left | exact Hh | exact Hc] ]
        | solve [ eapply pre_ENVACC_y; [by right | exact Hh | exact Hc] ]
        | solve [ eapply pre_OFFSETCLOSURE1; [by left | exact Hh] ]
        | solve [ eapply pre_OFFSETCLOSURE1; [by right | exact Hh] ]
        | solve [ eapply pre_OFFSETCLOSURE; [by left | exact Hh | exact Hc] ]
        | solve [ eapply pre_OFFSETCLOSURE; [by right | exact Hh | exact Hc] ] ].

(** A handler relation for another opcode. *)
Ltac vm_absurd Hh :=
  solve [inversion Hh; subst;
         repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end].

(** Preconditions of the handler called in a case: from [vm_safe_full]. The
    kind of side condition is read off its shape. *)
Ltac vm_loop_pre :=
  vm_prog_eq;
  match goal with
  | Hs : vm_safe_full ?prog ?acc ?gdp ?cap ?σ0, Hr : reach ?prog ?acc ?gdp ?cap ?σ0 (St ?pc ?stk ?a ?e ?x ?h) ?m |- ?G =>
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
                destruct Hh as [[Hh | Hh] | Hh];
                first [ vm_pre_solve op Hh Hc | vm_absurd Hh
                      | lazymatch op with
                        | BRANCH =>
                            (* the target of the jump: the pc of a reachable state *)
                            let Hn := fresh "Hn" in
                            have Hn := safe_next_pc _ _ _ _ _ _ _ _ _ _ _ _ BRANCH _ Hs Hr Hpc Hl (or_intror Hh);
                            solve [eapply pre_BRANCH; [exact Hh | exact (proj1 Hn) | exact (proj2 Hn)]]
                        end ]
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
  | Hs : vm_safe_full _ _ _ _ _, Hr : reach _ _ _ _ _ _ _ |- _ => have [? _] := safe_pc _ _ _ _ _ _ _ _ _ _ _ _ Hs Hr; simpl; lia
  end.

(** The capacity after a case: the stack checks (APPLY(n), APPTERM(n),
    RESTART, ENSURESTACKCAPACITY) give it from their specifications, the
    other handlers keep it (MAKESWITCHBLOCK and PROJ leave the stack
    unchanged in the cases of this loop: [check_bump] tests [n <? n]). *)
Ltac vm_bump :=
  first [ rw /op_size /check_bump /stack_threshold /=; rw ?Nat.ltb_irrefl;
          rw ?length_app ?length_cons ?length_drop ?length_take ?length_map /=; lia
        | eapply bump_ensure; [vm_pc_nonneg | eassumption | rw /stack_threshold; lia | simpl; lia] ].

(** The bound on the capacity of the current layout: in [vm_mem]. *)
Ltac vm_stack_max := first [assumption | simpl; lia].

(** The loop invariant after a case. *)
Ltac vm_reach_step :=
  match goal with
  | H : handler _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; left; exact H | vm_bump | vm_stack_max ]
  | H : handler_x _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; right; exact H | vm_bump | vm_stack_max ]
  | H : handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | right; exact H | vm_bump | vm_stack_max ]
  | H : ∀ _ : Z, handler_y _ _ _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | right; exact (H _) | vm_bump | vm_stack_max ]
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
          | |- rtc (vm_step_full _ _ _) _ _ => eapply reach_rtc; eassumption
          end
        | (* the loop's invariant, initially *)
          match goal with
          | |- reach _ _ _ _ ?σ ?σ _ => apply: reach_refl; vm_stack_max
          end
        | simpl in *;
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
