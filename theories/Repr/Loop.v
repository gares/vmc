(** * The dispatch loop of the verified interpreter (c/src/vm_loop.c,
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

Lemma handler_full_op prog acc gdp op σ σ' : handler_full prog acc gdp op σ σ' → op ∈ loop_ops.
Proof.
  rw /loop_ops. case=> [ [H|H] | H ]; inversion H; subst;
    repeat match goal with Hm : (_, _) ∈ _ |- _ => mem_inv Hm end;
    repeat (first [apply list_elem_of_here | apply list_elem_of_further]).
Qed.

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
      apply closure_code_inv_o in H; destruct H as (? & ? & ? & ? & ? & ? & ? & ?); subst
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
    ∃ n, operand prog pc = Some n ∧ 0 ≤ n ∧ (Z.to_nat n < length stk)%nat.
  Proof.
    move=> Hh. pre_inv0. eexists; split_and!; try operand_done.
    by apply: lookup_lt_Some.
  Qed.

  Lemma pre_MAKEBLOCK1 pc stk a e x h σ' :
    handler prog MAKEBLOCK1 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK1 (St pc stk a e x h) →
    ∃ tag, operand prog pc = Some tag ∧ 0 ≤ tag < 256.
  Proof.
    move=> Hh Hc. pre_inv0. use_cok Hc => ?. eexists; split_and!; try operand_done; lia.
  Qed.

  Lemma pre_MAKEBLOCK2 pc stk a e x h σ' :
    handler prog MAKEBLOCK2 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK2 (St pc stk a e x h) →
    ∃ tag w1 stk', operand prog pc = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 stk]; [simpl in *; lia|].
    use_cok Hc => ?. do 3 eexists; split_and!; try operand_done; lia.
  Qed.

  Lemma pre_MAKEBLOCK3 pc stk a e x h σ' :
    handler prog MAKEBLOCK3 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK3 (St pc stk a e x h) →
    ∃ tag w1 w2 stk', operand prog pc = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 stk]]; [simpl in *; lia..|].
    use_cok Hc => ?. do 4 eexists; split_and!; try operand_done; lia.
  Qed.

  Lemma pre_MAKEBLOCK4 pc stk a e x h σ' :
    handler prog MAKEBLOCK4 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK4 (St pc stk a e x h) →
    ∃ tag w1 w2 w3 stk', operand prog pc = Some tag ∧ 0 ≤ tag < 256 ∧
      stk = w1 :: w2 :: w3 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 stk]]]; [simpl in *; lia..|].
    use_cok Hc => ?. do 5 eexists; split_and!; try operand_done; lia.
  Qed.

  Lemma pre_APPLY pc stk a e x h σ' :
    handler prog APPLY (St pc stk a e x h) σ' → c_ok prog APPLY (St pc stk a e x h) →
    ∃ n b k bl c, operand prog pc = Some n ∧ 0 < n ∧
      a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c).
  Proof.
    move=> Hh Hc. pre_inv0. use_cok Hc => ?. do 5 eexists; split_and!; try operand_done.
  Qed.

  Lemma pre_APPLY1 pc stk a e x h σ' :
    handler prog APPLY1 (St pc stk a e x h) σ' → c_ok prog APPLY1 (St pc stk a e x h) →
    ∃ w1 stk' b k bl c, stk = w1 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 stk]; [simpl in *; lia|].
    do 6 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY2 pc stk a e x h σ' :
    handler prog APPLY2 (St pc stk a e x h) σ' → c_ok prog APPLY2 (St pc stk a e x h) →
    ∃ w1 w2 stk' b k bl c, stk = w1 :: w2 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 stk]]; [simpl in *; lia..|].
    do 7 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY3 pc stk a e x h σ' :
    handler prog APPLY3 (St pc stk a e x h) σ' → c_ok prog APPLY3 (St pc stk a e x h) →
    ∃ w1 w2 w3 stk' b k bl c, stk = w1 :: w2 :: w3 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 stk]]]; [simpl in *; lia..|].
    do 8 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY4 pc stk a e x h σ' :
    handler prog APPLY4 (St pc stk a e x h) σ' → c_ok prog APPLY4 (St pc stk a e x h) →
    ∃ w1 w2 w3 w4 stk' b k bl c, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧
      h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 [|w4 stk]]]]; [simpl in *; lia..|].
    do 9 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_RETURN pc stk a e x h σ' :
    handler prog RETURN (St pc stk a e x h) σ' →
    ∃ n, operand prog pc = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat ∧
      (0 < x → ∃ b k bl c, a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧
         bl.(blk_fields) !! Z.to_nat k = Some (WCode c)) ∧
      (x ≤ 0 → ∃ c e' x' rest, drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest).
  Proof.
    move=> Hh. pre_inv0.
    - eexists; split_and!; try operand_done; [move=> _; by do 4 eexists|lia].
    - match goal with H : drop _ _ = _ |- _ => have := f_equal length H end.
      rw length_drop /= => ?.
      eexists; split_and!; try operand_done; [lia|lia|move=> _; by do 4 eexists].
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
        | solve [ eapply (pre_ACC_n _ op); [vm_in_opcode_table | exact Hh] ]
        | solve [ eapply (pre_PUSHACC_n _ op); [vm_in_opcode_table | exact Hh] ]
        | solve [ eapply (pre_ENVACC_n _ op); [vm_in_opcode_table | exact Hh] ]
        | solve [ eapply (pre_GETFIELD_n _ op); [vm_in_opcode_table | exact Hh] ]
        | solve [ eapply pre_ENVACC; [by left | exact Hh | exact Hc] ]
        | solve [ eapply pre_ENVACC; [by right | exact Hh | exact Hc] ]
        | solve [ eapply (pre_ENVACC_n_y _ _ _ op); [vm_in_opcode_table | exact Hh] ]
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
