(** * The hypothesis of a dispatch loop with the cofixpoint handlers

    [Loop.vm_safe_full] is the precondition of the verified loop
    ([rocq_interprete_slice]), on the runs of the full machine
    [vm_step_full]: its handlers are those of [handler_full]. This file
    states the same hypothesis for the machine with cofixpoints
    ([vm_step_co], ModelCofix.v), [vm_safe_co]: what a loop that also
    dispatches CLOSURECOFIX, SETFIELD and the cofixpoint cases of
    MAKESWITCHBLOCK and PROJ would assume. It differs from
    [vm_safe_full] on three points, which follow rocq_interp.c:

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

    Nothing in [c/] uses this file: the C handlers of the cofixpoint
    instructions are not verified yet. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Capacity.
From VMC.Repr Require Import Model ModelY ModelFix ModelCofix Types Loop.
Local Open Scope Z_scope.

(** The opcodes of the machine with cofixpoints. *)
Definition loop_ops_co : list opcode := loop_ops ++ [CLOSURECOFIX; SETFIELD].

(** [σ'] is reached from [σ] by forcing a cofixpoint. *)
Definition forces (op : opcode) (σ σ' : state) : Prop :=
  (op = MAKESWITCHBLOCK ∨ op = PROJ) ∧ (length σ.(st_stack) < length σ'.(st_stack))%nat.

Definition vm_safe_co (prog : list Z) (acc : Z) (gdp : iroots) (cap : nat) (σ0 : state) : Prop :=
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
