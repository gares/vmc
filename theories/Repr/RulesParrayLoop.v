(** * The dispatch of the handlers of primitive arrays (c/src/vm_loop.c)

    Imported by vm_loop.c only. The loop is verified against
    [ModelInt63.vm_safe_pi], whose machine has no step at the opcodes of
    primitive arrays: under it, [dispatch_parray] is never reached, and
    [vm_parray_unreachable] proves each of its side conditions from that
    ([LoopInt63.safe_default_pi']). *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model Types Loop ModelInt63 LoopInt63.
Local Open Scope Z_scope.

Ltac vm_parray_unreachable :=
  vm_prog_eq; exfalso;
  match goal with
  | Hs : vm_safe_pi ?prog ?acc ?gdp ?cap ?σ0, Hr : reach_pi ?prog ?acc ?gdp ?cap ?σ0 (St ?pc ?stk ?a ?e ?x ?h) ?m,
    Hl : ?prog !! Z.to_nat ?pc = Some ?n |- _ =>
      apply: (safe_default_pi' _ _ _ _ _ _ _ _ _ _ _ _ n Hs Hr Hl);
      [simpl; lia | apply: not_loop_number_pi_big; unfold loop_max_pi; lia]
  end.
