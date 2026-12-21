(** * Stack capacity: what the stack checks of the VM guarantee

    The C interpreter keeps the VM stack large enough by checking it at a
    few points and reallocating it ([realloc_rocq_stack],
    rocq_memory.c:110-137) when fewer words than required are free below
    [sp]. [CHECK_STACK(n)] (rocq_interp.c:103-109) compares [sp - n] with
    [rocq_stack_threshold = rocq_stack_low + Rocq_stack_threshold /
    sizeof(value)], 256 words above the bottom of the stack array
    (rocq_memory.h:24, rocq_memory.c:96 and 135); the reallocation makes at
    least [n + 256] words free. So after [CHECK_STACK(n)] at least
    [n + 256] words are free below [sp]. The checks are:
    - the [check_stack] block (rocq_interp.c:611-643, [CHECK_STACK(0)])
      after APPLY, APPLY1..APPLY4, APPTERM, APPTERM1..APPTERM3 (and at the
      entry of [rocq_interprete], rocq_interp.c:329);
    - [CHECK_STACK(num_args)] at the start of RESTART (rocq_interp.c:735),
      before it pushes its [num_args] words;
    - [CHECK_STACK(size)] of ENSURESTACKCAPACITY (rocq_interp.c:651);
    - CHECK<OP>INT63 calling the constant of the operation ([goto apply2],
      rocq_interp.c:224-234): the [check_stack] block of APPLY2;
    - MAKESWITCHBLOCK and PROJ forcing a cofixpoint
      (rocq_interp.c:1158-1175, 1280-1303): [CHECK_STACK(nargs + 1)] before
      the arguments and the accumulator are pushed, then the
      [check_stack] block ([goto check_stack]), as APPLY.

    The abstract machines (L2, L3) have an unbounded stack; a run carries
    a ghost capacity [c], a lower bound on the number of words of the
    stack array, which only these checks raise ([check_bump]). It is
    shared by the L3 loop invariant (Repr/Loop.v) and the L2 analysis
    (Machine/StackCheck.v). *)
From Stdlib Require Import ZArith Arith Lia.
From VMC.Machine Require Import Opcodes.

(** [Rocq_stack_threshold / sizeof(value)] (rocq_memory.h:24). *)
Definition stack_threshold : nat := 256.

(** The ghost capacity after the handler of [op], given the capacity [c]
    before it, the length [n] of the stack before the handler and [n'] after
    it, and the operand [size] of ENSURESTACKCAPACITY:
    - the stack checks after the handler (APPLY(n), APPTERM(n)) and the check
      at the start of RESTART (which leaves [256] words free once its
      [num_args] words are pushed) make [n' + 256] words available;
    - ENSURESTACKCAPACITY makes [n + size + 256] available;
    - MAKESWITCHBLOCK and PROJ, when they force a cofixpoint, i.e. when
      the stack has grown ([n < n']: their other cases leave it
      unchanged), end with the check of APPLY;
    - CHECK<OP>INT63, when it calls the constant of the operation (the
      stack grows; when it computes, it pops its stack arguments), ends
      with the check of APPLY1, APPLY2 or APPLY3 by the arity
      ([CheckPrimArgs], rocq_interp.c:224-236);
    - the other handlers do not change the capacity. *)
Definition check_bump (op : opcode) (size : Z) (n n' c : nat) : nat :=
  match op with
  | APPLY | APPLY1 | APPLY2 | APPLY3 | APPLY4
  | APPTERM | APPTERM1 | APPTERM2 | APPTERM3 | RESTART => Nat.max c (n' + stack_threshold)
  | ENSURESTACKCAPACITY => Nat.max c (n + Z.to_nat size + stack_threshold)
  | MAKESWITCHBLOCK | PROJ
  | CHECKADDINT63 | CHECKSUBINT63 | CHECKMULINT63 | CHECKDIVINT63 | CHECKMODINT63
  | CHECKDIVSINT63 | CHECKMODSINT63 | CHECKLXORINT63 | CHECKLORINT63 | CHECKLANDINT63
  | CHECKLSLINT63 | CHECKLSRINT63 | CHECKASRINT63 | CHECKEQINT63 | CHECKLTINT63
  | CHECKLEINT63 | CHECKLTSINT63 | CHECKLESINT63 | CHECKCOMPAREINT63 | CHECKCOMPARESINT63
  | CHECKADDCINT63 | CHECKSUBCINT63 | CHECKADDCARRYCINT63 | CHECKSUBCARRYCINT63
  | CHECKMULCINT63 | CHECKDIVEUCLINT63 | CHECKDIV21INT63
  | CHECKHEAD0INT63 | CHECKTAIL0INT63 | CHECKADDMULDIVINT63 =>
      if (n <? n')%nat then Nat.max c (n' + stack_threshold) else c
  | _ => c
  end.

Lemma check_bump_ge op size n n' c : c <= check_bump op size n n' c.
Proof. destruct op; simpl; try lia; destruct (n <? n')%nat; lia. Qed.

Lemma check_bump_mono op size n n' c c' : c <= c' -> check_bump op size n n' c <= check_bump op size n n' c'.
Proof. destruct op; simpl; try lia; destruct (n <? n')%nat; lia. Qed.

(** MAKESWITCHBLOCK and PROJ that leave the stack unchanged (every case
    but forcing a cofixpoint) do not change the capacity. *)
Lemma check_bump_keep op size n c :
  op = MAKESWITCHBLOCK \/ op = PROJ -> check_bump op size n n c = c.
Proof. intros [->| ->]; simpl; now rewrite Nat.ltb_irrefl. Qed.
