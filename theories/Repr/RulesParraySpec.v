(** * The specifications of the C handlers of primitive arrays

    The definitions that the specifications of c/src/vm_parray.h use, for an
    instruction [op; ofs; slot] at [pc - 1] whose operation takes [k]
    arguments ([accu], then the first [k - 1] stack words):

    - [arr_tested h w]: a word that the handlers test with [Is_accu]: an
      integer, or a heap block whose tag is a header byte or [parray_tag]
      (whose header byte is 0).
    - [ccall_call prog gdp k σ σ']: the call of the OCaml closure at [slot]
      in the global data: the collections of the callback, then its result in
      [accu], the [k - 1] stack arguments popped and [pc] past the slot.
    - [ccall_step prog gdp k nt σ σ']: the step of a handler that tests the
      first [nt] arguments: if one of them is an accumulator, the jump
      [pc += *pc] ([cc_accu]); otherwise [ccall_call] ([cc_call]). *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import Model ModelParray.
Local Open Scope Z_scope.

Definition arr_tested (h : gmap blk block) (w : word) : Prop :=
  match w with
  | WInt _ => True
  | WPtr b => ∃ bl, h !! b = Some bl ∧ 0 ≤ bl.(blk_tag) ≤ parray_tag
  | _ => False
  end.

Inductive ccall_call (prog : list Z) (gdp : iroots) (k : nat) : state → state → Prop :=
| ccall_call_intro pc stk a e x h n bg gbl wf op h1 w h2 :
    operand prog (pc + 1) = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl →
    gbl.(blk_fields) !! Z.to_nat n = Some wf → ocaml_prim_word h wf op → arr_nargs op = k →
    (k - 1 ≤ length stk)%nat →
    collect (a :: e :: stk ++ ir_list gdp) h h1 →
    arr_call_result op h1 (take k (a :: stk)) w h2 →
    ccall_call prog gdp k (St pc stk a e x h) (St (pc + 2) (drop (k - 1) stk) w e x h2).

Inductive ccall_step (prog : list Z) (gdp : iroots) (k nt : nat) : state → state → Prop :=
| cc_accu pc stk a e x h w ofs :
    w ∈ take nt (a :: stk) → is_accu_word h w = Some true →
    operand prog pc = Some ofs →
    ccall_step prog gdp k nt (St pc stk a e x h) (St (pc + ofs) stk a e x h)
| cc_call pc stk a e x h σ' :
    Forall (λ w, is_accu_word h w = Some false) (take nt (a :: stk)) →
    ccall_call prog gdp k (St pc stk a e x h) σ' →
    ccall_step prog gdp k nt (St pc stk a e x h) σ'.
