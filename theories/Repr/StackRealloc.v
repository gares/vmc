(** * The capacity guaranteed by [CHECK_STACK] and [realloc_rocq_stack]

    The trusted specifications of [rocq_ensure_stack] and [rocq_check_stack]
    (c/src/vm_state.h) state that after [CHECK_STACK(n)] at least
    [n + 256] words are free below [sp] and that the capacity does not
    shrink. This file checks that claim on a model of the C code that
    follows it statement by statement, on word counts:

    - [CHECK_STACK(n)] (rocq_interp.c:103-109) reallocates when
      [sp - n < rocq_stack_threshold], where
      [rocq_stack_threshold = rocq_stack_low + 256] (rocq_memory.c:96, 135,
      [Rocq_stack_threshold / sizeof(value)]), i.e. when fewer than
      [n + 256] words are free ([free = sp - rocq_stack_low]); it then calls
      [realloc_rocq_stack(n + 256)];
    - [realloc_rocq_stack(required)] (rocq_memory.c:110-137) doubles the size
      [rocq_stack_high - rocq_stack_low] at least once, until it is at
      least [rocq_stack_high - rocq_sp + required] (the used words plus the
      required ones), allocates a new array of that size and copies the
      used words to its top: the free words are [size - used].

    Arithmetic is on [nat]: the C computes in [asize_t] (64 bits), far
    from overflowing for stacks that fit in memory. *)
From Stdlib Require Import ssreflect Arith Lia.
From VMC.Machine Require Import Capacity.

(** The [do { size *= 2; } while (size < need);] loop, with fuel (at most
    [fuel] doublings; the loop body runs at least once when [fuel > 0]; any
    fuel above the needed one gives the same result). *)
Fixpoint double_until (fuel size need : nat) : nat :=
  match fuel with
  | O => size
  | S fuel => let size := 2 * size in if size <? need then double_until fuel size need else size
  end.

(** The size of the new stack array, for a stack of [size] words with
    [used] words in use and [required] words required. *)
Definition realloc_size (size used required : nat) : nat :=
  double_until (S (used + required)) size (used + required).

(** The capacity after [CHECK_STACK(n)], for a stack array of [cap] words
    with [used] words in use. *)
Definition check_stack_cap (cap used n : nat) : nat :=
  if cap - used <? n + stack_threshold then realloc_size cap used (n + stack_threshold) else cap.

Lemma double_until_ge fuel size need : size <= double_until fuel size need.
Proof.
elim: fuel size => [|fuel IH] size /=; first lia.
case: (_ <? _); last lia. have := IH (size + (size + 0)). lia.
Qed.

Lemma double_until_need fuel size need :
  need <= size * 2 ^ fuel -> need <= double_until fuel size need.
Proof.
elim: fuel size => [|fuel IH] size /=; first lia.
move=> Hn. case E: (_ <? _); last by move/Nat.ltb_ge: E; lia.
apply: IH. nia.
Qed.

(** [realloc_rocq_stack] leaves at least [required] words free and does not
    shrink the stack, provided the stack is not empty (it starts with
    [Rocq_stack_size] words, rocq_memory.c:93) and holds its used words. *)
Lemma realloc_size_spec size used required :
  0 < size -> used <= size ->
  used + required <= realloc_size size used required /\ size <= realloc_size size used required.
Proof.
move=> Hs Hu. rw /realloc_size. split; last exact: double_until_ge.
apply: double_until_need.
have := Nat.pow_gt_lin_r 2 (S (used + required)) ltac:(lia). nia.
Qed.

(** After [CHECK_STACK(n)], at least [n + 256] words are free, and the
    capacity does not shrink. *)
Lemma check_stack_cap_spec cap used n :
  0 < cap -> used <= cap ->
  used + n + stack_threshold <= check_stack_cap cap used n /\ cap <= check_stack_cap cap used n.
Proof.
move=> Hc Hu. rw /check_stack_cap. case: Nat.ltb_spec => H.
- have [H1 H2] := realloc_size_spec cap used (n + stack_threshold) Hc Hu. lia.
- lia.
Qed.
