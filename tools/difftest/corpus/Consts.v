(** Differential test, corpus 6: global constants.

    Genlambda translates a constant to [Lconst kn] (compiled by
    vmbytegen's [compile_constant]: [Kgetglobal kn], emitted as
    GETGLOBAL/PUSHGETGLOBAL with a [Reloc_getglobal] relocation), unless
    the constant is marked [Register Inline] ([const_inline_code]), in
    which case genlambda unfolds its body ([Genlambda.lambda_of_app]) and
    [simplify] beta-reduces it with the arguments.

    The model has [Lconst] (Syntax.v), [Kgetglobal] (Bytecodes.v) and
    [Reloc_getglobal] (Emit.v), so both groups are compared exactly: the
    first one through [Lconst] (with genlambda's erasure of unused
    arguments, [const_mask]), the inlined constants of the second group
    through the code of their bodies. *)

Declare ML Module "vmc.difftest-plugin".

(** Global constants: [Lconst]. *)
Definition two : nat := 2.
Definition mk_pair (a b : nat) : nat * nat := (a, b).
Axiom ax_nat : nat.
Lemma opaque_nat : nat. Proof. exact 0. Qed.
(** An argument the body does not use is erased at the call sites
    ([Lint 0], the mask of [BCdefined], vmbytegen.ml:925-930). *)
Definition first (a b : nat) : nat := a.

VMCDiff "const_def" two.
VMCDiff "const_pair" (two, two).
VMCDiff "const_axiom" ax_nat.
VMCDiff "const_opaque" opaque_nat.
VMCDiff "const_fun" mk_pair.
VMCDiff "const_partial" (mk_pair 1).
VMCDiff "const_full" (mk_pair 1 2).
VMCDiffOpen 1 "const_open" (fun n : nat => mk_pair n n).
VMCDiffOpen 1 "const_mask" (fun n : nat => first n (S n)).
VMCDiff "const_stdlib" (Nat.add 1 2).
VMCDiffOpen 1 "const_let" (fun n : nat => let p := mk_pair n two in (p, p)).

(** Constants unfolded by genlambda ([Register Inline]): the code is the
    one of their bodies, applied to the arguments and simplified. *)
Definition i_two : nat := 2.
Definition i_pair (a b : nat) : nat * nat := (a, b).
Definition i_swap (p : nat * nat) : nat * nat := let (a, b) := p in (b, a).
Definition i_app (f : nat -> nat) (x : nat) : nat := f x.
Definition i_let (n : nat) : nat * nat := let m := S n in (m, m).
Definition i_twice (n : nat) : nat * nat := i_pair n n.
Definition i_double : nat -> nat :=
  fix d (n : nat) : nat := match n with 0 => 0 | S k => S (S (d k)) end.
Definition i_type : Set := nat.
Register Inline i_two.
Register Inline i_pair.
Register Inline i_swap.
Register Inline i_app.
Register Inline i_let.
Register Inline i_twice.
Register Inline i_double.
Register Inline i_type.

VMCDiff "inline_value" i_two.
VMCDiff "inline_value_pair" (i_two, i_two).
VMCDiff "inline_fun" i_pair.
VMCDiff "inline_partial" (i_pair 1).
VMCDiff "inline_full" (i_pair 1 2).
VMCDiffOpen 1 "inline_open" (fun n : nat => i_pair n n).
VMCDiffOpen 1 "inline_open_partial" (fun n : nat => i_pair (S n)).
VMCDiffOpen 1 "inline_match" (fun p : nat * nat => i_swap p).
VMCDiff "inline_match_val" (i_swap (1, 2)).
VMCDiffOpen 1 "inline_higher" (fun g : nat -> nat => i_app g 0).
VMCDiffOpen 1 "inline_over" (fun g : nat -> nat -> nat => i_app (g 1) 2).
VMCDiffOpen 1 "inline_let" (fun n : nat => i_let n).
VMCDiffOpen 1 "inline_nested" (fun n : nat => i_twice (S n)).
VMCDiff "inline_fix" i_double.
VMCDiffOpen 1 "inline_fix_app" (fun n : nat => i_double (S n)).
VMCDiff "inline_type" (i_type -> i_type).
VMCDiffOpen 1 "inline_in_let" (fun n : nat => let p := i_pair n i_two in (p, p)).

VMCDiffSummary.
