(** Upstream bug in Rocq 9.3.0's bytecode VM: [PUSHACCMANY] reads stack
    slots it has not written yet (found by the VMC proof, confirmed here).
    Upstream issue rocq-prover/rocq#22930, fixed by PR rocq-prover/rocq#22931
    (in Rocq 9.2.1, 9.3.1 and 9.4): [sp[size-1] = accu] first, then the loop
    copies downwards. The target, Rocq 9.3.1, has this fix, and so does the
    verified C copy (c/src/vm_ext.c, [step_PUSHACCMANY]; c/DISCREPANCIES.md,
    row 137, a deviation from 9.3.0 only), and the proofs no longer exclude
    the [Llet]s below; this file still fails (proves [False]) on the
    installed Rocq 9.3.0, which does not have it.

    Compile with plain Rocq (no plugin needed):
      opam exec --switch=. -- rocq c tools/difftest/upstream/pushaccmany.v
    It is accepted, ending with [absurd : False] "Closed under the global
    context"; [rocqchk] (which has no VM) rejects [bad] with
    "Type error: ActualType".

    Mechanism.
    - [Genlambda.remove_let] substitutes [let z := e in x] (z unused, the
      body a value) by [x], so a definition [let y := (let z := 0 in x) in
      ...] or [let y := (fun _ => x) 0 in ...] (which [simplify] turns into
      the former, [0] being an [Lint] that it does not substitute) becomes
      [let y := x in ...]: an [Llet] whose definition is a variable, which
      [simplify] (run before) would have substituted.
    - [Vmbytegen] compiles [Llet (Lrel 1) body] as [Kacc 0; Kpush; body]
      ([Kacc 0] is [x], just pushed). Two such lets in a row, followed by a
      body whose first compiled subterm is [Kacc 0], give
      [Kpush; Kacc 0; Kpush; Kacc 0; Kpush; Kacc 0], which the peephole
      rule of vmemitcodes.ml:562-575 emits as [PUSHACCMANY 0 3].
    - rocq_interp.c:421-431 implements [PUSHACCMANY first size] as
      [sp -= size; for (i = 1; i < size; ++i) sp[i-1] = sp[first+i];
       sp[size-1] = accu; accu = sp[first];], which is correct only if
      [first >= size - 1]: with [first = 0], [sp[0]] and [sp[1]] are copied
      from slots below the old top of stack that nothing has written (stale
      values of earlier computations), and [accu] becomes [sp[0]].
      The intended meaning (repeated [push; acc first]) would duplicate
      [accu] three times. The upstream fix makes the interpreter copy
      downwards.

    Optimised lambda ([Set Debug "vmlambda"]) of [t] below:
      let x := <match ...> in let y := x##1 in let w := y##1 in
      let v := w##1 in (makeblock 1 (makeblock 1 (makeblock 1 x##4 y##3) w##2) v##1)
    Bytecode ([Set Debug "vmbytecode"], before the peephole rules):
      ... pop 4; push; acc 0; push; acc 0; push; acc 0; push; acc 0; push; acc 2 ...
    emitted as [PUSHACCMANY 0 4]. The four [let a/b/c/d := false] of [x]'s
    definition leave [false] in the stale slots. *)

Definition t :=
  let x := (let a := false in let b := false in let c := false in let d := false in
            match a with true => false | false => true end) in
  let y := (let z := 0 in x) in
  let w := (let z := 0 in y) in
  let v := (let z := 0 in w) in (x, y, w, v).

Eval lazy in t.        (* = (true, true, true, true) *)
Eval vm_compute in t.  (* = (true, false, false, false): wrong *)

(** The same with beta-redexes instead of lets. *)
Definition t_beta := let x := (let a := false in let b := false in let c := false in
  match a with true => false | false => true end) in
  let y := (fun _ : nat => x) 0 in let w := (fun _ : nat => y) 0 in (x, y, w).
Eval lazy in t_beta.        (* = (true, true, true) *)
Eval vm_compute in t_beta.  (* = (true, false, false): wrong *)

(** Under a function: the stale slots hold whatever the caller left. *)
Definition f := fun a : nat => let x := S a in let y := (let z := 0 in x) in
  let w := (let z := 0 in y) in (x, y, w).
Eval lazy in f 3.        (* = (4, 4, 4) *)
Eval vm_compute in f 3.  (* = (4, 0, 0) in our runs: wrong *)

(** Unsoundness: VM conversion (the kernel's check of a [<:] cast, and the
    [vm_compute] tactic at [Qed]) accepts a false equation. *)
Lemma good : t = (true, true, true, true).
Proof. reflexivity. Qed.

Definition bad : t = (true, false, false, false) :=
  @eq_refl _ (true, false, false, false) <: t = (true, false, false, false).

Lemma bad_tac : t = (true, false, false, false).
Proof. vm_compute. reflexivity. Qed.

Lemma absurd : False.
Proof. pose proof (eq_trans (eq_sym good) bad) as H. discriminate H. Qed.

Print Assumptions absurd.  (* Closed under the global context *)
