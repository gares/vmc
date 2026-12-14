(** Differential test, corpus 6: primitive projections ([Lproj], PROJ).
    The code of [p.(f)] is the code of [p] followed by [PROJ i], [i] the
    index of the field ([Kproj (Projection.Repr.arg p)]); on an
    accumulator PROJ builds the [ATOM_PROJ_TAG] atom. *)

Declare ML Module "vmc.difftest-plugin".

Set Primitive Projections.

Record pair (A B : Type) := mkpair { pfst : A; psnd : B }.
Arguments mkpair {A B}.
Arguments pfst {A B}.
Arguments psnd {A B}.

Record triple := mktriple { t1 : nat; t2 : bool; t3 : nat -> nat }.

Record wrap := mkwrap { unwrap : pair nat (pair bool nat) }.

(** Projections of constructors: a block, then PROJ. *)
VMCDiff "proj_fst_ctor" ((mkpair 0 true).(pfst)).
VMCDiff "proj_snd_ctor" ((mkpair 0 true).(psnd)).
VMCDiff "proj_triple" (fun n : nat => (mktriple n false S).(t1)).
VMCDiff "proj_triple3" (fun n : nat => (mktriple n false S).(t3) n).

(** Projections of variables: in a function body, and of the free
    variables of open terms (accumulators). *)
VMCDiff "proj_var" (fun p : pair nat bool => p.(psnd)).
VMCDiff "proj_var2" (fun p : pair nat bool => (p.(psnd), p.(pfst))).
VMCDiffOpen 1 "proj_open" (fun p : pair nat bool => p.(pfst)).
VMCDiffOpen 1 "proj_open_app" (fun t : triple => t.(t3) t.(t1)).

(** Nested projections, projections in arguments and continuations. *)
VMCDiff "proj_nested" (fun w : wrap => w.(unwrap).(psnd).(pfst)).
VMCDiff "proj_arg" (fun (f : nat -> nat) (p : pair nat nat) => f p.(pfst)).
VMCDiff "proj_tail" (fun (p : pair (nat -> nat) nat) => p.(pfst) p.(psnd)).
VMCDiff "proj_match" (fun (b : bool) (p : pair nat nat) =>
  if b then p.(pfst) else p.(psnd)).
VMCDiff "proj_of_match" (fun (b : bool) (p q : pair nat nat) =>
  (if b then p else q).(psnd)).
VMCDiff "proj_let" (fun p : pair nat nat => let x := p.(pfst) in (x, p.(psnd))).

(** In a fixpoint. *)
VMCDiff "proj_fix" (fix firsts (l : list (pair nat bool)) : list nat :=
  match l with nil => nil | cons p l => cons p.(pfst) (firsts l) end).

(** Computed: [vm_compute] of closed projections. *)
VMCDiff "proj_closed" ((mkpair (mkpair 1 2) 3).(pfst).(psnd)).
