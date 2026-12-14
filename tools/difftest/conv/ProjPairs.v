(** Differential test of the conversion test (scripts/convdiff.sh,
    scripts/conv3diff.sh) on primitive projections: [Zproj] zippers of
    [whd_accu] (a projection stuck on an accumulator, compared by index,
    vconv.ml:192-194), projections of constructors (reduced by PROJ before
    the comparison), projections under other frames (applied, matched).
    There is no eta for records in [Vconv]: a record against the
    constructor of its projections is not convertible for the VM. Every
    pair is well typed and the two terms have the same type. *)

Declare ML Module "vmc.difftest-plugin".

Set Primitive Projections.

Record pair (A B : Type) := mkpair { pfst : A; psnd : B }.
Arguments mkpair {A B}.
Arguments pfst {A B}.
Arguments psnd {A B}.

Record wrap := mkwrap { unwrap : pair nat (pair bool nat) }.

(** * Convertible *)

VMCConv "proj_same" (fun p : pair nat nat => p.(pfst)) with (fun p : pair nat nat => p.(pfst)).
VMCConv "proj_beta" (fun p : pair nat nat => p.(psnd))
  with (fun p : pair nat nat => (fun q : pair nat nat => q.(psnd)) p).
VMCConv "proj_ctor" (fun n : nat => (mkpair n true).(pfst)) with (fun n : nat => n).
VMCConv "proj_nested" (fun w : wrap => w.(unwrap).(psnd).(pfst))
  with (fun w : wrap => w.(unwrap).(psnd).(pfst)).
VMCConv "proj_applied" (fun p : pair (nat -> nat) nat => p.(pfst) p.(psnd))
  with (fun p : pair (nat -> nat) nat => p.(pfst) ((fun x => x) p.(psnd))).
VMCConv "proj_matched" (fun p : pair bool nat => if p.(pfst) then p.(psnd) else 0)
  with (fun p : pair bool nat => if p.(pfst) then p.(psnd) else 0).
VMCConv "proj_eta_fun" (fun p : pair (nat -> nat) nat => p.(pfst))
  with (fun p : pair (nat -> nat) nat => fun x : nat => p.(pfst) x).

(** * Not convertible *)

VMCConv "proj_index" (fun p : pair nat nat => p.(pfst)) with (fun p : pair nat nat => p.(psnd)).
VMCConv "proj_vs_var" (fun (n : nat) (p : pair nat nat) => p.(pfst))
  with (fun (n : nat) (p : pair nat nat) => n).
VMCConv "proj_nested_index" (fun w : wrap => w.(unwrap).(psnd).(psnd))
  with (fun w : wrap => w.(unwrap).(pfst)).
VMCConv "proj_record_eta" (fun p : pair nat nat => p)
  with (fun p : pair nat nat => mkpair p.(pfst) p.(psnd)).

VMCConvSummary.
