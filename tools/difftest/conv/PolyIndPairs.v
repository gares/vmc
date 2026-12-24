(** Differential test of the conversion test (scripts/convdiff.sh,
    scripts/conv3diff.sh) on non-cumulative universe-polymorphic inductive
    types: an inductive type is the accumulator [Aind] applied to its
    instance, compared for equality in the constraints ([Vconv]'s
    [convert_inductives] with no variance), whatever the number of
    arguments; constructors and matches carry no instance. [h = g < w];
    [x] and [y] are unrelated to each other and to [g]. A pair of terms of
    different types is flagged: the VM compares terms of the same type. *)

Declare ML Module "vmc.difftest-plugin".

Universe g h w x y.
Constraint g < w.
Constraint h = g.

Polymorphic Inductive pbox@{u} (A : Type@{u}) : Type@{u} := PBox (a : A).
Polymorphic Inductive pw@{u} : Type@{u} := PW.
Polymorphic Inductive pI@{u} : Type@{u+1} := pI0 | pI1 (T : Type@{u}).
Polymorphic Inductive plist@{u} (A : Type@{u}) : Type@{u} := pnil | pcons (a : A) (l : plist A).
#[projections(primitive)]
Polymorphic Record prec@{u} (A : Type@{u}) : Type@{u} := PR { pr1 : A; pr2 : nat }.
Arguments pr1 {A}.
Arguments pr2 {A}.
Polymorphic Cumulative Inductive cbox@{u} (A : Type@{u}) : Type@{u} := CBox (a : A).

Polymorphic Definition punbox@{u} (A : Type@{u}) (b : pbox@{u} A) : A :=
  match b with PBox _ a => a end.
Polymorphic Definition pkind@{u v | u < v} (A : Type@{u}) (b : pbox@{u} A) : Type@{v} :=
  match b return Type@{v} with PBox _ _ => Type@{u} end.
Polymorphic Definition pboxf@{u} : Type@{u} -> Type@{u} := pbox@{u}.
Polymorphic Definition pbox_ty@{u v | u < v} : Type@{v} := pbox@{v} Type@{u}.
Polymorphic Fixpoint plen@{u} (A : Type@{u}) (l : plist@{u} A) : nat :=
  match l with pnil _ => 0 | pcons _ _ l => S (plen A l) end.

(** The inductive type, applied, partially applied and alone. *)
VMCConv "ind_same" (pbox@{Set} nat) with (pbox@{Set} nat).
VMCConv "ind_same_g" (pbox@{g} nat) with (pbox@{g} nat).
VMCConv "ind_constrained" (pbox@{g} nat) with (pbox@{h} nat).
VMCConv "ind_diff_set" (pbox@{Set} nat) with (pbox@{g} nat).
VMCConv "ind_diff_w" (pbox@{g} nat) with (pbox@{w} nat).
VMCConv "ind_diff_w_rev" (pbox@{w} nat) with (pbox@{g} nat).
VMCConv "ind_unrelated" (pbox@{x} nat) with (pbox@{y} nat).
VMCConv "ind_args_diff" (pbox@{g} nat) with (pbox@{g} bool).
VMCConv "ind_head" (@pbox@{g}) with (@pbox@{h}).
VMCConv "ind_head_diff" (@pbox@{g}) with (@pbox@{w}).
VMCConv "ind_head_unrelated" (@pbox@{x}) with (@pbox@{y}).
VMCConv "ind_noarg" pw@{g} with pw@{h}.
VMCConv "ind_noarg_unrelated" pw@{x} with pw@{y}.
VMCConv "ind_noarg_set" pw@{x} with pw@{Set}.
VMCConv "ind_noarg_set_rev" pw@{Set} with pw@{x}.
VMCConv "ind_nested" (pbox@{g} (pbox@{g} nat)) with (pbox@{h} (pbox@{h} nat)).
VMCConv "ind_nested_diff" (pbox@{w} (pbox@{g} nat)) with (pbox@{w} (pbox@{w} nat)).
VMCConv "ind_prod" (pbox@{g} nat -> nat) with (pbox@{h} nat -> nat).
VMCConv "ind_prod_codom" (nat -> pw@{g}) with (nat -> pw@{w}).
VMCConv "ind_under" (fun X : Type@{g} => pbox@{g} X) with (fun X : Type@{g} => pbox@{h} X).
VMCConv "ind_under_diff" (fun X : Set => pbox@{g} X) with (fun X : Set => pbox@{w} X).

(** Inside polymorphic bodies: the identity instance, a bound
    non-identity instance, against the closed inductive type. *)
VMCConv "body_alias" (pboxf@{g} nat) with (pbox@{g} nat).
VMCConv "body_alias_inst" (pboxf@{g} nat) with (pboxf@{h} nat).
VMCConv "body_alias_diff" (pboxf@{g} nat) with (pboxf@{w} nat).
VMCConv "body_alias_head" pboxf@{g} with (@pbox@{h}).
VMCConv "body_bound" pbox_ty@{Set g} with (pbox@{g} Set).
VMCConv "body_bound_inst" pbox_ty@{Set g} with pbox_ty@{Set h}.
VMCConv "body_bound_diff" pbox_ty@{Set g} with pbox_ty@{Set w}.
VMCConv "body_bound_arg_diff" pbox_ty@{Set w} with pbox_ty@{g w}.

(** Constructors: blocks without instance. Fully applied at equal
    instances; partially applied (closures, compared by eta); at
    different instances (different types: flagged). *)
VMCConv "ctor_same" (PBox@{g} nat 0) with (PBox@{h} nat 0).
VMCConv "ctor_args_diff" (PBox@{g} nat 0) with (PBox@{h} nat 1).
VMCConv "ctor_diff_inst" (PBox@{Set} nat 0) with (PBox@{g} nat 0).
VMCConv "ctor_part" (PBox@{g} nat) with (PBox@{h} nat).
VMCConv "ctor_part_eta" (PBox@{g} nat) with (fun a : nat => PBox@{h} nat a).
VMCConv "ctor_head" (@PBox@{g}) with (@PBox@{h}).
VMCConv "ctor_type_arg" (pI1@{g} nat) with (pI1@{h} nat).
VMCConv "ctor_type_arg_diff" (pI1@{g} nat) with (pI1@{g} bool).
VMCConv "ctor_const" pI0@{g} with pI0@{h}.
VMCConv "ctor_const_diff_inst" pI0@{g} with pI0@{w}.
VMCConv "ctor_list" (pcons@{g} nat 0 (pnil@{g} nat)) with (pcons@{h} nat 0 (pnil@{h} nat)).
VMCConv "ctor_nested_type" (PBox@{w} Type@{g} (pbox@{g} nat)) with (PBox@{w} Type@{g} (pbox@{h} nat)).
VMCConv "ctor_nested_type_diff" (PBox@{w} Type@{g} (pbox@{g} nat)) with (PBox@{w} Type@{g} (pbox@{Set} nat)).

(** Matches: reduced, and stuck at different but equal instances. *)
VMCConv "match_red" (punbox@{g} nat (PBox@{g} nat 0)) with 0.
VMCConv "match_red_inst" (punbox@{g} nat (PBox@{g} nat 0)) with (punbox@{h} nat (PBox@{h} nat 0)).
VMCConv "match_sort" (pkind@{g w} nat (PBox@{g} nat 0)) with Type@{g}.
VMCConv "match_sort_h" (pkind@{g w} nat (PBox@{g} nat 0)) with Type@{h}.
VMCConv "match_sort_diff" (pkind@{g w} nat (PBox@{g} nat 0)) with Type@{w}.
VMCConv "match_stuck" (fun b : pbox@{g} nat => punbox@{g} nat b)
  with (fun b : pbox@{h} nat => punbox@{h} nat b).
VMCConv "match_stuck_direct" (fun b : pbox@{g} nat => match b with PBox _ a => a end)
  with (fun b : pbox@{h} nat => match b with PBox _ a => a end).
VMCConv "match_stuck_mixed" (fun b : pbox@{g} nat => punbox@{g} nat b)
  with (fun b : pbox@{h} nat => match b with PBox _ a => a end).
VMCConv "match_stuck_branch_diff" (fun b : pbox@{g} nat => match b with PBox _ a => a end)
  with (fun b : pbox@{h} nat => match b with PBox _ a => S a end).
VMCConv "match_stuck_sort" (fun b : pbox@{g} nat => pkind@{g w} nat b)
  with (fun b : pbox@{h} nat => pkind@{h w} nat b).
VMCConv "match_stuck_ret" (fun b : pbox@{g} nat => match b return Type@{w} with PBox _ _ => Type@{g} end)
  with (fun b : pbox@{h} nat => match b return Type@{w} with PBox _ _ => Type@{h} end).
VMCConv "match_stuck_ret_diff" (fun b : pbox@{g} nat => match b return Type@{w} with PBox _ _ => Type@{g} end)
  with (fun b : pbox@{h} nat => match b return Type@{w} with PBox _ _ => Set end).
VMCConv "fix_red" (plen@{g} nat (pcons@{g} nat 0 (pnil@{g} nat))) with 1.
VMCConv "fix_stuck" (fun l : plist@{g} nat => plen@{g} nat l)
  with (fun l : plist@{h} nat => plen@{h} nat l).
VMCConv "fix_stuck_cons" (fun l : plist@{g} nat => plen@{g} nat (pcons@{g} nat 0 l))
  with (fun l : plist@{h} nat => S (plen@{h} nat l)).

(** A polymorphic record with primitive projections. *)
VMCConv "rec_type" (prec@{g} nat) with (prec@{h} nat).
VMCConv "rec_type_diff" (prec@{g} nat) with (prec@{w} nat).
VMCConv "rec_proj_red" (PR@{g} nat 0 1).(pr1) with 0.
VMCConv "rec_proj_red_inst" (PR@{g} nat 0 1).(pr2) with (PR@{h} nat 2 1).(pr2).
VMCConv "rec_proj_stuck" (fun r : prec@{g} nat => r.(pr1)) with (fun r : prec@{h} nat => r.(pr1)).
VMCConv "rec_proj_stuck_diff" (fun r : prec@{g} nat => r.(pr1)) with (fun r : prec@{g} nat => r.(pr2)).
VMCConv "rec_ctor" (PR@{g} nat 0 1) with (PR@{h} nat 0 1).

(** A cumulative inductive type: outside the model (convdiff: SKIP;
    conv3diff: OUTSIDE, its accumulator is not decoded). *)
VMCConv "cumul_same" (cbox@{g} nat) with (cbox@{g} nat).
VMCConv "cumul_lt" (cbox@{g} nat) with (cbox@{w} nat).
VMCConv "cumul_head" (@cbox@{g}) with (@cbox@{w}).

VMCConvSummary.
