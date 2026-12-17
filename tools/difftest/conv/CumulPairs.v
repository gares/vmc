(** Differential test of the conversion test (scripts/convdiff.sh): pairs
    for the conversion problem CUMUL (subtyping). Every pair of the corpus
    is run for both problems, CONV and CUMUL; the pairs of this file are
    those whose answers differ, or would differ if the problem were
    threaded wrongly: [Vconv] keeps CUMUL only at the top, in the codomain
    of a product and at a sort; the domain of a product, the body of a
    function, an argument, a field of a block, the return type and the
    branches of a stuck match are compared for CONV.

    In a pair [t1 with t2], CUMUL asks whether [t1 <= t2]. The universes
    are monomorphic: [lo < hi < top], and [un] is related to nothing but
    [top]. Both terms of a pair are types, or have the same type, unless
    said otherwise. *)

Declare ML Module "vmc.difftest-plugin".

Universe lo hi un top.
Constraint lo < hi.
Constraint hi < top.
Constraint un < top.

Inductive box (A : Type@{top}) : Type@{top} := Box (a : A).
Inductive wrap : Type := Wrap (T : Type@{top}).

(** * Sorts: CONV rejects; CUMUL accepts one way and rejects the other *)
VMCConv "cumul_prop_set" Prop with Set.
VMCConv "cumul_set_prop" Set with Prop.
VMCConv "cumul_prop_type" Prop with Type@{lo}.
VMCConv "cumul_type_prop" Type@{lo} with Prop.
VMCConv "cumul_set_type" Set with Type@{lo}.
VMCConv "cumul_type_set" Type@{lo} with Set.
VMCConv "cumul_lo_hi" Type@{lo} with Type@{hi}.
VMCConv "cumul_hi_lo" Type@{hi} with Type@{lo}.
VMCConv "cumul_lo_top" Type@{lo} with Type@{top}.
VMCConv "cumul_top_lo" Type@{top} with Type@{lo}.
(** Algebraic universes. *)
VMCConv "cumul_succ_le" Type@{lo+1} with Type@{hi}.
VMCConv "cumul_succ_ge" Type@{hi} with Type@{lo+1}.
VMCConv "cumul_succ_top" Type@{hi+1} with Type@{top}.
VMCConv "cumul_max_le" Type@{max(lo,un)} with Type@{top}.
VMCConv "cumul_max_ge" Type@{top} with Type@{max(lo,un)}.
VMCConv "cumul_le_max" Type@{lo} with Type@{max(lo,un)}.
VMCConv "cumul_max_gt" Type@{max(lo,un)} with Type@{lo}.
(** Unrelated universes: rejected both ways. *)
VMCConv "cumul_lo_un" Type@{lo} with Type@{un}.
VMCConv "cumul_un_lo" Type@{un} with Type@{lo}.
(** The same sort: accepted for both problems. *)
VMCConv "cumul_refl" Type@{lo} with Type@{lo}.
(** [SProp] is below nothing. *)
VMCConv "cumul_sprop_prop" SProp with Prop.
VMCConv "cumul_sprop_set" SProp with Set.
VMCConv "cumul_sprop_type" SProp with Type@{lo}.
VMCConv "cumul_prop_sprop" Prop with SProp.
(** A sort reached by reduction is still compared for CUMUL. *)
VMCConv "cumul_beta" ((fun T : Type@{top} => T) Type@{lo}) with Type@{hi}.
VMCConv "cumul_beta_rev" ((fun T : Type@{top} => T) Type@{hi}) with Type@{lo}.
VMCConv "cumul_iota"
  (match true return Type@{top} with true => Type@{lo} | false => nat end) with Type@{hi}.
VMCConv "cumul_iota_rev"
  (match true return Type@{top} with true => Type@{hi} | false => nat end) with Type@{lo}.
VMCConv "cumul_iota_both"
  (match true return Type@{top} with true => Prop | false => nat end)
  with (match false return Type@{top} with true => nat | false => Set end).

(** * Products: the codomain is compared for CUMUL *)
VMCConv "cumul_cod_prop_type" (nat -> Prop) with (nat -> Type@{lo}).
VMCConv "cumul_cod_type_prop" (nat -> Type@{lo}) with (nat -> Prop).
VMCConv "cumul_cod_prop_set" (nat -> Prop) with (nat -> Set).
VMCConv "cumul_cod_set_prop" (nat -> Set) with (nat -> Prop).
VMCConv "cumul_cod_set_type" (nat -> Set) with (nat -> Type@{lo}).
VMCConv "cumul_cod_lo_hi" (nat -> Type@{lo}) with (nat -> Type@{hi}).
VMCConv "cumul_cod_hi_lo" (nat -> Type@{hi}) with (nat -> Type@{lo}).
VMCConv "cumul_cod_un" (nat -> Type@{lo}) with (nat -> Type@{un}).
VMCConv "cumul_cod_dep" (forall A : Set, A -> Type@{lo}) with (forall A : Set, A -> Type@{hi}).
VMCConv "cumul_cod_dep_rev" (forall A : Set, A -> Type@{hi}) with (forall A : Set, A -> Type@{lo}).
(** Nested products. *)
VMCConv "cumul_cod_nested" (nat -> bool -> Type@{lo}) with (nat -> bool -> Type@{hi}).
VMCConv "cumul_cod_nested_rev" (nat -> bool -> Type@{hi}) with (nat -> bool -> Type@{lo}).
VMCConv "cumul_cod_nested3" (nat -> bool -> unit -> Prop) with (nat -> bool -> unit -> Type@{hi}).
VMCConv "cumul_cod_nested3_rev" (nat -> bool -> unit -> Type@{hi}) with (nat -> bool -> unit -> Prop).
VMCConv "cumul_cod_nested_sorts" (Type@{lo} -> Type@{lo} -> Type@{lo}) with (Type@{lo} -> Type@{lo} -> Type@{hi}).
(** A product reached by reduction. *)
VMCConv "cumul_cod_beta" ((fun T : Type@{top} => nat -> T) Type@{lo}) with (nat -> Type@{hi}).
VMCConv "cumul_cod_beta_rev" ((fun T : Type@{top} => nat -> T) Type@{hi}) with (nat -> Type@{lo}).
(** A codomain that reduces to a sort. *)
VMCConv "cumul_cod_redex" (nat -> (fun T : Type@{top} => T) Type@{lo}) with (nat -> Type@{hi}).
VMCConv "cumul_cod_iota"
  (nat -> match true return Type@{top} with true => Type@{lo} | false => nat end) with (nat -> Type@{hi}).

(** * Products: the domains are compared for CONV *)
VMCConv "cumul_dom_lo_hi" (Type@{lo} -> nat) with (Type@{hi} -> nat).
VMCConv "cumul_dom_hi_lo" (Type@{hi} -> nat) with (Type@{lo} -> nat).
VMCConv "cumul_dom_prop_type" (Prop -> nat) with (Type@{lo} -> nat).
VMCConv "cumul_dom_type_prop" (Type@{lo} -> nat) with (Prop -> nat).
VMCConv "cumul_dom_set_type" (Set -> nat) with (Type@{lo} -> nat).
VMCConv "cumul_dom_both" (Type@{lo} -> Type@{lo}) with (Type@{hi} -> Type@{hi}).
VMCConv "cumul_dom_same_cod" (Type@{lo} -> Type@{lo}) with (Type@{lo} -> Type@{hi}).
VMCConv "cumul_dom_inner" (nat -> Type@{lo} -> nat) with (nat -> Type@{hi} -> nat).
VMCConv "cumul_dom_inner_rev" (nat -> Type@{hi} -> nat) with (nat -> Type@{lo} -> nat).
(** The domain is itself a product: its codomain is in a CONV position. *)
VMCConv "cumul_dom_prod" ((nat -> Type@{lo}) -> nat) with ((nat -> Type@{hi}) -> nat).
VMCConv "cumul_dom_prod_rev" ((nat -> Type@{hi}) -> nat) with ((nat -> Type@{lo}) -> nat).
VMCConv "cumul_dom_prod_cod" ((nat -> Type@{lo}) -> Type@{lo}) with ((nat -> Type@{lo}) -> Type@{hi}).

(** * A sort under a lambda: CONV *)
(** The two functions do not have the same type ([nat -> Type@{lo+1}] and
    [nat -> Type@{hi+1}]). *)
VMCConv "cumul_lam" (fun n : nat => Type@{lo}) with (fun n : nat => Type@{hi}).
VMCConv "cumul_lam_rev" (fun n : nat => Type@{hi}) with (fun n : nat => Type@{lo}).
(** The same at a common type. *)
VMCConv "cumul_lam_typed"
  ((fun f : nat -> Type@{top} => f) (fun n : nat => Type@{lo}))
  with ((fun f : nat -> Type@{top} => f) (fun n : nat => Type@{hi})).
VMCConv "cumul_lam_typed_rev"
  ((fun f : nat -> Type@{top} => f) (fun n : nat => Type@{hi}))
  with ((fun f : nat -> Type@{top} => f) (fun n : nat => Type@{lo})).
VMCConv "cumul_lam_prop_set"
  ((fun f : nat -> Type@{top} => f) (fun n : nat => Prop))
  with ((fun f : nat -> Type@{top} => f) (fun n : nat => Set)).
VMCConv "cumul_lam_prod"
  ((fun f : nat -> Type@{top} => f) (fun n : nat => bool -> Type@{lo}))
  with ((fun f : nat -> Type@{top} => f) (fun n : nat => bool -> Type@{hi})).
VMCConv "cumul_lam_same"
  ((fun f : nat -> Type@{top} => f) (fun n : nat => Type@{lo}))
  with ((fun f : nat -> Type@{top} => f) (fun n : nat => (fun T : Type@{top} => T) Type@{lo})).

(** * A sort in an argument position: CONV *)
(** Argument of a variable (an accumulator), in a codomain. *)
VMCConv "cumul_arg_var"
  (forall F : Type@{top} -> Type@{top}, F Type@{lo}) with (forall F : Type@{top} -> Type@{top}, F Type@{hi}).
VMCConv "cumul_arg_var_rev"
  (forall F : Type@{top} -> Type@{top}, F Type@{hi}) with (forall F : Type@{top} -> Type@{top}, F Type@{lo}).
VMCConv "cumul_arg_var_prop_set"
  (forall F : Type@{top} -> Type@{top}, F Prop) with (forall F : Type@{top} -> Type@{top}, F Set).
VMCConv "cumul_arg_var_same"
  (forall F : Type@{top} -> Type@{top}, F Type@{lo}) with (forall F : Type@{top} -> Type@{top}, F Type@{lo}).
VMCConv "cumul_arg_var_prod"
  (forall F : Type@{top} -> Type@{top}, F (nat -> Type@{lo}))
  with (forall F : Type@{top} -> Type@{top}, F (nat -> Type@{hi})).
(** Argument of an inductive type. *)
VMCConv "cumul_arg_ind" (box Type@{lo}) with (box Type@{hi}).
VMCConv "cumul_arg_ind_rev" (box Type@{hi}) with (box Type@{lo}).
VMCConv "cumul_arg_ind_prop_set" (box Prop) with (box Set).
VMCConv "cumul_arg_ind_same" (box Type@{lo}) with (box Type@{lo}).
VMCConv "cumul_arg_ind_cod" (nat -> box Type@{lo}) with (nat -> box Type@{hi}).
(** Field of a constructor block. *)
VMCConv "cumul_arg_ctor" (Wrap Type@{lo}) with (Wrap Type@{hi}).
VMCConv "cumul_arg_ctor_rev" (Wrap Type@{hi}) with (Wrap Type@{lo}).
VMCConv "cumul_arg_ctor_prop_set" (Wrap Prop) with (Wrap Set).
VMCConv "cumul_arg_ctor_same" (Wrap Type@{lo}) with (Wrap Type@{lo}).
VMCConv "cumul_arg_ctor_prod" (Wrap (nat -> Type@{lo})) with (Wrap (nat -> Type@{hi})).

(** * A sort in a branch or in the return type of a stuck match: CONV *)
VMCConv "cumul_branch"
  (forall b : bool, match b return Type@{top} with true => Type@{lo} | false => nat end)
  with (forall b : bool, match b return Type@{top} with true => Type@{hi} | false => nat end).
VMCConv "cumul_branch_rev"
  (forall b : bool, match b return Type@{top} with true => Type@{hi} | false => nat end)
  with (forall b : bool, match b return Type@{top} with true => Type@{lo} | false => nat end).
VMCConv "cumul_branch_prop_set"
  (forall b : bool, match b return Type@{top} with true => Prop | false => nat end)
  with (forall b : bool, match b return Type@{top} with true => Set | false => nat end).
VMCConv "cumul_branch_second"
  (forall b : bool, match b return Type@{top} with true => nat | false => Type@{lo} end)
  with (forall b : bool, match b return Type@{top} with true => nat | false => Type@{hi} end).
VMCConv "cumul_branch_same"
  (forall b : bool, match b return Type@{top} with true => Type@{lo} | false => nat end)
  with (forall b : bool, match b return Type@{top} with true => Type@{lo} | false => nat end).
VMCConv "cumul_branch_prod"
  (forall b : bool, match b return Type@{top} with true => nat -> Type@{lo} | false => nat end)
  with (forall b : bool, match b return Type@{top} with true => nat -> Type@{hi} | false => nat end).
(** A branch with an argument. *)
VMCConv "cumul_branch_arg"
  (forall o : option nat, match o return Type@{top} with Some _ => Type@{lo} | None => nat end)
  with (forall o : option nat, match o return Type@{top} with Some _ => Type@{hi} | None => nat end).
(** The match under a lambda, at a common type. *)
VMCConv "cumul_branch_lam"
  (fun b : bool => match b return Type@{top} with true => Type@{lo} | false => nat end)
  with (fun b : bool => match b return Type@{top} with true => Type@{hi} | false => nat end).
(** The return types differ by cumulativity and the branches are equal:
    the two matches do not have the same type. *)
VMCConv "cumul_return"
  (fun b : bool => match b return Type@{hi} with true => nat | false => bool end)
  with (fun b : bool => match b return Type@{top} with true => nat | false => bool end).

VMCConvSummary.
