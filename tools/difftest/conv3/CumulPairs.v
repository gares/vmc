(** Word-level differential test of the conversion test
    (scripts/conv3diff.sh): pairs for the conversion problem. [VMCCumul]
    compares a pair for cumulativity (CUMUL: the first term a subtype of the
    second), as [Vconv.vm_conv_gen CUMUL] does; the script runs every pair
    for conversion (CONV) too. [Vconv] keeps the problem at the head of the
    two values and through the codomains of products; everywhere else
    (domains of products, bodies of functions, arguments, fields of blocks,
    branches of matches) it compares in CONV. Each pair says what Rocq
    answers in CUMUL, and in CONV when the answers differ.

    The universes are monomorphic: [i < j < m], [i <= l], and [k] related
    to none of them. Every term of a pair is a type, unless said
    otherwise. *)

Declare ML Module "vmc-conv3.plugin".

Universes i j k l m.
Constraint i < j.
Constraint j < m.
Constraint i <= l.

Inductive vec (A : Set) : nat -> Set :=
| vnil : vec A O
| vcons (a : A) (n : nat) (v : vec A n) : vec A (S n).
Inductive box (A : Type@{m}) : Type@{m} := mkbox (a : A).
Axiom F : Type@{j} -> Type@{j}.
Axiom b0 : bool.
Definition TypeI : Type@{j} := Type@{i}.

(** * Two sorts at the head *)

(** Accepted in CUMUL, rejected in CONV: [Prop <= Set <= Type@{i}],
    [Type@{i} <= Type@{j}] ([i < j]), [Type@{i} <= Type@{l}] ([i <= l]). *)
VMCCumul "cumul_prop_set" Prop with Set.
VMCCumul "cumul_prop_type" Prop with Type@{i}.
VMCCumul "cumul_set_type" Set with Type@{i}.
VMCCumul "cumul_type_lt" Type@{i} with Type@{j}.
VMCCumul "cumul_type_le" Type@{i} with Type@{l}.
VMCCumul "cumul_type_lt_trans" Type@{i} with Type@{m}.
(** The other direction: rejected in CUMUL and in CONV. *)
VMCCumul "cumul_set_prop" Set with Prop.
VMCCumul "cumul_type_prop" Type@{i} with Prop.
VMCCumul "cumul_type_set" Type@{i} with Set.
VMCCumul "cumul_type_gt" Type@{j} with Type@{i}.
VMCCumul "cumul_type_ge" Type@{l} with Type@{i}.
(** Unrelated universes: rejected both ways. *)
VMCCumul "cumul_type_unrelated" Type@{i} with Type@{k}.
VMCCumul "cumul_type_unrelated_rev" Type@{k} with Type@{i}.
(** Equal sorts: accepted in CUMUL and in CONV. *)
VMCCumul "cumul_type_same" Type@{i} with Type@{i}.
VMCCumul "cumul_set_same" Set with Set.
(** [SProp] is below no other sort, and no other sort is below it. *)
VMCCumul "cumul_sprop_same" SProp with SProp.
VMCCumul "cumul_sprop_type" SProp with Type@{i}.
VMCCumul "cumul_sprop_prop" SProp with Prop.
VMCCumul "cumul_prop_sprop" Prop with SProp.
(** Sorts that are computed: a beta-redex, a constant. Accepted in CUMUL,
    rejected in CONV; the last one rejected in both. *)
VMCCumul "cumul_sort_beta" ((fun x : nat => Set) 0) with ((fun T : Type@{m} => T) Type@{i}).
VMCCumul "cumul_sort_const" TypeI with Type@{j}.
VMCCumul "cumul_sort_const_rev" Type@{j} with TypeI.

(** * Products: the codomain keeps the problem *)

(** Accepted in CUMUL, rejected in CONV. *)
VMCCumul "cumul_prod_cod_prop_type" (nat -> Prop) with (nat -> Type@{i}).
VMCCumul "cumul_prod_cod_set_type" (nat -> Set) with (nat -> Type@{i}).
VMCCumul "cumul_prod_cod_type_lt" (nat -> Type@{i}) with (nat -> Type@{j}).
(** Rejected in CUMUL (and in CONV). *)
VMCCumul "cumul_prod_cod_type_prop" (nat -> Type@{i}) with (nat -> Prop).
VMCCumul "cumul_prod_cod_type_gt" (nat -> Type@{j}) with (nat -> Type@{i}).
VMCCumul "cumul_prod_cod_unrelated" (nat -> Type@{i}) with (nat -> Type@{k}).
(** Accepted in both: equal codomains. *)
VMCCumul "cumul_prod_cod_same" (nat -> Type@{i}) with (nat -> Type@{i}).
(** Nested products: the problem goes through every codomain. Accepted in
    CUMUL, rejected in CONV; the [_rev] pairs rejected in both. *)
VMCCumul "cumul_prod_nested" (nat -> bool -> Set) with (nat -> bool -> Type@{i}).
VMCCumul "cumul_prod_nested_rev" (nat -> bool -> Type@{i}) with (nat -> bool -> Set).
VMCCumul "cumul_prod_nested3" (nat -> bool -> nat -> Prop) with (nat -> bool -> nat -> Type@{j}).
VMCCumul "cumul_prod_dep" (forall n : nat, vec bool n -> Set) with (forall n : nat, vec bool n -> Type@{i}).
VMCCumul "cumul_prod_dep_rev" (forall n : nat, vec bool n -> Type@{i}) with (forall n : nat, vec bool n -> Set).
VMCCumul "cumul_prod_poly" (forall A : Set, A -> Set) with (forall A : Set, A -> Type@{i}).
(** A codomain that is not a sort: compared as in CONV. Accepted,
    rejected. *)
VMCCumul "cumul_prod_cod_ind" (nat -> nat) with (nat -> (fun T : Set => T) nat).
VMCCumul "cumul_prod_cod_ind_neq" (nat -> nat) with (nat -> bool).

(** * Products: the domains are compared in CONV *)

(** Rejected in CUMUL although the domains are sorts related by
    cumulativity, in either direction. *)
VMCCumul "cumul_prod_dom" (Set -> nat) with (Type@{i} -> nat).
VMCCumul "cumul_prod_dom_rev" (Type@{i} -> nat) with (Set -> nat).
VMCCumul "cumul_prod_dom_cod" (Set -> Set) with (Type@{i} -> Type@{i}).
VMCCumul "cumul_prod_dom_type" (Type@{i} -> Type@{i}) with (Type@{j} -> Type@{j}).
(** The same domain, related codomains: accepted in CUMUL only. *)
VMCCumul "cumul_prod_dom_same" (Set -> Set) with (Set -> Type@{i}).
(** A domain that is a product with related codomains, and the domain of
    an inner product: rejected. *)
VMCCumul "cumul_prod_dom_prod" ((nat -> Set) -> nat) with ((nat -> Type@{i}) -> nat).
VMCCumul "cumul_prod_inner_dom" (nat -> Set -> nat) with (nat -> Type@{i} -> nat).
VMCCumul "cumul_prod_inner_dom_cod" (nat -> Set -> Set) with (nat -> Type@{i} -> Type@{i}).
(** A product against a sort: rejected. *)
VMCCumul "cumul_prod_sort" (nat -> Set) with Type@{i}.

(** * CONV positions: unequal sorts are rejected in CUMUL too *)

(** Under a lambda (the two terms are functions, not types). *)
VMCCumul "cumul_lambda" (fun x : nat => Set) with (fun x : nat => Type@{i}).
VMCCumul "cumul_lambda_prod" (fun x : nat => nat -> Set) with (fun x : nat => nat -> Type@{i}).
VMCCumul "cumul_lambda_same" (fun x : nat => Type@{i}) with (fun x : nat => Type@{i}).
(** In an argument: of an axiom, of an inductive type, of a variable (in
    the codomain of a product, where the head is compared in CUMUL). *)
VMCCumul "cumul_arg_axiom" (F Set) with (F Type@{i}).
VMCCumul "cumul_arg_axiom_same" (F Type@{i}) with (F Type@{i}).
VMCCumul "cumul_arg_ind" (box Set) with (box Type@{i}).
VMCCumul "cumul_arg_ind_same" (box Type@{i}) with (box Type@{i}).
VMCCumul "cumul_arg_var" (forall f : Type@{j} -> Type@{j}, f Set) with (forall f : Type@{j} -> Type@{j}, f Type@{i}).
VMCCumul "cumul_arg_var_same" (forall f : Type@{j} -> Type@{j}, f Set) with (forall f : Type@{j} -> Type@{j}, f Set).
(** In a field of a block (the two terms are constructors, not types). *)
VMCCumul "cumul_block_field" (mkbox Type@{j} Set) with (mkbox Type@{j} Type@{i}).
VMCCumul "cumul_block_field_same" (mkbox Type@{j} Set) with (mkbox Type@{j} Set).
(** In the branches of a stuck match: on an axiom at the head, and on a
    variable in the codomain of a product. *)
VMCCumul "cumul_branch" (match b0 return Type@{j} with true => Set | false => Set end)
  with (match b0 return Type@{j} with true => Type@{i} | false => Type@{i} end).
VMCCumul "cumul_branch_one" (match b0 return Type@{j} with true => Set | false => Type@{i} end)
  with (match b0 return Type@{j} with true => Type@{i} | false => Type@{i} end).
VMCCumul "cumul_branch_same" (match b0 return Type@{j} with true => Set | false => Type@{i} end)
  with (match b0 return Type@{j} with true => Set | false => Type@{i} end).
VMCCumul "cumul_branch_prod" (forall b : bool, match b return Type@{j} with true => Set | false => Set end)
  with (forall b : bool, match b return Type@{j} with true => Type@{i} | false => Type@{i} end).
(** A match that reduces gives its branch to the head: accepted in CUMUL
    only. *)
VMCCumul "cumul_branch_iota" (match true return Type@{j} with true => Set | false => nat end)
  with (match false return Type@{j} with true => nat | false => Type@{i} end).

(** * Not sorts: CUMUL is CONV *)

VMCCumul "cumul_ind" nat with nat.
VMCCumul "cumul_ind_neq" nat with bool.
VMCCumul "cumul_ind_sort" nat with Set.
VMCCumul "cumul_ind_applied" (vec bool 2) with (vec bool (S (S O))).

VMCConvSummary.
