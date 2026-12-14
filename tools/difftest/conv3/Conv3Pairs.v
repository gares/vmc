(** Word-level differential test of the conversion test
    (scripts/conv3diff.sh): pairs aimed at the readers of the L3 model
    [conv3] (theories/Refine/ConvL3.v) on the words of real VM values:
    closures (partial applications built by GRAB, whose code starts with
    RESTART; closures with an environment; arities that differ), accumulators
    (applied variables, inductive types and sorts as atoms, stacks of
    different shapes), stuck matches (tail and non-tail annotations,
    switch records holding a stack, nested switch atoms, branches with
    arguments) and blocks holding closures. Constants are allowed here
    (unlike convdiff, which quotes terms to PCUIC): the VM evaluates them
    once, so both sides can share their values. Every pair is well typed and
    the two terms have the same type (or are both types) unless said
    otherwise. The corpus also runs under convdiff, where constants and
    axioms are SKIP. *)

Declare ML Module "vmc.difftest-plugin".

Inductive color : Set := Red | Green | Blue.
Inductive tree : Set := Leaf | Node (l : tree) (n : nat) (r : tree).
Inductive vec (A : Set) : nat -> Set :=
| vnil : vec A O
| vcons (a : A) (n : nat) (v : vec A n) : vec A (S n).
Arguments vnil {A}.
Arguments vcons {A} a n v.
Inductive mybool : Set := mytrue | myfalse.

(** Global values: the VM evaluates them once (closures and partial
    applications as heap blocks, shared by both sides). *)
Definition f3 : nat -> nat -> nat -> nat := fun x y z => x.
Definition f3_1 : nat -> nat -> nat := f3 1.
Definition f3_12 : nat -> nat := f3_1 2.
Definition pair_fun : (nat -> nat) * nat := (fun x => x, 1).
Definition two : nat := 2.
Axiom ax : nat.

(** * Closures *)

(** Partial applications: closures built by GRAB, code RESTART; GRAB n
    (closure_arity3: [4 + n - wosize]). *)
VMCConv "partial_app" (f3 1) with (fun y z : nat => 1).
VMCConv "partial_app_global" f3_1 with (fun y z : nat => 1).
VMCConv "partial_app_twice" f3_12 with (fun z : nat => 1).
VMCConv "partial_app_both" f3_1 with (f3 1).
VMCConv "partial_app_vs_partial" (f3 1) with (f3 1).
VMCConv "partial_app_neq" (f3 1) with (f3 2).
VMCConv "partial_app_neq_body" f3_12 with (fun z : nat => z).
(** Closures with an environment, arities that differ (min arity). *)
VMCConv "closure_env" (fun x : nat => fun y : nat => x) with (fun x y : nat => x).
VMCConv "closure_env_neq" (fun x : nat => fun y : nat => x) with (fun x y : nat => y).
VMCConv "closure_arity_3_1" (fun x y z : nat => (x, y, z)) with (fun x : nat => fun y : nat => fun z : nat => (x, y, z)).
VMCConv "closure_env_captured" (fun (x : nat) (b : bool) => fun y : nat => if b then x else y)
  with (fun (x : nat) (b : bool) (y : nat) => if b then x else y).
(** The same global closure on both sides (Vconv's physical equality
    shortcut; the model compares it structurally). *)
VMCConv "shared_global_closure" f3 with f3.
VMCConv "global_vs_lambda" f3 with (fun x y z : nat => x).
(** Blocks holding closures. *)
VMCConv "block_with_closure" pair_fun with (fun y : nat => y, 1).
VMCConv "block_with_closure_neq" pair_fun with (fun y : nat => 1, 1).
VMCConv "closure_list" (cons (fun x : nat => S x) (cons (fun x => x) nil))
  with (cons (fun y : nat => S y) (cons (fun y => y) nil)).
(** Eta: a closure against an accumulator, including a partial
    application and an accumulator with arguments. *)
VMCConv "eta_var" (fun f : nat -> nat => f) with (fun f : nat -> nat => fun x => f x).
VMCConv "eta_applied_var" (fun f : nat -> nat -> nat => f 1) with (fun f : nat -> nat -> nat => fun x => f 1 x).
VMCConv "eta_two" (fun f : nat -> nat -> nat => f) with (fun f : nat -> nat -> nat => fun x y => f x y).
VMCConv "eta_neq" (fun f : nat -> nat -> nat => f 1) with (fun f : nat -> nat -> nat => fun x => f x 1).
VMCConv "eta_partial_app" (fun f : nat -> nat -> nat => f3 (f 0 0))
  with (fun f : nat -> nat -> nat => fun y z : nat => f 0 0).

(** * Accumulators *)

(** Applied variables: the stack [Z3app], compared by number of
    arguments, then pairwise. *)
VMCConv "accu_args" (fun f : nat -> nat -> nat -> nat => f 1 2 3) with (fun f : nat -> nat -> nat -> nat => f 1 2 3).
VMCConv "accu_args_neq" (fun f : nat -> nat -> nat -> nat => f 1 2 3) with (fun f : nat -> nat -> nat -> nat => f 1 2 4).
VMCConv "accu_nested" (fun (f : nat -> nat) (g : nat -> nat) (x : nat) => f (g x))
  with (fun (f : nat -> nat) (g : nat -> nat) (x : nat) => f ((fun y => g y) x)).
VMCConv "accu_var_order" (fun x y : nat => (x, y)) with (fun x y : nat => (y, x)).
VMCConv "accu_beta_args" (fun f : nat -> nat -> nat => f ((fun x => x) 1) 2) with (fun f : nat -> nat -> nat => f 1 2).
VMCConv "accu_higher_order" (fun (h : (nat -> nat) -> nat) => h (fun x => x))
  with (fun (h : (nat -> nat) -> nat) => h (fun y => y)).
VMCConv "accu_higher_order_neq" (fun (h : (nat -> nat) -> nat) => h (fun x => x))
  with (fun (h : (nat -> nat) -> nat) => h (fun y => 0)).
(** Inductive types and sorts as atoms ([Aind], [Asort]), applied
    inductive types. *)
VMCConv "ind_nat" nat with nat.
VMCConv "ind_neq" nat with bool.
VMCConv "ind_applied" (list nat) with (list ((fun T : Set => T) nat)).
VMCConv "ind_applied_neq" (list nat) with (list bool).
VMCConv "ind_indexed" (vec bool 3) with (vec bool (S (S (S O)))).
VMCConv "ind_indexed_neq" (vec bool 3) with (vec bool 2).
VMCConv "ind_under_binder" (fun n : nat => vec bool n) with (fun m : nat => vec bool m).
VMCConv "sort_set" Set with Set.
VMCConv "sort_prop" Prop with Prop.
VMCConv "sort_prop_set" Prop with Set.
VMCConv "prod_dep" (forall n : nat, vec bool n) with (forall m : nat, vec bool ((fun k => k) m)).
VMCConv "prod_neq" (forall n : nat, vec bool n) with (forall m : nat, vec bool (S m)).
VMCConv "prod_sort" (Set -> Set) with (Set -> Set).
(** An axiom: an [Aid (ConstKey _)] atom, compared by name ([ca3_const]). *)
VMCConv "axiom" ax with ax.
(** A constant against a variable: [equiv_id_key] on a [ConstKey] and a
    [RelKey], not convertible. *)
VMCConv "axiom_variable" (fun n : nat => ax) with (fun n : nat => n).
(** A transparent constant: its value. *)
VMCConv "constant" two with 2.

(** * Stuck matches *)

(** Tail and non-tail matches (annotation [tailcall], [apply_switch]'s
    [stop] or [popstop_code] frame). *)
VMCConv "switch_tail" (fun n : nat => match n with O => 0 | S k => k end)
  with (fun n : nat => match n with O => 0 | S k => (fun x => x) k end).
VMCConv "switch_nontail" (fun n : nat => S (match n with O => 0 | S k => k end))
  with (fun n : nat => S (match n with O => 0 | S k => k end)).
VMCConv "switch_nontail_neq" (fun n : nat => S (match n with O => 0 | S k => k end))
  with (fun n : nat => S (match n with O => 1 | S k => k end)).
VMCConv "switch_tail_vs_nontail" (fun n : nat => S (match n with O => 0 | S k => k end))
  with (fun n : nat => match n with O => 1 | S k => S k end).
(** A switch record holding a stack ([sw_stk]: values pushed before the
    match). *)
VMCConv "switch_stack" (fun n m : nat => (m, match n with O => m | S k => k end))
  with (fun n m : nat => (m, match n with O => m | S k => k end)).
VMCConv "switch_stack_neq" (fun n m : nat => (m, match n with O => m | S k => k end))
  with (fun n m : nat => (m, match n with O => 0 | S k => k end)).
(** Nested switch atoms (a match on a stuck match). *)
VMCConv "switch_nested" (fun n : nat => match (match n with O => true | S _ => false end) with true => 1 | false => 2 end)
  with (fun n : nat => match (match n with O => true | S _ => false end) with true => 1 | false => 2 end).
VMCConv "switch_nested_neq" (fun n : nat => match (match n with O => true | S _ => false end) with true => 1 | false => 2 end)
  with (fun n : nat => match (match n with O => false | S _ => true end) with true => 1 | false => 2 end).
(** A match on an applied variable; a match in an argument of an
    accumulator. *)
VMCConv "switch_on_app" (fun f : nat -> nat => match f 0 with O => 1 | S _ => 2 end)
  with (fun f : nat -> nat => match f ((fun x => x) 0) with O => 1 | S _ => 2 end).
VMCConv "switch_in_arg" (fun (f : nat -> nat) (n : nat) => f (match n with O => 1 | S k => k end))
  with (fun (f : nat -> nat) (n : nat) => f (match n with O => 1 | S k => k end)).
(** Branches with arguments ([branch_arg]: a block of fresh variables). *)
VMCConv "switch_tree" (fun t : tree => match t with Leaf => (0, Leaf) | Node l n r => (n, r) end)
  with (fun t : tree => match t with Leaf => (0, Leaf) | Node l n r => (n, r) end).
VMCConv "switch_tree_neq" (fun t : tree => match t with Leaf => (0, Leaf) | Node l n r => (n, r) end)
  with (fun t : tree => match t with Leaf => (0, Leaf) | Node l n r => (n, l) end).
VMCConv "switch_color" (fun c : color => match c with Red => 0 | Green => 1 | Blue => 2 end)
  with (fun c : color => match c with Red => 0 | Green => 1 | Blue => 2 end).
VMCConv "switch_color_neq" (fun c : color => match c with Red => 0 | Green => 1 | Blue => 2 end)
  with (fun c : color => match c with Red => 0 | Green => 2 | Blue => 1 end).
VMCConv "switch_vec" (fun (n : nat) (v : vec nat n) => match v with vnil => 0 | vcons a _ _ => a end)
  with (fun (n : nat) (v : vec nat n) => match v with vnil => 0 | vcons a _ _ => a end).
VMCConv "switch_returns_fun" (fun (b : bool) => match b return nat -> nat with true => S | false => fun y => y end)
  with (fun (b : bool) => match b return nat -> nat with true => fun x => S x | false => fun y => y end).
(** Ill-typed (the two matches are on different inductive types of the
    same shape): the relocation tables are equal, so the VM (and conv3)
    compare the branches; the standard conversion says not convertible. *)
VMCConv "switch_same_rtbl_ill_typed" (fun b : bool => match b with true => 0 | false => 1 end)
  with (fun b : mybool => match b with mytrue => 0 | myfalse => 1 end).

VMCConvSummary.
