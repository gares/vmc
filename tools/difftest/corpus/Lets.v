(** Differential test, corpus 4: local definitions ([Llet]), pre-built
    constant blocks ([Lval]) and the passes of [Genlambda.optimize]
    ([simplify], [remove_let]), whose port (theories/Lambda/Optimize.v) the
    plugin compares with OCaml's on every term of the corpus; shared
    relocations (equal values, sorts, inductive types, annotations).
    Constants are in Consts.v. Every term with a [let] is also translated
    by the model itself (Translate.v: [tLetIn] is [Llet]) and the code is
    compared with Rocq's ([translation] lines, trdiff.ml).

    The last group are the terms for which [remove_let] produces an [Llet]
    whose definition is a variable: their code contains a
    [PUSHACCMANY n nb] with [n <= nb - 2], which Rocq 9.3.0's interpreter
    executes by reading stack slots it has not written yet; the plugin
    reports them as HAZARD. tools/difftest/upstream/pushaccmany.v shows that
    Rocq 9.3.0 computes wrong results on them. The target, Rocq 9.3.1, and
    so the verified C copy, have the upstream fix (rocq-prover/rocq PR
    #22931, c/DISCREPANCIES.md row 137), so the proofs cover these terms. *)

Declare ML Module "vmc.difftest-plugin".

(** Lets kept by [simplify] ([Lint] and blocks cannot be substituted). *)
VMCDiff "let_int" (let x := 0 in (x, x)).
VMCDiff "let_int_lam" (fun y : nat => let x := 0 in (x, y, x)).
VMCDiffOpen 1 "let_block" (fun y : nat => let x := S y in (x, x)).
VMCDiffOpen 1 "let_nested" (fun y : nat => let x := S y in let z := S x in (x, z, x)).
VMCDiffOpen 1 "let_app" (fun f : nat -> nat => let x := f 0 in let z := f x in (z, x, z)).
(** Lets removed by [simplify] (substitutable definitions). *)
VMCDiffOpen 1 "let_var" (fun y : nat => let x := y in (x, x)).
VMCDiff "let_val" (let x := (1, true) in (x, x)).
(** Lets removed by [remove_let] (used at most once, value body). *)
VMCDiff "let_once" (let x := 0 in fun y : nat => x).
VMCDiffOpen 1 "let_once_open" (fun y : nat => let x := S y in x).
VMCDiffOpen 1 "let_unused" (fun y : nat => let x := S y in y).
(** A let under a lambda is not removed. *)
VMCDiffOpen 1 "let_under_lam" (fun y : nat => let x := S y in fun z : nat => x).

(** Beta-redexes: substituted arguments and [Llet]s. *)
VMCDiff "beta_int" ((fun x : nat => (x, x)) 0).
VMCDiffOpen 1 "beta_block" (fun y : nat => (fun x : nat => (x, x)) (S y)).
VMCDiffOpen 1 "beta_var" (fun y : nat => (fun x : nat => (x, x)) y).
VMCDiffOpen 1 "beta_partial" (fun y : nat => (fun x z : nat => (x, z)) (S y)).
VMCDiffOpen 2 "beta_over" (fun (y : nat) (g : nat -> nat) => (fun x : nat => g) (S y) y).
VMCDiffOpen 1 "beta_let_head" (fun y : nat => (let f := S y in fun x : nat => (f, x)) y).
VMCDiffOpen 1 "beta_nested_app" (fun y : nat => ((fun x z : nat => (x, z)) (S y)) (S y)).
VMCDiffOpen 1 "beta_in_let" (fun y : nat => let f := (fun x : nat => S x) in (f y, f 0)).

(** Pre-built constant blocks, nested, and with tags above 245 in
    TestSuite.v ([bug_4157]). *)
VMCDiff "val_pair" ((0, 1), (true, false)).
VMCDiff "val_list" (cons 1 (cons 2 nil)).
VMCDiff "val_in_lam" (fun y : nat => (y, (1, 2))).
VMCDiff "val_some" (Some (Some 3)).

(** Eta-expanded constructors and constructors of a let. *)
VMCDiff "eta_pair" (@pair nat nat).
VMCDiffOpen 1 "eta_pair_partial" (fun y : nat => @pair nat nat y).
VMCDiffOpen 1 "let_eta" (fun y : nat => let f := @pair nat nat y in (f 0, f 1)).

(** Matches whose branches are variables, lets in branches and in a
    return type. *)
VMCDiffOpen 2 "match_var_branch" (fun (y : nat) (b : bool) =>
  let x := match b with true => y | false => y end in (x, x)).
VMCDiffOpen 1 "let_in_branch" (fun b : bool =>
  match b with true => let x := 0 in (x, x) | false => (1, 1) end).
VMCDiffOpen 1 "let_in_return_type" (fun b : bool =>
  match b return (let n := 0 in n = n) with true => eq_refl | false => eq_refl end).

(** More lets: definitions that are closures, matches, fixpoints, types
    and sorts; lets in fixpoint bodies and in branches; deep indices. *)
VMCDiffOpen 1 "let_closure" (fun y : nat => let f := fun z : nat => (z, y) in (f 0, f 1)).
VMCDiffOpen 1 "let_closure_once" (fun y : nat => let f := fun z : nat => (z, y) in f 0).
VMCDiffOpen 1 "let_match" (fun b : bool =>
  let x := match b with true => 0 | false => 1 end in (x, x)).
VMCDiffOpen 1 "let_match_once" (fun b : bool =>
  let x := match b with true => 0 | false => 1 end in S x).
VMCDiff "let_fix" (let f := fix f (n : nat) : nat := match n with 0 => 0 | S k => f k end in
  (f 0, f 1)).
VMCDiff "let_in_fix" (fix f (n : nat) : nat * nat :=
  let m := S n in match n with 0 => (m, m) | S k => f k end).
VMCDiff "let_type" (let T := nat in fun x : T => (x, x)).
VMCDiff "let_sort" (let s := Set in s -> s).
VMCDiffOpen 3 "let_deep" (fun a b c : nat =>
  let x := S a in let y := S b in let z := S c in (z, y, x, a, b, c)).
VMCDiffOpen 1 "let_chain" (fun a : nat =>
  let x := S a in let y := S x in let z := S y in let w := S z in (w, w)).
VMCDiffOpen 1 "let_chain_unused" (fun a : nat =>
  let x := S a in let y := S a in let z := S a in (z, x)).
VMCDiffOpen 2 "let_both_branches" (fun (b : bool) (n : nat) =>
  match b with true => let x := S n in (x, x) | false => let y := S (S n) in (y, n) end).
VMCDiffOpen 1 "let_scrutinee" (fun n : nat =>
  match (let x := S n in (x, x)) with (a, b) => (b, a) end).
VMCDiffOpen 1 "let_app_head" (fun n : nat =>
  (let g := S n in fun h : nat -> nat => h g) S).
VMCDiffOpen 2 "let_over" (fun (n : nat) (g : nat -> nat -> nat) =>
  let x := S n in g x x).

(** Shared values: equal pre-built blocks, sorts, inductive types and
    switch annotations share one relocation (vmemitcodes.ml's
    [RelocTable]), in the same closure or in different ones. *)
VMCDiffOpen 1 "share_val" (fun y : nat => ((1, true), y, (1, true))).
VMCDiffOpen 1 "share_val_let" (fun y : nat => let x := (1, 2) in (x, y, x)).
VMCDiffOpen 1 "share_val_closure" (fun y : nat => (fun z : nat => (z, (1, 2)), (1, 2), y)).
VMCDiffOpen 1 "share_val_sub" (fun y : nat => ((1, 2), y, (3, (1, 2)))).
VMCDiffOpen 1 "share_val_distinct" (fun y : nat => ((1, 2), y, (2, 1))).
VMCDiffOpen 1 "share_val_list" (fun y : nat => (cons 1 (cons 2 nil), y, cons 2 nil)).
VMCDiffOpen 1 "share_val_branches" (fun b : bool =>
  match b with true => (Some 1, 0) | false => (Some 1, 1) end).
VMCDiff "share_sort_ind" (Set -> nat -> Set -> nat).
VMCDiffOpen 1 "share_annot" (fun b : bool =>
  (match b with true => 0 | false => 1 end, match b with true => 0 | false => 1 end)).
VMCDiffOpen 1 "share_annot_closure" (fun b : bool =>
  (fun c : bool => match c with true => 0 | false => 1 end,
   match b with true => 0 | false => 1 end)).

(** [remove_let] turning a definition into a variable:
    [let y := (let z := e in x) in ...] becomes [let y := x in ...]. *)
VMCDiffOpen 1 "letvar_one" (fun x : nat => let y := (let z := 0 in x) in (y, y)).
VMCDiff "letvar_pam3" (let x := 0 in let y := (let z := 0 in x) in
  let w := (let z := 0 in y) in let v := (let z := 0 in w) in (v, v)).
VMCDiff "letvar_pam_bool" (
  let x := (let a := false in let b := false in let c := false in let d := false in
            match a with true => false | false => true end) in
  let y := (let z := 0 in x) in
  let w := (let z := 0 in y) in
  let v := (let z := 0 in w) in (x, y, w, v)).
VMCDiff "letvar_two" (let x := true in let y := (let z := 0 in x) in
  let w := (let z := 0 in y) in (x, y, w)).
VMCDiff "letvar_beta" (let x := true in let y := (fun _ : nat => x) 0 in
  let w := (fun _ : nat => y) 0 in (x, y, w)).
VMCDiff "letvar_unit" (let x := true in let y := (let _ := tt in x) in
  let w := (let _ := tt in y) in (x, y, w)).
VMCDiffOpen 1 "letvar_open" (fun a : nat => let x := S a in let y := (let z := 0 in x) in
  let w := (let z := 0 in y) in (x, y, w)).
VMCDiff "letvar_lam" (fun a : nat => let x := S a in let y := (let z := 0 in x) in
  let w := (let z := 0 in y) in (x, y, w)).
VMCDiff "letvar_far" (let x := true in let x' := false in
  let y := (let z := 0 in x) in let w := (let z := 0 in x) in let v := (let z := 0 in x) in
  (x, y, w, v, x')).

(** The model's own translation of [let], where nothing else in the corpus
    has one: the type of a fixpoint, the domain and the codomain of a
    product, the body of a nested fixpoint (the shape of [Pmul] of
    setoid_ring), a let applied to arguments under a let, a let-bound
    function used as an argument. *)
VMCDiff "let_in_fix_type" (fix f (n : nat) : (let T := nat in T -> T) :=
  match n with 0 => fun x => x | S k => fun x => f k (S x) end).
VMCDiff "let_in_prod" (forall x : (let T := nat in T), let y := S x in y = y).
VMCDiff "let_in_nested_fix" (fix f (n m : nat) {struct n} : nat :=
  match n with
  | 0 => m
  | S k => let r := f k m in
           (fix g (p : nat) : nat := match p with 0 => r | S q => let s := g q in f k (s + r) end) m
  end).
VMCDiffOpen 2 "let_let_app" (fun (a : nat) (h : nat -> nat -> nat) =>
  (let x := S a in let y := S x in fun z t : nat => h (h x y) (h z t)) (S a) a).
VMCDiffOpen 1 "let_fun_arg" (fun h : (nat -> nat) -> nat =>
  let f := fun x : nat => S x in h f + h f).
VMCDiffOpen 1 "let_stuck_branches" (fun b : bool =>
  (match b with true => let x := 1 in fun y : nat => (x, y, x) | false => fun y => (y, y, y) end) 2).
VMCDiffOpen 1 "let_shadow" (fun x : nat => let x := S x in let x := S x in (x, x)).

(** Constants whose body has a [let]: the body is compiled, with the mask
    of its unused parameters ([Ctable.ccode]); an argument the body does
    not use is erased, a parameter used only in the definition of a let
    that is kept is not. *)
Definition c_let (n : nat) : nat * nat := let m := S n in (m, m).
Definition c_let_unused (a b : nat) : nat * nat := let m := S a in (m, m).
Definition c_let_dropped (a b : nat) : nat := let m := S a in b.
Definition c_let_value : nat * nat := let x := 0 in (x, x).
Definition c_let_alias : nat -> nat * nat := let f := c_let in f.
Definition c_calls_let (a b : nat) : nat * nat := c_let_unused (S b) a.
VMCDiff "const_body_let" c_let.
VMCDiffOpen 1 "const_body_let_app" (fun n : nat => c_let (S n)).
VMCDiffOpen 1 "const_body_let_mask" (fun n : nat => c_let_unused n (S n)).
VMCDiffOpen 1 "const_body_let_mask_def" (fun n : nat => c_let_dropped (S n) n).
VMCDiffOpen 1 "const_body_let_value" (fun n : nat => (c_let_value, n)).
VMCDiffOpen 1 "const_body_let_alias" (fun n : nat => c_let_alias (S n)).
VMCDiffOpen 1 "const_body_let_trans" (fun n : nat => c_calls_let n (S n)).

(** The body of [Pmul] of Stdlib's setoid_ring, which has lets inside a
    fixpoint and calls other constants. *)
From Stdlib Require Import Ring_polynom.
VMCDiff "stdlib_Pmul" ltac:(let x := eval cbv delta [Pmul] in @Pmul in exact x).

VMCDiffSummary.
