(** Differential test, corpus 5: fixpoints ([Lfix]).

    Rocq 9.3.0's compiler, unchanged in 9.3.1 (vmbytegen.ml:641-669): the code of the types
    (each ended by STOP), then the bodies, each behind [add_grabrec] (a
    GRABREC on the recursive argument, then a GRAB of the remaining
    arguments), then the free variables shared by the types and the bodies
    and a CLOSUREREC; inside a body the functions of the block are
    (PUSH)OFFSETCLOSURE*. The bodies are genlambda's, not eta-expanded
    (rocq-prover/rocq PR #22661 is in 9.4 only), so a body with fewer
    leading lambdas than its recursive argument + 1 takes [add_grabrec]'s
    first path ([GRABREC 0] for arity 1), or GRABREC on an argument beyond
    the arity of the body (last group). The names of the functions and the
    inductive types of the recursive arguments are dropped by the model
    (theories/Lambda/Syntax.v). *)

Declare ML Module "vmc.difftest-plugin".

(** Structural recursion on the first argument (arity 1: [GRABREC 0]
    path of [add_grabrec]) and on a later argument. *)
VMCDiff "fix_double" (fix double (n : nat) : nat :=
  match n with 0 => 0 | S m => S (S (double m)) end).
VMCDiff "fix_add_first" (fix add (n m : nat) {struct n} : nat :=
  match n with 0 => m | S k => S (add k m) end).
VMCDiff "fix_add_second" (fix add (m n : nat) {struct n} : nat :=
  match n with 0 => m | S k => S (add m k) end).
VMCDiff "fix_third" (fix f (a b c : nat) {struct c} : nat :=
  match c with 0 => a | S k => f b a k end).
VMCDiff "fix_length" (fix len (l : list nat) : nat :=
  match l with nil => 0 | cons _ t => S (len t) end).
VMCDiff "fix_rev_app" (fix rev_app (l acc : list nat) {struct l} : list nat :=
  match l with nil => acc | cons x t => rev_app t (cons x acc) end).
VMCDiff "fix_map_second" (fun f : nat -> nat =>
  fix map (b : bool) (l : list nat) {struct l} : list nat :=
    match l with nil => nil | cons x t => cons (if b then f x else x) (map b t) end).
(** A parameter in the type of the fixpoint: a free variable of the type
    code, shared with the bodies. *)
VMCDiff "fix_len_poly" (fun A : Set => fix len (l : list A) : nat :=
  match l with nil => 0 | cons _ t => S (len t) end).
VMCDiffOpen 1 "fix_len_poly_open" (fun A : Set => fix len (l : list A) : nat :=
  match l with nil => 0 | cons _ t => S (len t) end).

(** Mutual fixpoints: the first and the second function of a pair, and the
    three functions of a block of three. *)
VMCDiff "mut_even" (fix even (n : nat) : bool := match n with 0 => true | S m => odd m end
                    with odd (n : nat) : bool := match n with 0 => false | S m => even m end
                    for even).
VMCDiff "mut_odd" (fix even (n : nat) : bool := match n with 0 => true | S m => odd m end
                   with odd (n : nat) : bool := match n with 0 => false | S m => even m end
                   for odd).
VMCDiff "mut3_f0" (fix f0 (n : nat) : nat := match n with 0 => 0 | S m => f1 m end
                   with f1 (n : nat) : nat := match n with 0 => 1 | S m => f2 m end
                   with f2 (n : nat) : nat := match n with 0 => 2 | S m => f0 m end
                   for f0).
VMCDiff "mut3_f2" (fix f0 (n : nat) : nat := match n with 0 => 0 | S m => f1 m end
                   with f1 (n : nat) : nat := match n with 0 => 1 | S m => f2 m end
                   with f2 (n : nat) : nat := match n with 0 => 2 | S m => f0 m end
                   for f2).
(** Different arities and recursive arguments in one block. *)
VMCDiff "mut_mixed" (fix f (n : nat) : nat := match n with 0 => 0 | S m => g 1 m end
                     with g (a n : nat) {struct n} : nat := match n with 0 => a | S m => f m end
                     for g).
Inductive tree : Set := Node (f : forest)
with forest : Set := Nil | Cons (t : tree) (f : forest).
VMCDiff "mut_tree" (fix size (acc : nat) (t : tree) {struct t} : nat :=
                      match t with Node f => sizef f acc end
                    with sizef (f : forest) (acc : nat) {struct f} : nat :=
                      match f with Nil => acc | Cons t r => size (sizef r acc) t end
                    for size).

(** Free variables: of a closure around the block, of the compiled code
    (open), several, and in the body of only one function of a block. *)
VMCDiff "fv_lam" (fun k : nat => fix f (n : nat) : nat := match n with 0 => k | S m => S (f m) end).
VMCDiffOpen 1 "fv_open" (fun k : nat => fix f (n : nat) : nat := match n with 0 => k | S m => S (f m) end).
VMCDiffOpen 3 "fv_open3" (fun (a b : nat) (g : nat -> nat) =>
  fix f (n : nat) : nat := match n with 0 => g b | S m => g (f m) end).
VMCDiffOpen 2 "fv_mut_open" (fun (a b : nat) =>
  fix even (n : nat) : nat := match n with 0 => a | S m => odd m end
  with odd (n : nat) : nat := match n with 0 => b | S m => even m end
  for odd).

(** Nested fixpoints: an inner fixpoint calling the outer one (a free
    variable of the inner block that is an OFFSETCLOSURE of the outer). *)
VMCDiff "nested_inner_calls_outer" (fix f (n : nat) : nat :=
  match n with
  | 0 => 0
  | S m => (fix g (k : nat) : nat := match k with 0 => f m | S j => S (g j) end) m
  end).
VMCDiff "nested_ack" (fix ack (n : nat) : nat -> nat :=
  match n with
  | 0 => S
  | S p => fix ackn (m : nat) : nat := match m with 0 => ack p 1 | S q => ack p (ackn q) end
  end).
VMCDiffOpen 1 "nested_open" (fun a : nat => fix f (n : nat) : nat :=
  match n with
  | 0 => a
  | S m => (fix g (k : nat) : nat := match k with 0 => f m | S j => g j end) a
  end).

(** Applications: full, partial, over-application (a fixpoint returning a
    function), and applied to an open variable (stuck: an accumulator at
    run time; the code is the same application). *)
VMCDiff "app_full" ((fix add (m n : nat) {struct n} : nat :=
  match n with 0 => m | S k => S (add m k) end) 2 3).
VMCDiff "app_partial" ((fix add (m n : nat) {struct n} : nat :=
  match n with 0 => m | S k => S (add m k) end) 2).
VMCDiff "app_over" ((fix f (n : nat) : nat -> nat :=
  match n with 0 => fun x => x | S m => fun x => f m (S x) end) 2 5).
VMCDiffOpen 1 "app_open_var" (fun n : nat => (fix f (k : nat) : nat :=
  match k with 0 => 0 | S m => S (f m) end) n).
VMCDiffOpen 1 "app_open_partial" (fun n : nat => (fix add (m k : nat) {struct k} : nat :=
  match k with 0 => m | S j => S (add m j) end) n).
VMCDiffOpen 1 "app_tail" (fun n : nat => fun g : nat -> nat => g ((fix f (k : nat) : nat :=
  match k with 0 => 0 | S m => S (f m) end) n)).

(** Fewer leading lambdas than the recursive argument + 1: the struct
    argument is the only lambda, the body returns a function (arity 1,
    [GRABREC 0] path). *)
VMCDiff "fewer_lams" (fix f (n : nat) : nat -> nat :=
  match n with 0 => fun x => x | S m => fun x => f m x end).

(** Fixpoints in matches: as a branch, as a scrutinee, in the return type
    of a match, and a type computed by a fixpoint as the type of another
    fixpoint (type code with a fixpoint). *)
VMCDiff "in_branch" (fun b : bool => match b with
  | true => fix f (n : nat) : nat := match n with 0 => 0 | S m => f m end
  | false => fun n : nat => n end).
VMCDiffOpen 1 "in_scrutinee" (fun n : nat => match (fix even (k : nat) : bool :=
  match k with 0 => true | S 0 => false | S (S m) => even m end) n with
  | true => 0 | false => 1 end).
Abbreviation TT := (fix T (k : nat) : Set := match k with 0 => nat | S j => T j end).
VMCDiff "in_return_type" (fun n : nat => match n as m return TT m -> TT m with
  | 0 => fun x => x | S j => fun x => x end).
VMCDiff "in_fix_type" (fix d (k : nat) : TT k := match k as k0 return TT k0 with 0 => 0 | S j => d j end).

(** Let-ins before or between the lambdas of a body. Rocq's surface syntax
    requires the recursive argument among the binders before [:=], so these
    are built with the [fix] tactic, then unfolded into the tested term. The
    kernel's guard checker reduces the body ([whd_all]), so it accepts
    them. The same shapes come from a beta-redex in the body: [simplify]
    turns it into an [Llet] (an argument [Lint] or a block is not
    substituted); [remove_let] keeps a let used twice. The model's own
    translation (Translate.v) gets the first from [tLetIn], the second
    through [Optimize.simplify]. Both shapes are inside [wf_lam] (Compile/SimCompile.v):
    - recursive argument 1, one leading lambda ([let_between*]): GRABREC 1 on
      a body of arity 1, then GRAB 0;
    - no leading lambda ([let_before*]): GRABREC, then [GRAB -1], as Rocq 9.3.0/9.3.1 does (all the
      arguments become extra arguments of the closure the body returns,
      applied by its RETURN 0); the port's [Kgrab] has an integer operand. *)
Definition let_between : nat -> nat -> nat.
Proof.
  fix f 2.
  refine (fun m => let t := S m in fun n => match n with 0 => t | S k => f t k end).
Defined.
VMCDiff "let_between" ltac:(let x := eval cbv delta [let_between] in let_between in exact x).

Definition let_between_beta : nat -> nat -> nat.
Proof.
  fix f 2.
  refine (fun m => (fun t n => match n with 0 => t | S k => f t k end) (S m)).
Defined.
VMCDiff "let_between_beta" ltac:(let x := eval cbv delta [let_between_beta] in let_between_beta in exact x).

(** A let used once is removed by [remove_let]: the body is a lambda. *)
Definition let_before_once : nat -> nat.
Proof.
  fix f 1.
  refine (let t := S 0 in fun n => match n with 0 => t | S k => f k end).
Defined.
VMCDiff "let_before_once" ltac:(let x := eval cbv delta [let_before_once] in let_before_once in exact x).

Definition let_before : nat -> nat.
Proof.
  fix f 1.
  refine (let t := 0 in fun n => match n with 0 => t | S k => match f k with 0 => t | S _ => k end end).
Defined.
VMCDiff "let_before" ltac:(let x := eval cbv delta [let_before] in let_before in exact x).

Definition let_before_beta : nat -> nat.
Proof.
  fix f 1.
  refine ((fun t n => match n with 0 => t | S k => match f k with 0 => t | S _ => k end end) 0).
Defined.
VMCDiff "let_before_beta" ltac:(let x := eval cbv delta [let_before_beta] in let_before_beta in exact x).

(** Recursive argument 0, one leading lambda, a let before the second:
    inside [wf_lam]. *)
Definition let_after : nat -> nat -> nat.
Proof.
  fix f 1.
  refine (fun n => let t := S n in fun m => match n with 0 => (match t with 0 => m | S _ => t end) | S k => f k t end).
Defined.
VMCDiff "let_after" ltac:(let x := eval cbv delta [let_after] in let_after in exact x).

(** More bodies without a leading lambda: two lets, a recursive argument
    after the let, a let before and one between the lambdas, mutual
    fixpoints, and a use of such a fixpoint inside a term. *)
Definition let_before_two : nat -> nat.
Proof.
  fix f 1.
  refine (let t := 0 in let u := S t in
          fun n => match n with 0 => u | S k => match f k with 0 => t | S _ => u end end).
Defined.
VMCDiff "let_before_two" ltac:(let x := eval cbv delta [let_before_two] in let_before_two in exact x).

Definition let_before_rarg1 : nat -> nat -> nat.
Proof.
  fix f 2.
  refine (let t := 0 in fun m n => match n with 0 => t | S k => match f m k with 0 => t | S _ => m end end).
Defined.
VMCDiff "let_before_rarg1" ltac:(let x := eval cbv delta [let_before_rarg1] in let_before_rarg1 in exact x).

Definition let_before_between : nat -> nat -> nat.
Proof.
  fix f 2.
  refine (let t := 0 in fun m => let u := S m in
          fun n => match n with 0 => t | S k => match f u k with 0 => u | S _ => t end end).
Defined.
VMCDiff "let_before_between" ltac:(let x := eval cbv delta [let_before_between] in let_before_between in exact x).

Definition let_before_mut : nat -> nat.
Proof.
  fix f 1 with (g (n : nat) {struct n} : nat).
  - refine (let t := 0 in fun n => match n with 0 => t | S k => match g k with 0 => t | S _ => k end end).
  - refine (let u := 1 in fun n => match n with 0 => u | S k => match f k with 0 => u | S _ => k end end).
Defined.
VMCDiff "let_before_mut" ltac:(let x := eval cbv delta [let_before_mut] in let_before_mut in exact x).

VMCDiff "let_before_used" ltac:(let x := eval cbv delta [let_before]
  in (fun y : nat => match let_before (S y) with 0 => let_before y | S z => z end) in exact x).

VMCDiffSummary.
