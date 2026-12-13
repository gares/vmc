(** Differential test of the conversion test (scripts/convdiff.sh) on
    fixpoints: [Vconv.conv_fix] (check_fix, then the types, then the bodies
    under fresh variables, [mk_fix_body]), fixpoints applied to arguments
    ([Vfix] with arguments, compared after [conv_fix]), fixpoints stuck on
    their recursive argument ([Zfix] zippers of [whd_accu]), eta against a
    closure ([apply_whd] runs the fixpoint, 9.3.1's [fix_self]). Every pair
    is well typed and the two terms have the same type. *)

Declare ML Module "vmc.difftest-plugin".

Inductive tree : Set := Leaf | Node (l : tree) (n : nat) (r : tree).

(** * Convertible *)

(** The same fixpoint up to names: compared by [conv_fix] (no physical
    equality, the two sides are compiled and run separately). *)
VMCConv "fix_alpha"
  (fix f (n : nat) : nat := match n with O => O | S k => f k end)
  with (fix g (m : nat) : nat := match m with O => O | S j => g j end).
(** Bodies equal up to beta, types equal up to beta. *)
VMCConv "fix_body_beta"
  (fix f (n : nat) : nat := match n with O => O | S k => (fun x => f x) k end)
  with (fix f (n : nat) : nat := match n with O => O | S k => f k end).
VMCConv "fix_type_beta"
  (fix f (n : nat) : (fun T : Set => T) nat := match n with O => O | S k => f k end)
  with (fix f (n : nat) : nat := match n with O => O | S k => f k end).
(** Recursive argument 1, two binders. *)
VMCConv "fix_rarg1"
  (fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end)
  with (fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S ((fun x => add x k) m) end).
(** Partial application: [Vfix] with arguments ([VCfix_partial]). *)
VMCConv "fix_partial"
  ((fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end) 2)
  with ((fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end) (S 1)).
(** Full application, computed. *)
VMCConv "fix_computed"
  ((fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end) 2 3)
  with 5.
(** Stuck on a variable: [Zfix] zippers. *)
VMCConv "fix_stuck"
  (fun x : nat => (fix add (m n : nat) {struct m} : nat := match m with O => n | S k => S (add k n) end) x 1)
  with (fun y : nat => (fix plus (a b : nat) {struct a} : nat := match a with O => b | S j => S (plus j b) end) y 1).
VMCConv "fix_stuck_rarg1"
  (fun x : nat => (fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end) 1 x)
  with (fun x : nat => (fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end) (S O) x).
VMCConv "fix_stuck_under_match"
  (fun (x : nat) (b : bool) => if b then (fix f (n : nat) : nat := match n with O => O | S k => f k end) x else O)
  with (fun (x : nat) (b : bool) => if b then (fix g (n : nat) : nat := match n with O => O | S k => g k end) x else O).
(** Eta: a fixpoint against a closure. *)
VMCConv "fix_eta"
  (fun n : nat => (fix f (n : nat) : nat := match n with O => O | S k => S (f k) end) n)
  with (fix f (n : nat) : nat := match n with O => O | S k => S (f k) end).
(** A free variable of the block (the environment of the types and bodies). *)
VMCConv "fix_free_var"
  (fun y : nat => fix f (n : nat) : nat := match n with O => y | S k => f k end)
  with (fun z : nat => fix g (m : nat) : nat := match m with O => z | S j => g j end).
(** Mutual fixpoints. *)
VMCConv "fix_mutual"
  (fix even (n : nat) : bool := match n with O => true | S k => odd k end
   with odd (n : nat) : bool := match n with O => false | S k => even k end for even)
  with (fix ev (n : nat) : bool := match n with O => true | S k => od k end
        with od (n : nat) : bool := match n with O => false | S k => (fun m => ev m) k end for ev).
VMCConv "fix_mutual_stuck"
  (fun x : nat => (fix even (n : nat) : bool := match n with O => true | S k => odd k end
   with odd (n : nat) : bool := match n with O => false | S k => even k end for odd) x)
  with (fun x : nat => (fix ev (n : nat) : bool := match n with O => true | S k => od k end
        with od (n : nat) : bool := match n with O => false | S k => ev k end for od) x).
(** Nested fixpoints. *)
VMCConv "fix_nested"
  (fix f (t : tree) : nat := match t with Leaf => O
     | Node l n r => (fix g (m : nat) : nat := match m with O => f l | S k => S (g k) end) n end)
  with (fix f (t : tree) : nat := match t with Leaf => O
     | Node l n r => (fix h (m : nat) : nat := match m with O => f l | S k => S (h k) end) n end).
(** A let-in between the lambdas (from a beta-redex, [simplify]): the
    recursive argument after it, GRABREC 1 then GRAB 0. *)
Definition let_between_beta : nat -> nat -> nat.
Proof.
  fix f 2.
  refine (fun m => (fun t n => match n with 0 => t | S k => f t k end) (S m)).
Defined.
Definition let_between_beta' : nat -> nat -> nat.
Proof.
  fix f 2.
  refine (fun m => (fun t n => match n with 0 => t | S k => f t ((fun x => x) k) end) (S m)).
Defined.
VMCConv "fix_let_between"
  ltac:(let x := eval cbv delta [let_between_beta] in let_between_beta in exact x)
  with ltac:(let x := eval cbv delta [let_between_beta'] in let_between_beta' in exact x).

(** * Not convertible *)

VMCConv "fix_diff_body"
  (fix f (n : nat) : nat := match n with O => O | S k => f k end)
  with (fix f (n : nat) : nat := match n with O => S O | S k => f k end).
(** Different recursive arguments: [check_fix] fails. *)
VMCConv "fix_diff_rarg"
  (fix f (m n : nat) {struct m} : nat := match m with O => O | S _ => O end)
  with (fix f (m n : nat) {struct n} : nat := match m with O => O | S _ => O end).
(** Different functions of the same block: [check_fix] fails. *)
VMCConv "fix_diff_index"
  (fix even (n : nat) : bool := match n with O => true | S k => odd k end
   with odd (n : nat) : bool := match n with O => false | S k => even k end for even)
  with (fix even (n : nat) : bool := match n with O => true | S k => odd k end
        with odd (n : nat) : bool := match n with O => false | S k => even k end for odd).
VMCConv "fix_diff_args"
  ((fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end) 2)
  with ((fix add (m n : nat) {struct n} : nat := match n with O => m | S k => S (add m k) end) 3).
VMCConv "fix_vs_fun"
  (fix f (n : nat) : nat := match n with O => O | S k => S (f k) end)
  with (fun n : nat => n).
(** Not guarded by a match (formerly [skip_fix] of ConvPairs.v): the
    fixpoint is stuck on the fresh variable, the closure returns it. *)
VMCConv "fix_vs_fun_id"
  (fix f (n : nat) : nat := n) with (fun n : nat => n).
VMCConv "fix_stuck_diff"
  (fun x : nat => (fix f (n : nat) : nat := match n with O => O | S k => f k end) x)
  with (fun x : nat => (fix f (n : nat) : nat := match n with O => S O | S k => f k end) x).

(** * A body without a leading lambda (a let-in before it, from a
    beta-redex): GRAB -1, a body closure of arity 0 in [mk_fix_body];
    Rocq 9.3.0's and 9.3.1's [decompose_vfun2] asserts a positive arity (anomaly),
    the model has no derivation ([KNOWN]). *)
Definition let_before_beta : nat -> nat.
Proof.
  fix f 1.
  refine ((fun t n => match n with 0 => t | S k => match f k with 0 => t | S _ => k end end) 0).
Defined.
Definition let_before_beta' : nat -> nat.
Proof.
  fix f 1.
  refine ((fun t n => match n with 0 => t | S k => match f k with 0 => t | S _ => (fun x => x) k end end) 0).
Defined.
VMCConv "fix_let_before"
  ltac:(let x := eval cbv delta [let_before_beta] in let_before_beta in exact x)
  with ltac:(let x := eval cbv delta [let_before_beta'] in let_before_beta' in exact x).
(** Applied to a constructor, both sides compute: no comparison of the
    fixpoints. *)
VMCConv "fix_let_before_computed"
  ltac:(let x := eval cbv delta [let_before_beta] in (let_before_beta 3) in exact x)
  with ltac:(let x := eval cbv delta [let_before_beta'] in (let_before_beta' 3) in exact x).

VMCConvSummary.
