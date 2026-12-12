(** Differential test, corpus 1: analogues of the examples of
    theories/Compile/Tests.v as well-typed Rocq terms.

    The L1 examples there are untyped; here every term is typed in Rocq, so
    the inductive types are chosen to give the same shapes. [VMCDiff name t]
    compiles the closed term [t]; [VMCDiffOpen n name t] strips the first
    [n] binders of [t] and compiles its body in the context they form (free
    variables, as in the L1 examples with free [Lrel]s). *)

Declare ML Module "vmc.difftest-plugin".

(** Constant constructors (tags 0-5). *)
Inductive k : Set := K0 | K1 | K2 | K3 | K4 | K5.

(** [C0] has tag 0 among the constant constructors; the others are blocks
    with tags 1 ([C1]), 2 ([C2]), 3 ([C3]), 4 ([C4]), 5 ([CK]), 6 ([CK2]). *)
Inductive t : Set :=
| C0
| C1 (a : t)
| C2 (a b : t)
| C3 (a b c : t)
| C4 (a b c d : t)
| CK (a : k)
| CK2 (a b : k).

(** 1. [(fun x => x) (C1 3 4)]; the closed version builds a constant block
    (genlambda's [Lval]), the open one a block. *)
VMCDiff "t1_lval" ((fun x : t => x) (CK2 K3 K4)).
VMCDiffOpen 1 "t1_open" (fun z : k => (fun x : t => x) (CK2 z K4)).
VMCDiff "t1_lam" (fun z : k => (fun x : t => x) (CK2 z K4)).

(** 2. [fun x y => x y]: RESTART/GRAB, APPTERM1. *)
VMCDiff "t2" (fun (x : t -> t) (y : t) => x y).

(** 3. Free variables: [fun x => fun y => x y z], [z] free. *)
VMCDiffOpen 1 "t3" (fun z : t => fun (x : t -> t -> t) => fun y : t => x y z).
VMCDiff "t3_closed" (fun z : t => fun (x : t -> t -> t) => fun y : t => x y z).

(** 4. A match in tail position. *)
VMCDiff "t4" (fun x : t =>
  match x with C0 => C0 | C1 y => y | C2 y _ => y | _ => C0 end).

(** 5. A match in non-tail position, [x] free. *)
VMCDiffOpen 1 "t5" (fun x : t =>
  C1 (match x with C0 => C0 | C1 y => y | C2 y _ => y | _ => C0 end)).

(** 6. Five arguments in non-tail position: PUSH_RETADDR, APPLY 5,
    PUSHENVACCMANY. *)
VMCDiffOpen 6 "t6" (fun (f : t -> t -> t -> t -> t -> t) (a b c d e : t) => C1 (f a b c d e)).
VMCDiffOpen 6 "t6_rev" (fun (a b c d e : t) (f : t -> t -> t -> t -> t -> t) => C1 (f a b c d e)).

(** 7. A closure capturing four stack variables: PUSHACCMANY, MAKEBLOCK. *)
VMCDiff "t7" (fun a b c d : t => fun e : t => C4 a b c d).

(** 8. [Kpushfields 1] followed by accesses. *)
VMCDiff "t8" (fun (y x : t) =>
  match x with C1 z => (fun w : t => C3 z y w) | _ => fun w : t => w end).

(** 9. Partial application then completion. *)
VMCDiff "t9" ((fun g : t -> t => C2 (g C0) (g (C1 C0))) ((fun x y : t => C2 x y) (C1 C0))).
VMCDiffOpen 1 "t9_open" (fun z : t => (fun g : t -> t => C2 (g z) (g (C1 z))) ((fun x y : t => C2 x y) z)).

(** 10. Applications of an accumulator. *)
VMCDiffOpen 1 "t10" (fun z : t -> t -> t -> t => (fun x : t -> t => x C0) (z C0 C0)).

(** 11. Constants: CONSTINT and PUSHCONSTINT above 3. *)
VMCDiffOpen 1 "t11" (fun z : k => CK2 K4 z).
VMCDiffOpen 1 "t11b" (fun z : k => CK2 z K5).

(** Matches: nested, non-tail, with free variables in the branches. *)
VMCDiff "match_nested" (fun x y : t =>
  match x with
  | C1 a => match y with C1 b => C2 a b | _ => a end
  | C2 a b => C2 b a
  | _ => y
  end).
VMCDiff "match_arg" (fun (f : t -> t) (x : t) => f (match x with C0 => C1 C0 | _ => x end)).
VMCDiff "match_closure" (fun x : t =>
  match x with C2 a b => (fun y : t => C3 a b y) | _ => (fun y : t => y) end).
VMCDiff "match_k" (fun x : k => match x with K0 => C0 | K1 => C1 C0 | K5 => CK x | _ => CK K2 end).

(** Applications: over- and under-application, many arguments. *)
VMCDiff "app_over" (fun (f : t -> t -> t) (x : t) => (fun g : t -> t -> t => g x x) f).
VMCDiff "app_many" (fun (f : t -> t -> t -> t -> t -> t -> t) (a : t) => f a a a a a a).
VMCDiff "app_nontail" (fun (f : t -> t) (x : t) => C2 (f x) (f (f x))).

VMCDiffSummary.
