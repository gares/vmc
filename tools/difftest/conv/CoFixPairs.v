(** Differential test of the conversion test (scripts/convdiff.sh) on
    cofixpoints: [Vconv.conv_cofix] (vconv.ml: [check_cofix], the same
    position in a block of the same size, then the types, then the bodies
    applied to fresh variables, [mk_cofix_body]); cofixpoints applied to
    arguments (an accumulator of a cofixpoint with arguments); cofixpoints
    forced by a match or a primitive projection (the cofixpoint is run and
    its accumulator updated); a cofixpoint against its unfolding; eta
    against a closure. On the model side the terms are quoted with
    [tCoFix] (each [rarg] the number of products of the type, as
    MetaRocq's quoter sets it) and translated by [vm_lambda_of_term], with
    its syntactic eta-expansion of the bodies. Every pair is well typed;
    the pairs with [_ill] have terms of different types. *)

Declare ML Module "vmc.difftest-plugin".

CoInductive stream : Set := scons : nat -> stream -> stream.

Set Primitive Projections.
CoInductive pstream : Set := pscons { phd : nat; ptl : pstream }.
Unset Primitive Projections.

Definition sfun : Set := nat -> stream.

(** * Equal, up to names *)

VMCConv "cofix_alpha"
  (cofix ones : stream := scons 1 ones)
  with (cofix c : stream := scons 1 c).
VMCConv "cofix_alpha_args"
  (cofix from (n : nat) : stream := scons n (from (S n)))
  with (cofix f (m : nat) : stream := scons m (f (S m))).
VMCConv "cofix_alpha_mutual"
  (cofix a : stream := scons 0 b with b : stream := scons 1 a for a)
  with (cofix x : stream := scons 0 y with y : stream := scons 1 x for x).
(** Bodies equal up to beta, types equal up to beta. *)
VMCConv "cofix_body_beta"
  (cofix from (n : nat) : stream := scons n ((fun k => from k) (S n)))
  with (cofix from (n : nat) : stream := scons n (from (S n))).
VMCConv "cofix_type_beta"
  (cofix from (n : (fun T : Set => T) nat) : stream := scons n (from (S n)))
  with (cofix from (n : nat) : stream := scons n (from (S n))).
(** Under a binder, with a free variable. *)
VMCConv "cofix_fv"
  (fun x : nat => cofix c : stream := scons x c)
  with (fun y : nat => cofix d : stream := scons y d).

(** * Different bodies *)

VMCConv "cofix_body_head"
  (cofix c : stream := scons 1 c)
  with (cofix c : stream := scons 2 c).
VMCConv "cofix_body_deep"
  (cofix c : stream := scons 1 (scons 2 c))
  with (cofix c : stream := scons 1 (scons 3 c)).
VMCConv "cofix_body_arg"
  (cofix from (n : nat) : stream := scons n (from (S n)))
  with (cofix from (n : nat) : stream := scons n (from (S (S n)))).
VMCConv "cofix_fv_diff"
  (fun x y : nat => cofix c : stream := scons x c)
  with (fun x y : nat => cofix c : stream := scons y c).
(** A cofixpoint against its own unrolling: the bodies differ
    ([conv_cofix] compares bodies, it does not unfold); the standard
    conversion does not unfold a cofixpoint outside a match either. *)
VMCConv "cofix_unrolled"
  (cofix c : stream := scons 1 c)
  with (cofix c : stream := scons 1 (scons 1 c)).

(** * Different types *)

(** Different types: not convertible ([conv_cofix] compares the types
    first); the terms have different types. *)
VMCConv "cofix_type_ill"
  (cofix c (n : nat) : stream := scons n (c n))
  with (cofix c (b : bool) : stream := scons 0 (c b)).
(** Types that differ in a domain, the bodies ignoring it. *)
VMCConv "cofix_type_ill2"
  (fun s : stream => cofix c (n : nat) : stream := s)
  with (fun s : stream => cofix c (n : bool) : stream := s).

(** * Mutual blocks: the index, the size of the block *)

VMCConv "cofix_index"
  (cofix a : stream := scons 0 b with b : stream := scons 0 a for a)
  with (cofix a : stream := scons 0 b with b : stream := scons 0 a for b).
VMCConv "cofix_index_same"
  (cofix a : stream := scons 0 b with b : stream := scons 1 a for b)
  with (cofix a : stream := scons 0 b with b : stream := scons 1 a for b).
VMCConv "cofix_block_size"
  (cofix a : stream := scons 0 a)
  with (cofix a : stream := scons 0 a with b : stream := scons 0 b for a).
VMCConv "cofix_mutual_sibling"
  (cofix a : stream := scons 0 b with b : stream := scons 1 a for a)
  with (cofix a : stream := scons 0 b with b : stream := scons 2 a for a).
VMCConv "cofix_mutual_args"
  (cofix ev (n : nat) : stream := scons n (od (S n))
   with od (n : nat) : stream := scons 0 (ev n) for od)
  with (cofix ev (n : nat) : stream := scons n (od (S n))
   with od (n : nat) : stream := scons 0 (ev n) for od).

(** * Applied to arguments (not forced) *)

VMCConv "cofix_applied"
  ((cofix from (n : nat) : stream := scons n (from (S n))) 3)
  with ((cofix from (n : nat) : stream := scons n (from (S n))) (S 2)).
VMCConv "cofix_applied_diff"
  ((cofix from (n : nat) : stream := scons n (from (S n))) 3)
  with ((cofix from (n : nat) : stream := scons n (from (S n))) 4).
VMCConv "cofix_partial"
  ((cofix f (a b : nat) : stream := scons a (f b a)) 1)
  with ((cofix f (a b : nat) : stream := scons a (f b a)) 1).
VMCConv "cofix_partial_full"
  (fun k : nat => (cofix f (a b : nat) : stream := scons a (f b a)) 1 k)
  with (fun k : nat => (cofix f (a b : nat) : stream := scons a (f b a)) 1 k).
VMCConv "cofix_applied_var"
  (fun k : nat => (cofix from (n : nat) : stream := scons n (from (S n))) k)
  with (fun k : nat => (cofix from (n : nat) : stream := scons n (from (S n))) (S k)).

(** * Forced by a match, by a primitive projection *)

VMCConv "cofix_forced_head"
  (match (cofix ones : stream := scons 1 ones) with scons x _ => x end)
  with 1.
VMCConv "cofix_forced_both"
  (match (cofix c : stream := scons 1 (scons 2 c)) with scons x _ => x end)
  with (match (cofix c : stream := scons 1 c) with scons x _ => x end).
VMCConv "cofix_forced_tail"
  (match (cofix from (n : nat) : stream := scons n (from (S n))) 3 with scons _ t => t end)
  with ((cofix from (n : nat) : stream := scons n (from (S n))) 4).
VMCConv "cofix_forced_tail_diff"
  (match (cofix from (n : nat) : stream := scons n (from (S n))) 3 with scons _ t => t end)
  with ((cofix from (n : nat) : stream := scons n (from (S n))) 3).
VMCConv "cofix_forced_tails"
  (match (cofix from (n : nat) : stream := scons n (from (S n))) 3 with scons _ t => t end)
  with (match (cofix from (n : nat) : stream := scons n (from (S n))) 2
        with scons _ t => match t with scons _ u => u end end).
(** A mutual block forced at each of its cofixpoints. *)
VMCConv "cofix_forced_mutual"
  (match (cofix a : stream := scons 0 b with b : stream := scons 1 a for a) with scons x _ => x end)
  with 0.
VMCConv "cofix_forced_mutual_tail"
  (match (cofix a : stream := scons 0 b with b : stream := scons 1 a for a)
   with scons _ t => match t with scons y _ => y end end)
  with 1.
VMCConv "cofix_forced_mutual_diff"
  (match (cofix a : stream := scons 0 b with b : stream := scons 1 a for b) with scons x _ => x end)
  with 0.
(** The tail of [ones] is [ones] itself: the accumulator after forcing
    (memoised, [cofix_evaluated_tag]) against a fresh one. *)
VMCConv "cofix_forced_self"
  (match (cofix ones : stream := scons 1 ones) with scons _ t => t end)
  with (cofix ones : stream := scons 1 ones).
VMCConv "cofix_proj_head"
  ((cofix ones : pstream := pscons 1 ones).(phd))
  with 1.
VMCConv "cofix_proj_both"
  ((cofix from (n : nat) : pstream := pscons n (from (S n))) 0).(ptl).(phd)
  with ((cofix from (n : nat) : pstream := pscons (S n) (from (S n))) 0).(phd).
VMCConv "cofix_proj_self"
  ((cofix ones : pstream := pscons 1 ones).(ptl))
  with (cofix ones : pstream := pscons 1 ones).
VMCConv "cofix_proj_tail_diff"
  ((cofix ones : pstream := pscons 1 ones).(ptl))
  with (cofix twos : pstream := pscons 2 twos).
(** Stuck on a variable on both sides: [match] and projection of an
    accumulator. *)
VMCConv "cofix_forced_var"
  (fun s : stream => match s with scons x _ => x end)
  with (fun s : stream => match s with scons y _ => y end).
VMCConv "cofix_proj_var"
  (fun s : pstream => s.(ptl).(phd))
  with (fun s : pstream => s.(ptl).(phd)).

(** * A cofixpoint against its unfolding under a match *)

VMCConv "cofix_unfold_match"
  (match (cofix c : stream := scons 1 c) with scons x t => scons x t end)
  with (scons 1 (cofix c : stream := scons 1 c)).
VMCConv "cofix_unfold_match_cofix"
  (match (cofix c : stream := scons 1 c) with scons x t => scons x t end)
  with (cofix c : stream := scons 1 c).
VMCConv "cofix_unfold_proj"
  (pscons (cofix ones : pstream := pscons 1 ones).(phd) (cofix ones : pstream := pscons 1 ones).(ptl))
  with (pscons 1 (cofix ones : pstream := pscons 1 ones)).

(** * Eta *)

(** A closure against a cofixpoint with an argument: [apply_whd] applies
    the cofixpoint to the fresh variable. *)
VMCConv "cofix_eta_closure"
  (fun k : nat => (cofix from (n : nat) : stream := scons n (from (S n))) k)
  with (cofix from (n : nat) : stream := scons n (from (S n))).
VMCConv "cofix_eta_closure_diff"
  (fun k : nat => (cofix from (n : nat) : stream := scons n (from (S n))) (S k))
  with (cofix from (n : nat) : stream := scons n (from (S n))).
(** Bodies with fewer abstractions than the type has products: both
    eta-expand them (genlambda's [Reduction.eta_expand]; the model's
    [eta_expand_syn]). *)
VMCConv "cofix_eta_body"
  (fun g : nat -> stream => cofix c : nat -> stream := g)
  with (fun g : nat -> stream => cofix c : nat -> stream := fun m => g m).
VMCConv "cofix_eta_body_diff"
  (fun g h : nat -> stream => cofix c : nat -> stream := g)
  with (fun g h : nat -> stream => cofix c : nat -> stream := fun m => h m).
VMCConv "cofix_eta_body2"
  (fun g : nat -> nat -> stream => cofix c (n : nat) : nat -> stream := g n)
  with (fun g : nat -> nat -> stream => cofix c (n m : nat) : stream := g n m).
(** A body that Rocq's expansion reduces ([whd_all]: a beta-redex whose
    head normal form is the abstraction) and the model does not. *)
VMCConv "cofix_eta_redex"
  (cofix c : nat -> stream := (fun f : nat -> stream => f) (fun m => scons m (c m)))
  with (cofix c (m : nat) : stream := scons m (c m)).

(** * Sorts: the problem CUMUL is kept at the head of the forced value
    and not in the types or bodies of cofixpoints ([conv_cofix] compares
    them for CONV). [lo < hi < top]. *)

Universe lo hi top.
Constraint lo < hi.
Constraint hi < top.
CoInductive sstream : Type := sscons (T : Type@{top}) (s : sstream).

VMCConv "cofix_sort_same"
  (cofix c : sstream := sscons Type@{lo} c)
  with (cofix c : sstream := sscons Type@{lo} c).
VMCConv "cofix_sort_body"
  (cofix c : sstream := sscons Type@{lo} c)
  with (cofix c : sstream := sscons Type@{hi} c).
VMCConv "cofix_sort_type_ill"
  (cofix c (A : Type@{lo}) : sstream := sscons A (c A))
  with (cofix c (A : Type@{hi}) : sstream := sscons A (c A)).
VMCConv "cofix_sort_forced"
  (match (cofix c : sstream := sscons Type@{lo} c) with sscons T _ => T end)
  with Type@{hi}.
VMCConv "cofix_sort_forced_rev"
  (match (cofix c : sstream := sscons Type@{hi} c) with sscons T _ => T end)
  with Type@{lo}.

(** * Outside the model's fragment (SKIP) *)

(** A type that is a constant: not syntactic products. *)
VMCConv "cofix_const_type"
  (cofix c : sfun := fun n => scons n (c (S n)))
  with (cofix c : sfun := fun n => scons n (c (S n))).

VMCConvSummary.
