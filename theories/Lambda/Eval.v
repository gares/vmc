(** * L1: weak call-by-value evaluation with accumulators (M1 slice)

    Environment-based big-step semantics of the lambda IR, following the
    symbolic weak reduction of Grégoire and Leroy, "A compiled
    implementation of strong reduction" (ICFP 2002), section 3: a free
    variable is represented by an accumulator; applying an accumulator, or
    matching on one, accumulates the application or the match.

    Values follow the VM's (rocq/kernel/vmvalues.ml):
    - [Vclos ρ n body]: a closure of arity [n] (> 0) with environment [ρ];
      a partially applied closure is again a closure, whose environment
      starts with the arguments received so far (the VM's [Restart]
      closures);
    - [Vint ind tag]: a constant constructor (an immediate integer in the
      VM; [ind] is ghost, see Syntax.v);
    - [Vblock ind tag args]: a non-constant constructor ([ind] is ghost);
    - [Vaccu a stk]: an accumulator: an atom and a stack of zipper items
      ([Zapp], [Zswitch]); the stack is listed from the atom outwards, so
      the first item applies to the atom.

    In M1 the only atoms are free variables ([Aid (RelKey n)] in the VM);
    there are no [Zfix] or [Zproj] items (fixpoints and projections come in
    M2). A [Zswitch] item records the match annotation, the branches and the
    environment of the match ([vswitch] in the VM, without the return-type
    code). Successive applications of an accumulator push successive [Zapp]
    items; the VM merges them into one argument array, which the L2
    representation relation has to account for.

    Environments list the most recent binding first: variable [Lrel n] is
    the [n]-th element. Applying a closure to [v1 ... vk] evaluates its body
    in [rev [v1; ...; vk] ++ ρ]: the last argument is [Lrel 0]. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Lambda Require Import Syntax.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Inductive atom : Type :=
| Arel (n : nat).

Inductive value : Type :=
| Vclos (ρ : list value) (arity : nat) (body : lambda)
| Vint (ind : inductive) (tag : nat)
| Vblock (ind : inductive) (tag : nat) (args : list value)
| Vaccu (a : atom) (stk : list zitem)
with zitem : Type :=
| Zapp (args : list value)
| Zswitch (ci : case_info) (ρ : list value) (brs : lam_branches).

Abbreviation env := (list value).

Inductive eval : env -> lambda -> value -> Prop :=
| eval_rel ρ n v :
    nth_error ρ n = Some v ->
    eval ρ (Lrel n) v
| eval_lam ρ ids b :
    eval ρ (Llam ids b) (Vclos ρ #|ids| b)
| eval_app ρ f args vf vs v :
    eval_args ρ args vs ->
    eval ρ f vf ->
    apply vf vs v ->
    eval ρ (Lapp f args) v
| eval_int ρ ind tag :
    eval ρ (Lint ind tag) (Vint ind tag)
| eval_makeblock ρ ind tag args vs :
    eval_args ρ args vs ->
    eval ρ (Lmakeblock ind tag args) (Vblock ind tag vs)
| eval_case_int ρ ci sc brs tag b v :
    eval ρ sc (Vint (ci_ind ci) tag) ->
    nth_error (constant_branches brs) tag = Some b ->
    eval ρ b v ->
    eval ρ (Lcase ci sc brs) v
| eval_case_block ρ ci sc brs tag vs ids b v :
    eval ρ sc (Vblock (ci_ind ci) tag vs) ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    eval (List.rev vs ++ ρ) b v ->
    eval ρ (Lcase ci sc brs) v
| eval_case_accu ρ ci sc brs a stk :
    eval ρ sc (Vaccu a stk) ->
    eval ρ (Lcase ci sc brs) (Vaccu a (stk ++ [Zswitch ci ρ brs]))

with eval_args : env -> list lambda -> list value -> Prop :=
| eval_args_nil ρ : eval_args ρ [] []
| eval_args_cons ρ l ls v vs :
    eval ρ l v -> eval_args ρ ls vs -> eval_args ρ (l :: ls) (v :: vs)

(** [apply f vs v]: applying the value [f] to the non-empty list of
    arguments [vs] gives [v]. *)
with apply : value -> list value -> value -> Prop :=
| apply_exact ρ n b vs v :
    vs <> [] -> #|vs| = n ->
    eval (List.rev vs ++ ρ) b v ->
    apply (Vclos ρ n b) vs v
| apply_partial ρ n b vs :
    vs <> [] -> #|vs| < n ->
    apply (Vclos ρ n b) vs (Vclos (List.rev vs ++ ρ) (n - #|vs|) b)
| apply_over ρ n b vs1 vs2 v1 v :
    vs1 <> [] -> #|vs1| = n -> vs2 <> [] ->
    eval (List.rev vs1 ++ ρ) b v1 ->
    apply v1 vs2 v ->
    apply (Vclos ρ n b) (vs1 ++ vs2) v
| apply_accu a stk vs :
    vs <> [] ->
    apply (Vaccu a stk) vs (Vaccu a (stk ++ [Zapp vs])).

Scheme eval_mut := Induction for eval Sort Prop
  with eval_args_mut := Induction for eval_args Sort Prop
  with apply_mut := Induction for apply Sort Prop.
