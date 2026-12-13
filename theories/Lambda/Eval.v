(** * L1: weak call-by-value evaluation with accumulators

    Environment-based big-step semantics of the lambda IR, following the
    symbolic weak reduction of Grégoire and Leroy, "A compiled
    implementation of strong reduction" (ICFP 2002), section 3: a free
    variable is represented by an accumulator; applying an accumulator, or
    matching on one, accumulates the application or the match.

    Values follow the VM's (rocq/kernel/vmvalues.ml, rocq_values.h):
    - [Vclos ρ n body]: a closure of arity [n] (> 0) with environment [ρ];
      a partially applied closure is again a closure, whose environment
      starts with the arguments received so far (the VM's [Restart]
      closures);
    - [Vint tag]: a constant constructor, an immediate integer in the VM;
    - [Vblock tag args]: a non-constant constructor, a block of tag [tag]
      (from 1) whose fields are [args]; or a product, the VM's block
      [0_[dom | codom]] (vmvalues.ml:205), i.e. [Vblock 0 [vd; vc]] with
      [vd] the value of the domain and [vc] the closure of the codomain;
    - [Vaccu a args]: an accumulator, the VM's block
      [Closure_tag[accumulate | 2 | a | arg1 | ... | argn]]: an atom and
      ONE flat array of arguments. Applying an accumulator appends the new
      arguments to the old ones ([ACCUMULATE], rocq_interp.c, copies the
      old fields and pushes the new arguments after them).
    Atoms:
    - [Arel n]: a free variable ([Aid (RelKey n)], tag [ATOM_ID_TAG]);
    - [Aswitch acc ci ρ pt brs]: a match stuck on the accumulator [acc]
      ([ATOM_SWITCH_TAG] block [[acc | vswitch]] built by
      [MAKESWITCHBLOCK]); [ci], [pt], [brs] and [ρ] stand for the [vswitch]
      record: its annotation, its code (the return-type code [sw_type_code]
      and the branches [sw_code]) and its environment ([sw_env] together
      with the saved stack [sw_stk]). Matching on an accumulator gives a
      new accumulator with this atom and no argument. As in the VM, the
      return-type code is stored, not run: only readback and conversion
      run it ([Vmvalues.type_of_switch]);
    - [Asort s] and [Aind ind]: a sort and an inductive type, the atoms
      [Asort] and [Aind] of vmvalues.ml. As in the VM (the global constants
      [Const_sort], [Const_ind] of [Vmvalues.obj_of_str_const]), a sort or
      an inductive type evaluates to an accumulator with this atom and no
      argument.
    The other atoms of the VM (fixpoint, projection and cofixpoint atoms,
    [Aid] for constants and section variables) come with the constructs
    that create them (M2).

    Deviations from the VM, both unavoidable at this level: closures hold
    lambda code instead of bytecode, and a match on a closure, on a product
    (a block of tag 0, which the VM's [SWITCH] sends to the accumulator
    case) or on a constructor with no branch is stuck, where the VM jumps
    somewhere; none of them happens on well-typed terms.

    A local definition [Llet na d b] evaluates [d] and then [b] with the
    value of [d] as [Lrel 0] (the VM pushes it on the stack); a pre-built
    constant [Lval c] evaluates to the integer or block [c] stands for (the
    VM loads it from the global data).

    Environments list the most recent binding first: variable [Lrel n] is
    the [n]-th element. Applying a closure to [v1 ... vk] evaluates its body
    in [rev [v1; ...; vk] ++ ρ]: the last argument is [Lrel 0]. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From VMC.Lambda Require Import Syntax.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Inductive value : Type :=
| Vclos (ρ : list value) (arity : nat) (body : lambda)
| Vint (tag : nat)
| Vblock (tag : nat) (args : list value)
| Vaccu (a : atom) (args : list value)
with atom : Type :=
| Arel (n : nat)
| Aswitch (acc : value) (ci : case_info) (ρ : list value) (pt : lambda) (brs : lam_branches)
| Asort (s : sort)
| Aind (ind : inductive).

Abbreviation env := (list value).

(** The value of a structured constant: the integer or the block it stands
    for. *)
Fixpoint value_of_sconst (c : sconst) : value :=
  match c with
  | SCint tag => Vint tag
  | SCblock tag args => Vblock tag (map value_of_sconst args)
  end.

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
| eval_int ρ tag :
    eval ρ (Lint tag) (Vint tag)
| eval_makeblock ρ tag args vs :
    eval_args ρ args vs ->
    eval ρ (Lmakeblock tag args) (Vblock tag vs)
| eval_case_int ρ ci pt sc brs tag b v :
    eval ρ sc (Vint tag) ->
    nth_error (constant_branches brs) tag = Some b ->
    eval ρ b v ->
    eval ρ (Lcase ci pt sc brs) v
| eval_case_block ρ ci pt sc brs tag vs ids b v :
    eval ρ sc (Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    eval (List.rev vs ++ ρ) b v ->
    eval ρ (Lcase ci pt sc brs) v
| eval_case_accu ρ ci pt sc brs a args :
    eval ρ sc (Vaccu a args) ->
    eval ρ (Lcase ci pt sc brs) (Vaccu (Aswitch (Vaccu a args) ci ρ pt brs) [])
| eval_sort ρ s :
    eval ρ (Lsort s) (Vaccu (Asort s) [])
| eval_inductive ρ ind :
    eval ρ (Lind ind) (Vaccu (Aind ind) [])
| eval_prod ρ dom codom vd vc :
    eval ρ dom vd -> eval ρ codom vc ->
    eval ρ (Lprod dom codom) (Vblock 0 [vd; vc])
| eval_let ρ na d b vd v :
    eval ρ d vd -> eval (vd :: ρ) b v ->
    eval ρ (Llet na d b) v
| eval_val ρ c :
    eval ρ (Lval c) (value_of_sconst c)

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
| apply_accu a args vs :
    vs <> [] ->
    apply (Vaccu a args) vs (Vaccu a (args ++ vs)).

Scheme eval_mut := Induction for eval Sort Prop
  with eval_args_mut := Induction for eval_args Sort Prop
  with apply_mut := Induction for apply Sort Prop.
