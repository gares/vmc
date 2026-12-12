(** * Correctness of the bytecode compiler (M1 slice): L1 -> L2 simulation

    Running the code [compile_lam] produces for a lambda term on the
    abstract machine (Machine.v) simulates its evaluation in L1 (Eval.v).
    The proof is forward, in the style of Leroy's ZINC/CompCert compiler
    proofs; the emission layer (SimEmit.v) handles the peephole optimiser.

    - Side conditions on terms ([wf_lam]): constant tags are immediate
      ([is_immed]), block tags are in [1, 245) (no nested blocks), fewer
      than 245 non-constant and 2^24 constant branches, non-empty binders,
      applications and blocks, and scoping.
    - The arity of a matched block must be the number of binders of its
      branch: on well-typed terms this follows from typing; here [eval_ok]
      is [eval] with this condition as an extra premise (deviation, see
      PLAN.md).
    - [vrel]: the value relation; [env_rel]: environments (stack variable
      [i] is [sp[sz - in_stack[i]]], free variable at table position [q] is
      environment field [2 + q]).
    - Motives: [eval] forward, ending at the continuation ([matchk]) or, for
      continuations that return ([ret_drop]), at the state after RETURN;
      [apply] from a normalised entry state (after RESTART for a partial
      closure, ACCUMULATE for an accumulator). *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.
Set Warnings "-spurious-ssr-injection".

Module L := VMC.Lambda.Eval.

(** ** Evaluation with matching block arities

    [eval] (Eval.v) with the extra premise [#|ids| = #|vs|] in the rule of
    a match on a block. The VM relies on it (PUSHFIELDS pushes [#|ids|]
    fields); on well-typed terms it is a consequence of typing. *)
Inductive eval_ok : L.env -> lambda -> L.value -> Prop :=
| ok_rel ρ n v :
    nth_error ρ n = Some v ->
    eval_ok ρ (Lrel n) v
| ok_lam ρ ids b :
    eval_ok ρ (Llam ids b) (L.Vclos ρ #|ids| b)
| ok_app ρ f args vf vs v :
    eval_args_ok ρ args vs ->
    eval_ok ρ f vf ->
    apply_ok vf vs v ->
    eval_ok ρ (Lapp f args) v
| ok_int ρ tag :
    eval_ok ρ (Lint tag) (L.Vint tag)
| ok_makeblock ρ tag args vs :
    eval_args_ok ρ args vs ->
    eval_ok ρ (Lmakeblock tag args) (L.Vblock tag vs)
| ok_case_int ρ ci sc brs tag b v :
    eval_ok ρ sc (L.Vint tag) ->
    nth_error (constant_branches brs) tag = Some b ->
    eval_ok ρ b v ->
    eval_ok ρ (Lcase ci sc brs) v
| ok_case_block ρ ci sc brs tag vs ids b v :
    eval_ok ρ sc (L.Vblock tag vs) ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| ->
    eval_ok (List.rev vs ++ ρ) b v ->
    eval_ok ρ (Lcase ci sc brs) v
| ok_case_accu ρ ci sc brs a args :
    eval_ok ρ sc (L.Vaccu a args) ->
    eval_ok ρ (Lcase ci sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ brs) [])

with eval_args_ok : L.env -> list lambda -> list L.value -> Prop :=
| ok_args_nil ρ : eval_args_ok ρ [] []
| ok_args_cons ρ l ls v vs :
    eval_ok ρ l v -> eval_args_ok ρ ls vs -> eval_args_ok ρ (l :: ls) (v :: vs)

with apply_ok : L.value -> list L.value -> L.value -> Prop :=
| ok_apply_exact ρ n b vs v :
    vs <> [] -> #|vs| = n ->
    eval_ok (List.rev vs ++ ρ) b v ->
    apply_ok (L.Vclos ρ n b) vs v
| ok_apply_partial ρ n b vs :
    vs <> [] -> #|vs| < n ->
    apply_ok (L.Vclos ρ n b) vs (L.Vclos (List.rev vs ++ ρ) (n - #|vs|) b)
| ok_apply_over ρ n b vs1 vs2 v1 v :
    vs1 <> [] -> #|vs1| = n -> vs2 <> [] ->
    eval_ok (List.rev vs1 ++ ρ) b v1 ->
    apply_ok v1 vs2 v ->
    apply_ok (L.Vclos ρ n b) (vs1 ++ vs2) v
| ok_apply_accu a args vs :
    vs <> [] ->
    apply_ok (L.Vaccu a args) vs (L.Vaccu a (args ++ vs)).

Scheme eval_ok_mut := Induction for eval_ok Sort Prop
  with eval_args_ok_mut := Induction for eval_args_ok Sort Prop
  with apply_ok_mut := Induction for apply_ok Sort Prop.

Lemma eval_ok_eval :
  (forall ρ t v, eval_ok ρ t v -> L.eval ρ t v) /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> L.eval_args ρ ts vs) /\
  (forall f vs v, apply_ok f vs v -> L.apply f vs v).
Proof.
split; [|split].
- apply: (eval_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
- apply: (eval_args_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
- apply: (apply_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
Qed.

