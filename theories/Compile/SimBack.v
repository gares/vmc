(** * Termination of L1 from the termination of L2: the converse simulation

    The simulation of Sim.v goes forward: an L1 evaluation ([eval_ok]) of a
    term is matched by an L2 run of its compiled code. This file shows the
    converse for termination: if the L2 run of the compiled code of a term
    is finite (it reaches a state that cannot continue: STOP, or a stuck
    state), and the L1 evaluation of the term does not go wrong ([wrong]),
    then the term evaluates ([eval_ok]). More generally, in code where
    some levels [sl] are the function slots of [Vm.reduce_fix]'s copy of a
    block of fixpoints (Sim.v, [vr_slot]), the term evaluates without
    inspecting a slot ([eval_sl sl], [back_sl]) unless it goes wrong
    ([wrong sl]); [back] is the case [sl = noslot], for [eval_ok].

    ** Approach: backward through the forward simulation, by determinism

    A backward simulation proper (an L1 derivation rebuilt from an L2 run)
    would have to invert every compiled code sequence. Instead the proof
    reuses the forward simulation [sim_sl] for the sub-evaluations already
    obtained, and determinism of L2 for the rest:

    - [fin n s]: every run from [s] stops within [n] steps (the run is
      deterministic, so this is "the run from [s] reaches a final state in
      at most [n] steps"). It is kept along runs ([fin_star]) and decreases
      on a step ([fin_step]).
    - [back_sl]: for every [n], from a state matching the compiled code of [t]
      (the preconditions of [P_eval]) with [fin n s], [t] evaluates; same
      for argument lists ([B_args]) and applications ([B_apply], from the
      normalised entry state of [P_apply]). By induction on [n], then on
      the term (for [B_eval]) or on the number of arguments (for
      [B_apply]). Each case follows the forward case of Sim.v: the first
      sub-evaluation starts at [s]; once it is known to evaluate, [sim_sl]
      gives the state at which the next one starts (with the same [n],
      by [fin_star]); the code of an application reaches the entry state
      of the applied function through APPLY/APPTERM, a step, so that the
      application is evaluated at [n - 1] ([fin_plus]); a closure body is
      evaluated at the same [n], and an over-application continues with
      fewer arguments. Fixpoints follow [sim_fix] and [sim_apply_fix_*]
      ([back_apply_fix]): a block of fixpoints always evaluates; an
      application of the function [i] of a block is partial, stuck on an
      accumulator, or unfolds the body (entered by [fix_unfold_entry], at
      the same [n]), with too few, exactly enough or too many arguments;
      in the last case the remaining arguments are applied at [n - 1]
      (GRABREC is a step): they may be all the arguments, for a body
      without a leading lambda (GRAB -1) or a recursive argument after a
      let-in. Slots need no case of their own: applying a slot is applying
      an accumulator ([sl_apply_accu]), the body closure of a copy
      ([vr_fix_body]) is entered as a closure ([clos_entry]), and the two
      inspections of a bare slot are excluded by [~ wrong sl].
    - Cofixpoints ([B_force], [back_force]; all the motives are stated in
      the worlds larger than the one of the linking hypothesis, with the
      store invariant). A block of cofixpoints always evaluates, and so
      does a cofixpoint applied within its arity (in L1; the function of
      [B_apply] is related by [frelW], as in [P_applyW]). A match or a
      projection forces its argument: the forward simulation with a null
      forcing ([force_refl]) gives the state at the forcing point, a
      strict one ([sforce_point]: forcing an evaluated cofixpoint takes
      a step). There, on an evaluated cell, the memoised value is the
      value of the body by the store invariant, and is forced at
      [n - 1]; on an unevaluated one the machine calls the body, a
      step, so that the body evaluates at [n - 1], memoises its value
      ([cofix_memo_run]) and forces it at [n - 1]. The forward
      simulation with the forcing obtained ([force_sl]) then gives the
      state from which the match or the projection continues.
    - A continuation that returns needs, as in [P_eval]'s post-condition,
      the stack shape below the current frame: [shape_ok], a new
      precondition of [B_eval] (it holds at the body of a function, and is
      propagated to let bodies and to the branches of matches).

    ** L1 safety: [wrong]

    L1 is stuck on a match whose scrutinee is a closure, a fixpoint, a
    product (a block of tag 0), a constructor with no branch, or a block
    whose arity is not the number of binders of its branch ([eval_ok]), on
    the projection of a value that is not a block with the field or has
    a tag of 245 or more ([no_field]; PROJ does not skip the field 0 of a
    nested block: a record has one constructor, of tag 1), on
    the application of a constructor or a product, and on the application
    of a fixpoint, once it has enough arguments, whose recursive argument
    is neither a constructor nor an accumulator ([no_unfold]; also when
    the function is missing from the block, which [wf_lam] excludes). It
    is also stuck on a cofixpoint forced without all its arguments
    ([wrong_force]) or applied beyond its arity ([wap_cofix_arity]),
    where the VM runs the body on the arguments it has, or builds an
    accumulator with more arguments. The
    VM does not check any of this (a match on a closure takes the
    accumulator branch, a block with more fields than binders is accepted
    by PUSHFIELDS, GRABREC unfolds on any recursive argument that is not an
    accumulator): it relies on typing. With slots [sl], L1 also goes wrong
    on a match on a bare slot and on a bare slot as recursive argument
    (SWITCH and GRABREC would read the [Infix_tag] of the slot's closure).
    [wrong sl ρ t] says that the evaluation of [t] reaches such a point
    (the big-step "goes wrong" judgement, following [eval_ok]);
    [~ wrong sl ρ t] is the explicit hypothesis, L1 progress, that the VM's
    typing assumption provides. It is implied by L1 termination
    ([eval_sl_not_wrong], [eval_ok_not_wrong]), so the theorems with it
    generalise the ones with [eval_ok].

    Typing gives it for code of well-typed terms (Compile/Progress.v,
    [not_wrong_typed], [vm_not_wrong]): a closure denotes only a function
    ([Otr.lam_like]), whose type is a product, so it is never matched nor
    passed as a recursive argument; a fixpoint value has at most as many
    arguments as its recursive argument ([Progress.fixok]). The [_halting]
    theorems without [~ wrong] are in Main/HaltingTyped.v.

    ** Global constants

    [eval_ok], [eval_sl] and [wrong] read the table [G] of the compiled
    bodies of the constants. A constant evaluates by the linking
    hypothesis [const_slots] (Sim.v, a hypothesis of [back_sl], [back] and
    [compile_program_terminates]): a defined constant to the value of its
    body, which [const_slots] provides; a [BCconstant] to its
    accumulator. L1 goes wrong on a constant that is neither
    ([w_const]: an alias, or a constant missing from [G]). As in
    SimProgram.v, [compile_program_terminates_ext] runs the program in a
    code and global data extending its own. *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Machine Require Import Opcodes Values Machine PrimInt.
From VMC.Lambda Require Import Syntax.
From VMC.Spec Require Import PrimOps.
From VMC.Spec Require ArrOps.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile Sim SimProgram.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
Import ListNotations.

Open Scope nat_scope.

Module L := VMC.Lambda.Eval.

(** ** Going wrong *)

(** No rule of [eval_ok] applies to a match on [v]. *)
Definition no_branch (brs : lam_branches) (v : L.value) : Prop :=
  match v with
  | L.Vint n => nth_error (constant_branches brs) (L.int_tag n) = None
  | L.Vblock tag vs =>
      tag = 0 \/
      match nth_error (nonconstant_branches brs) (tag - 1) with
      | Some (ids, _) => #|ids| <> #|vs|
      | None => True
      end
  | L.Vclos _ _ _ | L.Vfix _ _ _ _ | L.Vuinst _ | L.Varr _ _ => True
  | L.Vaccu _ _ | L.Vcofix _ _ _ _ => False
  end.

(** No rule of [eval_ok] applies to the projection of index [n] of [v]:
    not a block, a block of tag 245 or more (nested in the VM, whose
    PROJ would read the wrong field), or a block without the field (L1 is
    stuck; the VM reads any non-accumulator's field). *)
Definition no_field (n : nat) (v : L.value) : Prop :=
  match v with
  | L.Vblock tag vs => last_non_constant_constructor_tag <= tag \/ nth_error vs n = None
  | L.Vaccu _ _ | L.Vcofix _ _ _ _ => False
  | _ => True
  end.

(** A recursive argument on which a fixpoint neither unfolds nor
    accumulates: neither a constructor nor an accumulator (a closure, a
    fixpoint or a product). The VM unfolds the fixpoint on it (GRABREC
    tests [Is_accu] only), L1 is stuck: the deviation of Eval.v. *)
Definition no_unfold (v : L.value) : Prop :=
  match v with L.Vaccu _ _ => False | _ => L.is_ctor_value v = false end.

(** [wrong sl ρ t]: the evaluation of [t] in [ρ] gets stuck. The levels
    [sl] are the function slots of [Vm.reduce_fix]'s copy of a block of
    fixpoints (Sim.v, [eval_sl]): L1 also goes wrong when it matches on a
    bare slot ([w_case_slot]) or when a fixpoint with enough arguments has
    a bare slot as recursive argument ([wap_fix_slot]), the two
    inspections that [eval_sl sl] excludes. With [noslot] these two cases
    are void ([slot noslot v] is [False]). The sub-evaluations are
    [eval_ok] ones (forgetting the slots, [eval_sl_ok]). *)
Inductive wrong (G : ctable) (sl : nat -> Prop) : L.env -> lambda -> Prop :=
| w_rel ρ n : nth_error ρ n = None -> wrong G sl ρ (Lrel n)
| w_app_args ρ f args : wrong_args G sl ρ args -> wrong G sl ρ (Lapp f args)
| w_app_f ρ f args : wrong G sl ρ f -> wrong G sl ρ (Lapp f args)
| w_app ρ f args vf vs :
    eval_args_ok G ρ args vs -> eval_ok G ρ f vf -> wrong_apply G sl vf vs -> wrong G sl ρ (Lapp f args)
| w_makeblock ρ tag args : wrong_args G sl ρ args -> wrong G sl ρ (Lmakeblock tag args)
| w_case_scrut ρ ci pt sc brs : wrong G sl ρ sc -> wrong G sl ρ (Lcase ci pt sc brs)
| w_case_nomatch ρ ci pt sc brs v :
    eval_ok G ρ sc v -> no_branch brs v -> wrong G sl ρ (Lcase ci pt sc brs)
| w_case_slot ρ ci pt sc brs v :
    eval_ok G ρ sc v -> slot sl v -> wrong G sl ρ (Lcase ci pt sc brs)
| w_case_int ρ ci pt sc brs n b :
    eval_ok G ρ sc (L.Vint n) -> nth_error (constant_branches brs) (L.int_tag n) = Some b ->
    wrong G sl ρ b -> wrong G sl ρ (Lcase ci pt sc brs)
| w_case_block ρ ci pt sc brs tag vs ids b :
    eval_ok G ρ sc (L.Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) -> #|ids| = #|vs| ->
    wrong G sl (List.rev vs ++ ρ) b -> wrong G sl ρ (Lcase ci pt sc brs)
| w_prod_dom ρ dom codom : wrong G sl ρ dom -> wrong G sl ρ (Lprod dom codom)
| w_prod_codom ρ dom codom : wrong G sl ρ codom -> wrong G sl ρ (Lprod dom codom)
| w_let_def ρ na d b : wrong G sl ρ d -> wrong G sl ρ (Llet na d b)
| w_let_body ρ na d b vd : eval_ok G ρ d vd -> wrong G sl (vd :: ρ) b -> wrong G sl ρ (Llet na d b)
| w_proj_arg ρ p c : wrong G sl ρ c -> wrong G sl ρ (Lproj p c)
| w_proj_nofield ρ p c v : eval_ok G ρ c v -> no_field (proj_arg p) v -> wrong G sl ρ (Lproj p c)
| w_proj_slot ρ p c v : eval_ok G ρ c v -> slot sl v -> wrong G sl ρ (Lproj p c)
(** A constant that is neither defined nor an accumulator in [G] (an
    alias, or a constant missing from the table): no rule of [eval_ok]
    applies. *)
| w_const ρ kn :
    (forall m b, G kn <> Some (BCdefined m b)) -> G kn <> Some BCconstant ->
    wrong G sl ρ (Lconst kn [])
(** The closure of the body of a polymorphic constant goes wrong on the
    instance, following [ok_const_inst]. *)
| w_const_inst ρ kn u mask b vf u' :
    G kn = Some (BCdefined_poly #|u| mask b) -> eval_ok G [] (mkLlam [anonR] b) vf ->
    L.inst_eval (L.cur_inst ρ) u = Some u' -> wrong_apply G sl vf [L.Vuinst u'] ->
    wrong G sl ρ (Lconst kn u)
(** A constant with an instance that is neither a polymorphic constant
    with as many universe variables nor an accumulator in [G]: no rule of
    [eval_ok] applies. *)
| w_const_inst_none ρ kn u :
    u <> [] -> (forall mask b, G kn <> Some (BCdefined_poly #|u| mask b)) -> G kn <> Some BCconstant ->
    wrong G sl ρ (Lconst kn u)
(** A match or a projection whose argument is a cofixpoint: forcing it
    goes wrong ([wrong_force]), or the forced value is one on which the
    match or the projection goes wrong as above. ([no_branch] and
    [no_field] are [False] on a cofixpoint.) *)
| w_case_force ρ ci pt sc brs v :
    eval_ok G ρ sc v -> wrong_force G sl v -> wrong G sl ρ (Lcase ci pt sc brs)
| w_case_cofix_nomatch ρ ci pt sc brs v0 v :
    eval_ok G ρ sc v0 -> L.is_cofix v0 -> force_ok G v0 v -> no_branch brs v ->
    wrong G sl ρ (Lcase ci pt sc brs)
| w_case_cofix_slot ρ ci pt sc brs v0 v :
    eval_ok G ρ sc v0 -> L.is_cofix v0 -> force_ok G v0 v -> slot sl v ->
    wrong G sl ρ (Lcase ci pt sc brs)
| w_case_cofix_int ρ ci pt sc brs v0 n b :
    eval_ok G ρ sc v0 -> L.is_cofix v0 -> force_ok G v0 (L.Vint n) ->
    nth_error (constant_branches brs) (L.int_tag n) = Some b ->
    wrong G sl ρ b -> wrong G sl ρ (Lcase ci pt sc brs)
| w_case_cofix_block ρ ci pt sc brs v0 tag vs ids b :
    eval_ok G ρ sc v0 -> L.is_cofix v0 -> force_ok G v0 (L.Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) -> #|ids| = #|vs| ->
    wrong G sl (List.rev vs ++ ρ) b -> wrong G sl ρ (Lcase ci pt sc brs)
| w_proj_force ρ p c v :
    eval_ok G ρ c v -> wrong_force G sl v -> wrong G sl ρ (Lproj p c)
| w_proj_cofix_nofield ρ p c v0 v :
    eval_ok G ρ c v0 -> L.is_cofix v0 -> force_ok G v0 v -> no_field (proj_arg p) v ->
    wrong G sl ρ (Lproj p c)
| w_proj_cofix_slot ρ p c v0 v :
    eval_ok G ρ c v0 -> L.is_cofix v0 -> force_ok G v0 v -> slot sl v ->
    wrong G sl ρ (Lproj p c)
(** An operation on primitive integers: an argument goes wrong; or some
    argument is not an immediate and [kn] is not a constant without body
    in [G] (no rule of [eval_ok] applies). *)
| w_prim_args ρ kn op args : wrong_args G sl ρ args -> wrong G sl ρ (Lprim kn op args)
| w_prim_const ρ kn op args vs :
    eval_args_ok G ρ args vs -> ~~ forallb L.is_imm vs -> G kn <> Some BCconstant ->
    wrong G sl ρ (Lprim kn op args)
(** An array literal: an element or the default goes wrong. *)
| w_parray_args ρ args def : wrong_args G sl ρ args -> wrong G sl ρ (Lparray args def)
| w_parray_def ρ args def : wrong G sl ρ def -> wrong G sl ρ (Lparray args def)
(** An operation on arrays, following [ok_camlprim] and
    [ok_camlprim_accu]: no type parameter, an argument goes wrong, no
    tested argument is a closure but the operation is stuck on the
    arguments, or one is and the parameter goes wrong or the fallback
    has no accumulator to apply. *)
| w_camlprim_nil ρ kn u op : wrong G sl ρ (Lcamlprim kn u op [])
| w_camlprim_args ρ kn u op p args :
    wrong_args G sl ρ args -> wrong G sl ρ (Lcamlprim kn u op (p :: args))
| w_camlprim_stuck ρ kn u op p args vs :
    eval_args_ok G ρ args vs -> ~~ existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
    ArrOps.arr_eval L.val_int L.val_arr op vs = None ->
    wrong G sl ρ (Lcamlprim kn u op (p :: args))
| w_camlprim_param ρ kn u op p args vs :
    eval_args_ok G ρ args vs -> existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
    wrong G sl ρ p -> wrong G sl ρ (Lcamlprim kn u op (p :: args))
| w_camlprim_const ρ kn u op p args vs :
    eval_args_ok G ρ args vs -> existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
    u = [] \/ G kn <> Some BCconstant ->
    wrong G sl ρ (Lcamlprim kn u op (p :: args))
(** A tested argument is a slot: [Is_accu] is false on its word. *)
| w_camlprim_slot ρ kn u op p args vs :
    eval_args_ok G ρ args vs -> Exists (slot sl) (firstn (L.arr_ntested op) vs) ->
    wrong G sl ρ (Lcamlprim kn u op (p :: args))
(** A tested argument is the bare function of a block of fixpoints: an
    infix pointer, on which [Is_accu] is false. *)
| w_camlprim_fix ρ kn u op p args vs :
    eval_args_ok G ρ args vs ->
    Exists (fun v => exists ρ' defs i, v = L.Vfix ρ' defs (S i) []) (firstn (L.arr_ntested op) vs) ->
    wrong G sl ρ (Lcamlprim kn u op (p :: args))

with wrong_args (G : ctable) (sl : nat -> Prop) : L.env -> list lambda -> Prop :=
| wa_head ρ l ls : wrong G sl ρ l -> wrong_args G sl ρ (l :: ls)
| wa_tail ρ l ls : wrong_args G sl ρ ls -> wrong_args G sl ρ (l :: ls)

(** [wrong_apply G sl f vs]: applying [f] to [vs] gets stuck. *)
with wrong_apply (G : ctable) (sl : nat -> Prop) : L.value -> list L.value -> Prop :=
| wap_notfun f vs : ~ is_fun f -> wrong_apply G sl f vs
| wap_exact ρ n b vs :
    #|vs| = n -> wrong G sl (List.rev vs ++ ρ) b -> wrong_apply G sl (L.Vclos ρ n b) vs
| wap_over_body ρ n b vs1 vs2 :
    #|vs1| = n -> vs2 <> [] -> wrong G sl (List.rev vs1 ++ ρ) b ->
    wrong_apply G sl (L.Vclos ρ n b) (vs1 ++ vs2)
| wap_over ρ n b vs1 vs2 v1 :
    #|vs1| = n -> vs2 <> [] -> eval_ok G (List.rev vs1 ++ ρ) b v1 -> wrong_apply G sl v1 vs2 ->
    wrong_apply G sl (L.Vclos ρ n b) (vs1 ++ vs2)
(** Fixpoints, following [ok_apply_fix_*]: no function [i] in the block,
    a recursive argument that is neither a constructor nor an accumulator
    (once there are enough arguments), a recursive argument that is a
    bare slot, or the unfolded body goes wrong. *)
| wap_fix_nodef ρ defs i args vs :
    nth_error defs i = None -> wrong_apply G sl (L.Vfix ρ defs i args) vs
| wap_fix_rarg ρ defs i args vs d vr :
    nth_error defs i = Some d -> nth_error (args ++ vs) (lf_rarg d) = Some vr -> no_unfold vr ->
    wrong_apply G sl (L.Vfix ρ defs i args) vs
| wap_fix_slot ρ defs i args vs d vr :
    nth_error defs i = Some d -> nth_error (args ++ vs) (lf_rarg d) = Some vr -> slot sl vr ->
    wrong_apply G sl (L.Vfix ρ defs i args) vs
| wap_fix_exact ρ defs i args vs d ids b vr :
    nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    #|args ++ vs| = #|ids| -> wrong G sl (List.rev (args ++ vs) ++ L.fix_env ρ defs) b ->
    wrong_apply G sl (L.Vfix ρ defs i args) vs
| wap_fix_over_body ρ defs i args vs vs1 vs2 d ids b vr :
    nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    args ++ vs = vs1 ++ vs2 -> #|vs1| = #|ids| -> vs2 <> [] ->
    wrong G sl (List.rev vs1 ++ L.fix_env ρ defs) b -> wrong_apply G sl (L.Vfix ρ defs i args) vs
| wap_fix_over ρ defs i args vs vs1 vs2 d ids b vr v1 :
    nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    args ++ vs = vs1 ++ vs2 -> #|vs1| = #|ids| -> vs2 <> [] ->
    eval_ok G (List.rev vs1 ++ L.fix_env ρ defs) b v1 -> wrong_apply G sl v1 vs2 ->
    wrong_apply G sl (L.Vfix ρ defs i args) vs
(** Cofixpoints, following [ok_apply_cofix]: no cofixpoint [i] in the
    block, or more arguments than the abstractions of the body (the VM
    allocates the accumulator all the same: it relies on typing). *)
| wap_cofix_nodef ρ defs i args vs :
    nth_error defs i = None -> wrong_apply G sl (L.Vcofix ρ defs i args) vs
| wap_cofix_arity ρ defs i args vs ty bd ids b :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|ids| < #|args ++ vs| ->
    wrong_apply G sl (L.Vcofix ρ defs i args) vs

(** [wrong_force G sl v]: forcing the cofixpoint [v] gets stuck
    (following [ok_force_cofix]): no cofixpoint [i] in the block, a
    number of arguments that is not the one of the body (the VM then
    returns a partial application, or applies the memoised value: the
    deviation of Eval.v), the body goes wrong, or forcing its value
    does. *)
with wrong_force (G : ctable) (sl : nat -> Prop) : L.value -> Prop :=
| wfo_nodef ρ defs i args :
    nth_error defs i = None -> wrong_force G sl (L.Vcofix ρ defs i args)
| wfo_arity ρ defs i args ty bd ids b :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|args| <> #|ids| ->
    wrong_force G sl (L.Vcofix ρ defs i args)
| wfo_body ρ defs i args ty bd ids b :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|args| = #|ids| ->
    wrong G sl (List.rev args ++ L.cofix_env ρ defs) b ->
    wrong_force G sl (L.Vcofix ρ defs i args)
| wfo_next ρ defs i args ty bd ids b v :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|args| = #|ids| ->
    eval_ok G (List.rev args ++ L.cofix_env ρ defs) b v -> wrong_force G sl v ->
    wrong_force G sl (L.Vcofix ρ defs i args).

(** The table and the slot levels are inferred from the goal. *)
Arguments w_rel {G sl}. Arguments w_app_args {G sl}. Arguments w_app_f {G sl}. Arguments w_app {G sl}.
Arguments w_makeblock {G sl}. Arguments w_case_scrut {G sl}. Arguments w_case_nomatch {G sl}.
Arguments w_case_slot {G sl}. Arguments w_case_int {G sl}. Arguments w_case_block {G sl}.
Arguments w_prod_dom {G sl}. Arguments w_prod_codom {G sl}. Arguments w_let_def {G sl}.
Arguments w_let_body {G sl}. Arguments w_proj_arg {G sl}. Arguments w_proj_nofield {G sl}.
Arguments w_proj_slot {G sl}. Arguments wa_head {G sl}. Arguments wa_tail {G sl}.
Arguments wap_notfun {G sl}. Arguments wap_exact {G sl}. Arguments wap_over_body {G sl}.
Arguments wap_over {G sl}. Arguments wap_fix_nodef {G sl}. Arguments wap_fix_rarg {G sl}.
Arguments wap_fix_slot {G sl}. Arguments wap_fix_exact {G sl}. Arguments wap_fix_over_body {G sl}.
Arguments wap_fix_over {G sl}. Arguments w_const {G sl}. Arguments w_const_inst {G sl}.
Arguments w_const_inst_none {G sl}.
Arguments w_case_force {G sl}. Arguments w_case_cofix_nomatch {G sl}.
Arguments w_case_cofix_slot {G sl}. Arguments w_case_cofix_int {G sl}.
Arguments w_case_cofix_block {G sl}. Arguments w_proj_force {G sl}.
Arguments w_proj_cofix_nofield {G sl}. Arguments w_proj_cofix_slot {G sl}.
Arguments wfo_nodef {G sl}. Arguments wfo_arity {G sl}. Arguments wfo_body {G sl}.
Arguments wfo_next {G sl}.
Arguments w_parray_args {G sl}. Arguments w_parray_def {G sl}. Arguments w_camlprim_nil {G sl}.
Arguments w_camlprim_args {G sl}. Arguments w_camlprim_stuck {G sl}.
Arguments w_camlprim_param {G sl}. Arguments w_camlprim_const {G sl}. Arguments w_camlprim_fix {G sl}.
Arguments wap_cofix_nodef {G sl}. Arguments wap_cofix_arity {G sl}.

Lemma not_wrong_fun {G sl} f vs : ~ wrong_apply G sl f vs -> is_fun f.
Proof. by case: f => // *; match goal with H : ~ _ |- _ => case: H; apply: wap_notfun => - [] end. Qed.

(** Without slots, a match or a recursive argument never is a bare slot. *)
Lemma noslot_not v : ~ slot noslot v.
Proof. by case=> n [_ []]. Qed.

(** ** [~ wrong] is weaker than L1 termination *)

Lemma no_unfold_ctor v : no_unfold v -> L.is_ctor_value v -> False.
Proof. by case: v => //= t vs ->. Qed.

(** The rules for fixpoints that cannot both apply. *)
Ltac fix_contra :=
  first
  [ done
  | congruence
  | match goal with Hf : ~ is_fun _ |- _ => exact (Hf I) end
  | match goal with Hn : nth_error _ _ = Some _ |- _ => have := nth_error_Some_length Hn; lia end
  | match goal with H : is_true (L.is_ctor_value (L.Vaccu _ _)) |- _ => by inversion H end
  | match goal with H : no_unfold ?v, H' : is_true (L.is_ctor_value ?v) |- _ =>
      case: (no_unfold_ctor _ H H') end
  | match goal with H : no_unfold (L.Vaccu _ _) |- _ => exact (False_ind _ H) end
  | lia
  | len_contra
  | match goal with E : _ ++ _ = _ ++ _ |- _ =>
      have := f_equal (@length _) E; rw !length_app => ?; len_contra end ].


(** A bare slot is an accumulator, never a constructor. *)
Lemma slot_ctor sl v : slot sl v -> L.is_ctor_value v -> False.
Proof. by case=> n [-> _]. Qed.

(** Forcing is deterministic, and its result is not a cofixpoint. *)
Lemma force_ok_det G v w w' : force_ok G v w -> force_ok G v w' -> w = w'.
Proof.
move=> H; elim: H w' => [v0 Hv|ρ defs i args ty bd ids b v0 w0 Hd Hb Hl Hev _ IH] w' H';
  inversion H'; subst => //; unify_eqs.
have E := (eval_ok_det G).1 _ _ _ Hev _ ltac:(eassumption); subst.
exact: IH.
Qed.

Lemma force_sl_not_cofix G sl v w : force_sl G sl v w -> L.is_cofix w = false.
Proof. by move/(force_sl_ok G sl)/(force_ok_force G)/L.force_not_cofix. Qed.

(** The cases of [eval_sl_not_wrong] closed by the shape of a value: a
    value that is not a cofixpoint is not forced. *)
Ltac nw_abs :=
  solve [ done
        | match goal with H : wrong_force _ _ _ |- _ => by inversion H end
        | match goal with H : is_true (L.is_cofix _) |- _ => by move: H end
        | match goal with H : slot _ _ |- _ => by case: H => ? [] end ].

(** An evaluation does not go wrong: [~ wrong sl] (L1 progress) is
    implied by L1 termination without inspecting slots. *)
Lemma wrong_poly_inst G sl b vf u' :
  eval_ok G [] (mkLlam [anonR] b) vf -> wrong_apply G sl vf [L.Vuinst u'] ->
  wrong G sl [L.Vuinst u'] (poly_inst_body b).
Proof.
rw mkLlam_anon /poly_inst_body => Hf; inversion Hf; subst => Hw.
case: (decompose_Llam b) Hw => [[|id ids] body] /= Hw; inversion Hw; subst => //=.
all: try by case: H.
all: try by match goal with E : _ ++ _ = [_], H1 : _ <> [], H2 : _ <> [] |- _ =>
  move: E H1 H2; clear; case: vs1 vs2 => [|? [|? ?]] [|? ?] end.
all: match goal with E : _ ++ _ = [_], H1 : #|_| = _, H2 : _ <> [] |- _ =>
  by move: E H1 H2; clear; case: vs1 vs2 => [|? [|? ?]] [|? ?] end.
Qed.

Lemma not_wrong_const_inst G sl ρ kn u mask b u' :
  u <> [] -> G kn = Some (BCdefined_poly #|u| mask b) -> L.inst_eval (L.cur_inst ρ) u = Some u' ->
  ~ wrong G sl [L.Vuinst u'] (poly_inst_body b) -> ~ wrong G sl ρ (Lconst kn u).
Proof.
move=> Hu Hg Hi Hn H; inversion H; subst; first by case: Hu.
- rw Hg in H2; rw Hi in H5; case: H2 => E1 E2; case: H5 => E3; subst.
  exact: Hn (wrong_poly_inst _ _ _ _ _ H3 H6).
- by match goal with Hp : forall _ _, _ <> _ |- _ => exact: Hp _ _ Hg end.
Qed.

Lemma slot_closure sl vs : Exists (slot sl) vs -> existsb L.is_closure_val vs.
Proof. by elim=> [v l [n [-> _]]|v l _ IH] //=; rw IH orbT. Qed.

Lemma fix_closure vs :
  Exists (fun v => exists ρ' defs i, v = L.Vfix ρ' defs (S i) []) vs -> existsb L.is_closure_val vs.
Proof. by elim=> [v l [ρ' [defs [i ->]]]|v l _ IH] //=; rw IH orbT. Qed.

Lemma eval_sl_not_wrong_all G sl :
  (forall ρ t v, eval_sl G sl ρ t v -> ~ wrong G sl ρ t) /\
  (forall ρ ts vs, eval_args_sl G sl ρ ts vs -> ~ wrong_args G sl ρ ts) /\
  (forall f vs v, apply_sl G sl f vs v -> ~ wrong_apply G sl f vs) /\
  (forall v w, force_sl G sl v w -> ~ wrong_force G sl v).
Proof.
have [Hde [Hda Hdp]] := eval_ok_det G.
have [Ho [Hoa Hop]] := eval_sl_ok G sl.
have Hdf := force_ok_det G.
have Hof := force_sl_ok G sl.
have Hsi : forall t, ~ slot sl (L.Vint t) by move=> t [n [E _]].
have Hsb : forall t vs, ~ slot sl (L.Vblock t vs) by move=> t vs [n [E _]].
apply: eval_sl_all_mut.
- by move=> ρ n v E H; inversion H; congruence.
- by move=> ρ ids b H; inversion H.
- move=> ρ f args vf vs v Ha IHa Hf IHf _ IHp H; inversion H; subst => //.
  have E1 := Hda _ _ _ (Hoa _ _ _ Ha) _ ltac:(eassumption).
  have E2 := Hde _ _ _ (Ho _ _ _ Hf) _ ltac:(eassumption).
  by subst; apply: IHp.
- by move=> ρ tag H; inversion H.
- by move=> ρ tag args vs _ IHa H; inversion H; subst.
- move=> ρ ci pt sc brs tag b v Hs IHs Hb _ IHb H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst;
    first [ nw_abs
          | by match goal with Hn : no_branch _ _ |- _ => move: Hn; rw /no_branch Hb end
          | by case: E => ?; subst; apply: IHb; congruence ].
- move=> ρ ci pt sc brs tag vs ids b v Hs IHs Ht Hb Hl _ IHb H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst;
    first [ nw_abs
          | by match goal with Hn : no_branch _ _ |- _ => move: Hn; rw /no_branch Hb; case; lia end
          | by case: E => ? ?; subst; apply: IHb; congruence ].
- by move=> ρ ci pt sc brs a args Hs IHs Hns H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst; nw_abs.
- by move=> ρ s0 _ H; inversion H.
- by move=> ρ ind H; inversion H.
- by move=> ρ d cd vd vc _ IHd _ IHc H; inversion H; subst.
- move=> ρ na d b vd v Hd IHd _ IHb H; inversion H; subst => //.
  by have E := Hde _ _ _ (Ho _ _ _ Hd) _ ltac:(eassumption); subst.
- by move=> ρ c0 H; inversion H.
- by move=> ρ init defs H; inversion H.
- move=> ρ p c tag vs v Hs IHs Ht Hn H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); subst;
    first [ nw_abs
          | by match goal with Hn' : no_field _ _ |- _ =>
                 move: Hn'; rw /no_field Hn => -[|//]; lia end ].
- by move=> ρ p c a args Hs IHs Hns H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); subst; nw_abs.
- move=> ρ kn m b v Hg _ H; inversion H; subst; [|congruence|congruence].
  by match goal with Hn : forall _ _, _ <> _ |- _ => exact: Hn _ _ Hg end.
- move=> ρ kn Hg H; inversion H; subst; [|congruence|congruence].
  by match goal with Hn : _ <> Some BCconstant |- _ => exact: Hn Hg end.
- by move=> ρ i H; inversion H.
- move=> ρ kn op args xs r Ha IHa Hr H; inversion H; subst; first [ by [] | by case: IHa | idtac ];
    have E := Hda _ _ _ (Hoa _ _ _ Ha) _ ltac:(eassumption); subst;
    first [ by match goal with Hn : forall _, _ <> _ |- _ => exact: Hn _ erefl end
          | by match goal with Hn : is_true (~~ _) |- _ => rw forallb_is_imm_Vint in Hn end ].
- move=> ρ kn op args vs Ha IHa Hi Hg H; inversion H; subst; first [ by [] | by case: IHa | idtac ];
    have E := Hda _ _ _ (Hoa _ _ _ Ha) _ ltac:(eassumption); subst;
    first [ by match goal with Hn : is_true (forallb _ _) |- _ => rw Hn in Hi end
          | by match goal with Hn : _ <> Some BCconstant |- _ => exact: Hn Hg end ].
- by move=> ρ init defs H; inversion H.
- (* a match on a cofixpoint forced to a constant constructor *)
  move=> ρ ci pt sc brs ρc defs i args tag b v Hs IHs Hf IHf Hb _ IHb H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst;
    try nw_abs;
    have E2 := Hdf _ _ _ (Hof _ _ Hf) ltac:(eassumption); try discriminate E2; subst;
    first [ nw_abs
          | by match goal with Hn : no_branch _ _ |- _ => move: Hn; rw /no_branch Hb end
          | by case: E2 => ?; subst; apply: IHb; congruence ].
- (* forced to a block *)
  move=> ρ ci pt sc brs ρc defs i args tag vs ids b v Hs IHs Hf IHf Ht Hb Hl _ IHb H;
    inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst;
    try nw_abs;
    have E2 := Hdf _ _ _ (Hof _ _ Hf) ltac:(eassumption); try discriminate E2; subst;
    first [ nw_abs
          | by match goal with Hn : no_branch _ _ |- _ => move: Hn; rw /no_branch Hb; case; lia end
          | by case: E2 => ? ?; subst; apply: IHb; congruence ].
- (* forced to an accumulator *)
  by move=> ρ ci pt sc brs ρc defs i args a aargs Hs IHs Hf IHf Hns H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst;
    try nw_abs;
    have E2 := Hdf _ _ _ (Hof _ _ Hf) ltac:(eassumption); try discriminate E2; subst; nw_abs.
- (* a projection of a cofixpoint forced to a block *)
  move=> ρ p c ρc defs i args tag vs v Hs IHs Hf IHf Ht Hn H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst;
    try nw_abs;
    have E2 := Hdf _ _ _ (Hof _ _ Hf) ltac:(eassumption); try discriminate E2; subst;
    first [ nw_abs
          | by match goal with Hn' : no_field _ _ |- _ =>
                 move: Hn'; rw /no_field Hn => -[|//]; lia end ].
- (* forced to an accumulator *)
  by move=> ρ p c ρc defs i args a aargs Hs IHs Hf IHf Hns H; inversion H; subst => //;
    have E := Hde _ _ _ (Ho _ _ _ Hs) _ ltac:(eassumption); try discriminate E; subst;
    try nw_abs;
    have E2 := Hdf _ _ _ (Hof _ _ Hf) ltac:(eassumption); try discriminate E2; subst; nw_abs.
- by move=> ρ s0 ι _ _ H; inversion H.
- by move=> ρ ind u u' _ _ H; inversion H.
- by move=> ρ kn u m b u' v Hu Hg Hi _ IHb; exact: not_wrong_const_inst Hu Hg Hi IHb.
- by move=> ρ kn u u' Hu Hg _ H; inversion H; subst; [case: Hu|congruence|congruence].
- by move=> ρ args def vs vd _ IHa _ IHd H; inversion H; subst; [exact: IHa|exact: IHd].
- move=> ρ kn u op p args vs r Ha IHa Hn He H; inversion H; subst; first exact: IHa.
  all: have E := Hda _ _ _ (Hoa _ _ _ Ha) _ ltac:(eassumption); subst.
  all: first [congruence | by match goal with Hx : is_true (existsb _ _) |- _ => rw Hx in Hn end
    | by match goal with Hs : Exists _ _ |- _ => move: Hn; rw (slot_closure _ _ Hs) end
    | by match goal with Hs : Exists _ _ |- _ => move: Hn; rw (fix_closure _ Hs) end].
- move=> ρ kn u u' op p args vp vs Hp IHp Ha IHa Hx Hnf Hu Hk Hi H; inversion H; subst; first exact: IHa.
  all: have E := Hda _ _ _ (Hoa _ _ _ Ha) _ ltac:(eassumption); subst.
  + by match goal with Hn : is_true (~~ _) |- _ => rw Hx in Hn end.
  + exact: IHp.
  + by match goal with Ho : _ \/ _ |- _ => case: Ho; congruence end.
  + by match goal with Hs : Exists _ _ |- _ =>
      case/Exists_exists: Hs => v [Hin Hs]; case: (proj1 (Forall_forall _ _) Hnf v Hin) => _ /(_ Hs) end.
  + by match goal with Hs : Exists _ _ |- _ =>
      case/Exists_exists: Hs => v [Hin [ρ' [defs [i Ev]]]];
      case: (proj1 (Forall_forall _ _) Hnf v Hin) => /(_ ρ' defs i Ev) end.
- by move=> ρ H; inversion H.
- by move=> ρ l ls v vs _ IHl _ IHls H; inversion H; subst.
- move=> ρ n b vs v Hne Hn _ IHb H; inversion H; subst; first [done|lia|len_contra].
- move=> ρ n b vs Hne Hn H; inversion H; subst; first [done|lia|len_contra].
- move=> ρ n b vs1 vs2 v1 v Hne1 Hn Hne2 Hb IHb Hp IHa H; inversion H; subst;
    try solve [done|lia|len_contra].
  + match goal with E : _ ++ _ = _ ++ _ |- _ =>
      have [E1 E2] := app_inj_length_l _ _ _ _ E ltac:(congruence) end; subst; exact: IHb.
  + match goal with E : _ ++ _ = _ ++ _ |- _ =>
      have [E1 E2] := app_inj_length_l _ _ _ _ E ltac:(congruence) end; subst.
    have E := Hde _ _ _ (Ho _ _ _ Hb) _ ltac:(eassumption); subst; exact: IHa.
- move=> a args vs Hne H; inversion H; subst.
  by match goal with Hf : ~ is_fun _ |- _ => exact (Hf I) end.
- by move=> ρ defs i args vs d Hne Hd Hle H; inversion H; subst; unify_eqs; fix_contra.
- by move=> ρ defs i args vs d a aargs Hne Hd Hn Hns H; inversion H; subst; unify_eqs;
    fix_contra.
- move=> ρ defs i args vs d ids b vr v Hne Hd Hb Hn Hc Hl _ IHb H; inversion H; subst; unify_eqs;
    first [exact: IHb|fix_contra|exact: slot_ctor ltac:(eassumption) Hc].
- by move=> ρ defs i args vs d ids b vr Hne Hd Hb Hn Hc Hl H; inversion H; subst; unify_eqs;
    first [fix_contra|exact: slot_ctor ltac:(eassumption) Hc].
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v Hne Hd Hb Hn Hc E Hl1 Hne2 Hb1 IHb _ IHa H;
    inversion H; subst; unify_eqs; try solve [fix_contra|exact: slot_ctor ltac:(eassumption) Hc].
  + by split_same; exact: IHb.
  + split_same; have E1 := Hde _ _ _ (Ho _ _ _ Hb1) _ ltac:(eassumption); subst; exact: IHa.
- (* a cofixpoint applied within its arity *)
  by move=> ρ defs i args vs ty bd ids b Hne Hd Hb Hl H; inversion H; subst; unify_eqs;
    fix_contra.
- by move=> v Hv H; inversion H; subst.
- (* forcing a cofixpoint with all its arguments *)
  move=> ρ defs i args ty bd ids b v w Hd Hb Hl Hev IHe Hf IHf H; inversion H; subst; unify_eqs;
    try solve [done|congruence|lia].
  by have E := Hde _ _ _ (Ho _ _ _ Hev) _ ltac:(eassumption); subst.
Qed.

Lemma eval_sl_not_wrong G sl :
  (forall ρ t v, eval_sl G sl ρ t v -> ~ wrong G sl ρ t) /\
  (forall ρ ts vs, eval_args_sl G sl ρ ts vs -> ~ wrong_args G sl ρ ts) /\
  (forall f vs v, apply_sl G sl f vs v -> ~ wrong_apply G sl f vs).
Proof. by have [? [? [? _]]] := eval_sl_not_wrong_all G sl. Qed.

(** Without slots: [~ wrong noslot] is implied by L1 termination. *)
Lemma eval_ok_not_wrong G :
  (forall ρ t v, eval_ok G ρ t v -> ~ wrong G noslot ρ t) /\
  (forall ρ ts vs, eval_args_ok G ρ ts vs -> ~ wrong_args G noslot ρ ts) /\
  (forall f vs v, apply_ok G f vs v -> ~ wrong_apply G noslot f vs).
Proof.
have [H1 [H2 H3]] := eval_sl_not_wrong G noslot; have [O1 [O2 O3]] := eval_ok_sl G.
split; last split.
- by move=> ρ t v /O1 /H1.
- by move=> ρ ts vs /O2 /H2.
- by move=> f vs v /O3 /H3.
Qed.

(** Conversely, an evaluation that does not go wrong at the slots [sl]
    inspects none of them. *)
Section OkSl.
Context (G : ctable) (sl : nat -> Prop).
Create HintDb wrongc.
#[local] Hint Constructors wrong wrong_args wrong_apply wrong_force : wrongc.

Ltac nw := match goal with
  | Hn : ~ wrong _ _ _ _ |- ~ _ => let X := fresh in move=> X; apply Hn; by eauto 7 with wrongc
  | Hn : ~ wrong_args _ _ _ _ |- ~ _ => let X := fresh in move=> X; apply Hn; by eauto 7 with wrongc
  | Hn : ~ wrong_apply _ _ _ _ |- ~ _ => let X := fresh in move=> X; apply Hn; by eauto 7 with wrongc
  | Hn : ~ wrong_force _ _ _ |- ~ _ => let X := fresh in move=> X; apply Hn; by eauto 7 with wrongc
  end.

Ltac fin := solve [ repeat first
  [ eassumption | done | lia
  | match goal with IH : ~ _ -> _ |- _ => eapply IH; nw end
  | nw ] ].

Tactic Notation "c" uconstr(x) := intros; eapply x; fin.

Lemma eval_sl_of_ok_all :
  (forall ρ t v, eval_ok G ρ t v -> ~ wrong G sl ρ t -> eval_sl G sl ρ t v) /\
  (forall ρ ts vs, eval_args_ok G ρ ts vs -> ~ wrong_args G sl ρ ts -> eval_args_sl G sl ρ ts vs) /\
  (forall f vs v, apply_ok G f vs v -> ~ wrong_apply G sl f vs -> apply_sl G sl f vs v) /\
  (forall v w, force_ok G v w -> ~ wrong_force G sl v -> force_sl G sl v w).
Proof.
apply: eval_ok_all_mut;
[> c sl_rel | c sl_lam | c sl_app | c sl_int | c sl_makeblock | c sl_case_int | c sl_case_block
 | c sl_case_accu | c sl_sort | c sl_inductive | c sl_prod | c sl_let | c sl_val | c sl_fix
 | c sl_proj | c sl_proj_accu | c sl_const | c sl_const_accu
 | c sl_uint | c sl_prim | c sl_prim_accu | c sl_cofix | c sl_case_cofix_int
 | c sl_case_cofix_block | c sl_case_cofix_accu | c sl_proj_cofix | c sl_proj_cofix_accu
 | c sl_sort_inst | c sl_inductive_inst
 | (move=> ρ kn u mask b vf u' v Hu Hk Hf _ Hi _ IHa Hnw;
    apply: (sl_const_inst _ _ _ _ _ _ _ _ Hu Hk Hi); apply: (poly_inst_ok_sl _ _ _ _ _ _ Hf (IHa _)) => Hw;
    apply: Hnw; exact: w_const_inst Hk Hf Hi Hw)
 | c sl_const_accu_inst | c sl_parray | c sl_camlprim
 | (move=> ρ kn u u' op p args vp vs Hp IHp Ha IHa Hx Hnf Hu Hk Hi Hnw;
    apply: sl_camlprim_accu; [eapply IHp; nw|eapply IHa; nw|exact Hx| |exact Hu|exact Hk|exact Hi];
    apply/Forall_forall => v Hv; split; first exact: (proj1 (Forall_forall _ _) Hnf v Hv);
    move=> Hs; apply: Hnw; apply: w_camlprim_slot Ha _; apply/Exists_exists; by exists v)
 | c sl_args_nil | c sl_args_cons
 | c sl_apply_exact | c sl_apply_partial | c sl_apply_over | c sl_apply_accu | c sl_apply_fix_partial
 | c sl_apply_fix_accu | c sl_apply_fix_exact | c sl_apply_fix_grab | c sl_apply_fix_over
 | c sl_apply_cofix | c sl_force_done | c sl_force_cofix ].
Qed.

End OkSl.

(** ** Applications of the closure of the body of a polymorphic constant

    The VM applies this closure to the instance and the arguments at
    once ([compile_constant]); L1 applies it to the instance, then
    applies the value to the arguments. *)

Lemma poly_clos_ok G b :
  eval_ok G [] (mkLlam [anonR] b) (L.Vclos [] (S #|(decompose_Llam b).1|) (decompose_Llam b).2).
Proof. rw mkLlam_anon; exact: ok_lam. Qed.

Lemma inst_eval_total md ρ u :
  mode_ok md ρ -> (if md is Bound nu then Universes.closedu_level_instance nu u else true) ->
  exists u', L.inst_eval (L.cur_inst ρ) u = Some u'.
Proof.
case: md => [/= -> _|nu]; first by exists u.
move=> [ι [-> [Hl _]]]; rw /L.inst_eval /Universes.closedu_level_instance.
elim: u => [|l u IH] /=; first by eexists.
move=> /andP [Hl0 /IH [u' Eu]]; rw Eu.
case: l Hl0 => [||n] /=; try by eexists.
move=> /Nat.ltb_lt Hn.
by case E: (nth_error ι n) => [x|]; [eexists|move/nth_error_None: E; lia].
Qed.

Lemma poly_apply_split G sl mm body u' vs v :
  vs <> [] -> apply_sl G sl (L.Vclos [] (S mm) body) (L.Vuinst u' :: vs) v ->
  exists vf, apply_sl G sl (L.Vclos [] (S mm) body) [L.Vuinst u'] vf /\ apply_sl G sl vf vs v.
Proof.
move=> Hne H; inversion H; subst.
- have Hm : 0 < mm by move: H6 => /= [<-]; case: (vs) Hne => //= *; lia.
  exists (L.Vclos [L.Vuinst u'] mm body); split.
    have -> : L.Vclos [L.Vuinst u'] mm body =
              L.Vclos (List.rev [L.Vuinst u'] ++ []) (S mm - #|[L.Vuinst u']|) body by rw /= Nat.sub_0_r.
    by apply: sl_apply_partial => //=; lia.
  apply: sl_apply_exact => //; first by move: H6 => /= [].
  by move: H7; rw /= app_nil_r.
- exists (L.Vclos [L.Vuinst u'] mm body); split.
    have -> : L.Vclos [L.Vuinst u'] mm body =
              L.Vclos (List.rev [L.Vuinst u'] ++ []) (S mm - #|[L.Vuinst u']|) body by rw /= Nat.sub_0_r.
    by apply: sl_apply_partial => //=; move: H6 => /=; lia.
  have -> : L.Vclos (List.rev (L.Vuinst u' :: vs) ++ []) (S mm - #|L.Vuinst u' :: vs|) body =
            L.Vclos (List.rev vs ++ [L.Vuinst u']) (mm - #|vs|) body by rw /= app_nil_r.
  by apply: sl_apply_partial => //; move: H6 => /=; lia.
- case: vs1 H3 H4 H5 H8 => [//|a vs1] E _ H5 H8; case: E => <- E; subst vs.
  clear H Hne.
  case: mm H5 => [|mm] H5.
    case: vs1 H5 H8 => [|? ?] //= _ H8.
    by exists v1; split => //; apply: sl_apply_exact.
  exists (L.Vclos [a] (S mm) body); split.
    have -> : L.Vclos [a] (S mm) body = L.Vclos (List.rev [a] ++ []) (S (S mm) - #|[a]|) body by [].
    by apply: sl_apply_partial => //=; lia.
  apply: sl_apply_over H6 _ H9 => //.
  + by case: vs1 H5 {H8} => //.
  + by move: H5 => /= [].
  + by move: H8; rw /= app_nil_r.
Qed.

Lemma poly_wrong_split G sl mm body u' vs :
  wrong_apply G sl (L.Vclos [] (S mm) body) (L.Vuinst u' :: vs) ->
  wrong_apply G sl (L.Vclos [] (S mm) body) [L.Vuinst u'] \/
  exists vf, apply_ok G (L.Vclos [] (S mm) body) [L.Vuinst u'] vf /\ wrong_apply G sl vf vs.
Proof.
move=> H; inversion H; subst.
- by case: H0.
- case: vs H H4 H5 => [|v0 vs] H H4 H5; first by left; apply: wap_exact.
  move: H4 => /= [<-]; right; exists (L.Vclos [L.Vuinst u'] (S #|vs|) body); split.
    by apply: (ok_apply_partial [] (S (S #|vs|)) body [L.Vuinst u']) => //=; lia.
  by apply: wap_exact => //; move: H5; rw /= app_nil_r.
- match goal with E : _ ++ _ = _ :: _ |- _ => move: E end.
  case: vs1 H4 H6 => [|a vs1] H4 H6 //= [<- E]; subst vs; clear H.
  case: mm H4 => [|mm] /= [Hl].
    by case: vs1 Hl H6 => // _ H6; left; apply: wap_exact.
  right; exists (L.Vclos [a] (S mm) body); split.
    by apply: (ok_apply_partial [] (S (S mm)) body [a]) => //=; lia.
  by apply: wap_over_body => //; move: H6; rw /= app_nil_r.
- match goal with E : _ ++ _ = _ :: _ |- _ => move: E end.
  case: vs1 H4 H6 => [|a vs1] H4 H6 //= [<- E]; subst vs; clear H.
  case: mm H4 => [|mm] /= [Hl].
    case: vs1 Hl H6 => // _ H6; right; exists v1; split => //.
    by apply: ok_apply_exact.
  right; exists (L.Vclos [a] (S mm) body); split.
    by apply: (ok_apply_partial [] (S (S mm)) body [a]) => //=; lia.
  by apply: wap_over H7 => //; move: H6; rw /= app_nil_r.
Qed.

(** ** Finite runs *)

Section Fin.
Context {off : nat} (c : code) (gd : list value).

(** ACCUMULATE on an environment that fails [Dyn.accu_env_ok]. The
    machine continues there, but the forward simulation never reaches such
    a state ([Dyn.dyn]), so a run to one is treated as a finished run:
    then the term evaluates, and the run of its simulation, which passes
    through the same state, meets [Dyn.dyn] (Main/Slice.v,
    [compile_program_accu_ok_nw]). *)
Definition bad (s : state) : Prop :=
  exists p, decode c (st_pc s) = Some (Iaccumulate, p) /\ ~ Dyn.accu_env_ok (st_env s).

Lemma accu_env_ok_dec env : Dyn.accu_env_ok env \/ ~ Dyn.accu_env_ok env.
Proof.
case: env; try by left.
move=> cp info [|a fs].
  by right => /(_ _ _ _ erefl) [? [? [? _]]].
case Ec: (is_cofix_atom a).
  by right => /(_ _ _ _ erefl) [a' [args [[<- _] E]]]; rw Ec in E.
by left => ? ? ? [_ _ <-]; exists a, fs.
Qed.

Lemma bad_dec s : bad s \/ ~ bad s.
Proof.
case Ed: (decode c (st_pc s)) => [[i p]|]; last by right => -[p [E _]]; rw Ed in E.
case: (accu_env_ok_dec (st_env s)) => Hok.
  by right => -[p' [E H]]; apply: H.
destruct i; try by right => -[p' [E _]]; rw Ed in E.
by left; exists p.
Qed.

Lemma dyn_not_bad s : Dyn.dyn c s -> ~ bad s.
Proof. by move=> Hd [p [E H]]; apply: H; exact: (Hd _ _ E). Qed.

(** A state from which the machine cannot continue (STOP, or stuck),
    or a [bad] state. *)
Definition final (s : state) : Prop := (forall s', ~ step_rel c gd s (Continue s')) \/ bad s.

(** [fin n s]: the run from [s] reaches a final state within [n] steps. *)
Inductive fin : nat -> state -> Prop :=
| fin_end n s : final s -> fin n s
| fin_more n s s' : step_rel c gd s (Continue s') -> fin n s' -> fin (S n) s.

Lemma fin_le m n s : fin m s -> m <= n -> fin n s.
Proof.
move=> H; elim: H n => [m0 s0 Hf|m0 s0 s1 Hs _ IH] n Hle; first exact: fin_end.
case: n Hle => [|n] Hle; first lia.
by apply: fin_more Hs (IH n _); lia.
Qed.

(** A step of the simulation, which meets [Dyn.gdyn]. *)
Lemma fin_step n s s' :
  fin n s -> step_rel c gd s (Continue s') -> Dyn.gdyn off c s -> exists m, n = S m /\ fin m s'.
Proof.
case=> [n0 s0 [Hf|Hb]|n0 s0 s1 Hs Hfin] Hs' Hd; first by case: (Hf _ Hs').
  by case: (dyn_not_bad _ Hd.1 Hb).
by have [E] := step_rel_det _ _ _ _ _ Hs Hs'; subst s1; exists n0.
Qed.

Lemma fin_star n s s' : fin n s -> Dyn.gstar (off:=off) c gd s s' -> fin n s'.
Proof.
move=> Hf Hs; elim: Hs n Hf => [s0|s0 s1 s2 Hst Hd _ IH] n Hf //.
have [m [-> Hm]] := fin_step _ _ _ Hf Hst Hd.
by apply: fin_le (IH _ Hm) _; lia.
Qed.

Lemma fin_plus n s s1 s2 :
  fin n s -> Dyn.gstar (off:=off) c gd s s1 -> step_rel c gd s1 (Continue s2) -> Dyn.gdyn off c s1 ->
  exists m, n = S m /\ fin m s2.
Proof. by move=> Hf Hs; apply: fin_step (fin_star _ _ _ Hf Hs). Qed.

(** A step, then a run. *)
Lemma fin_step_star n s s1 s2 :
  fin n s -> step_rel c gd s (Continue s1) -> Dyn.gdyn off c s -> Dyn.gstar (off:=off) c gd s1 s2 ->
  exists m, n = S m /\ fin m s2.
Proof.
move=> Hf Hst Hd Hs; have [m [-> Hm]] := fin_step _ _ _ Hf Hst Hd.
by exists m; split => //; apply: fin_star Hm Hs.
Qed.

(** A run between two different states has a first step. *)
Lemma star_inv s s' :
  star c gd s s' -> s = s' \/ exists s1, step_rel c gd s (Continue s1) /\ star c gd s1 s'.
Proof. by case=> [s0|s0 s1 s2 H1 H2]; [left|right; exists s1]. Qed.

Lemma fin_of_star s s' : star c gd s s' -> final s' -> exists n, fin n s.
Proof.
elim=> [s0|s0 s1 s2 Hst _ IH] Hf; first by exists 0; apply: fin_end.
case: (bad_dec s0) => Hb; first by exists 0; apply: fin_end; right.
by have [n Hn] := IH Hf; exists (S n); apply: fin_more Hst Hn.
Qed.

(** A run to a [bad] state. *)
Lemma final_bad s : bad s -> final s.
Proof. by right. Qed.

Lemma final_halt s : step_rel c gd s (Halt s) -> final s.
Proof. by move=> H; left => s' H'; have := step_rel_det _ _ _ _ _ H H'. Qed.

Lemma final_stuck s : step c gd s = None -> final s.
Proof. by move=> H; left => s' /step_sound; rw H. Qed.

End Fin.


(** ** The converse simulation, code in context *)

(** Forgetting the slots. *)
Lemma ok_of_sl {G sl} ρ t v : eval_sl G sl ρ t v -> eval_ok G ρ t v.
Proof. exact: (proj1 (eval_sl_ok G sl)). Qed.

Lemma ok_of_args_sl {G sl} ρ ts vs : eval_args_sl G sl ρ ts vs -> eval_args_ok G ρ ts vs.
Proof. exact: (proj1 (proj2 (eval_sl_ok G sl))). Qed.

Lemma eval_args_sl_length {G sl} ρ ls vs : eval_args_sl G sl ρ ls vs -> #|ls| = #|vs|.
Proof. by move/ok_of_args_sl/eval_args_ok_length. Qed.

Section Back.
Context {off : nat}.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
(** The slot levels (Sim.v, [Section Rel]). *)
Variable (sl : nat -> Prop).
(** The compiled bodies of the global constants, and the linking
    hypothesis on their global data slots (Sim.v). *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
(** The world the run starts in, in which the global data are loaded;
    the motives below quantify over the larger worlds. *)
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak sl G W).

#[local] Abbreviation eval_ok := (eval_ok G).
#[local] Abbreviation eval_args_ok := (eval_args_ok G).
#[local] Abbreviation apply_ok := (apply_ok G).
#[local] Abbreviation force_ok := (force_ok G).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation eval_args_sl := (eval_args_sl G).
#[local] Abbreviation apply_sl := (apply_sl G).
#[local] Abbreviation force_sl := (force_sl G).
#[local] Abbreviation wrong := (wrong G).
#[local] Abbreviation wrong_args := (wrong_args G).
#[local] Abbreviation wrong_apply := (wrong_apply G).
#[local] Abbreviation wrong_force := (wrong_force G).

#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation Placed := (Placed ge c gd lpos).
#[local] Abbreviation Funs := (Funs ge c gd lpos).
#[local] Abbreviation matchk := (matchk (off:=off) ge c gd lpos).
#[local] Abbreviation star := (star c gd).
#[local] Abbreviation fin := (fin c gd).
#[local] Abbreviation norm := (norm c gd).
#[local] Abbreviation force_point := (force_point (off:=off) c gd).
#[local] Abbreviation vrelW := (vrelW ge c gd lpos ak sl).
#[local] Abbreviation frelW := (frelW ge c gd lpos ak sl G).
#[local] Abbreviation env_relW := (env_relW (off:=off) ge c gd lpos ak sl).
#[local] Abbreviation store_invW := (store_invW ge c gd lpos ak sl G).
#[local] Abbreviation body_at := (body_at ge c gd lpos).
#[local] Abbreviation gmode := (gmode ge).
#[local] Abbreviation env_at := (env_at ge c gd lpos ak sl).
#[local] Abbreviation sim := (sim_sl (off:=off) ge c gd lpos ak sl G W Hcs).
#[local] Abbreviation compile_lam_makeblock := (compile_lam_makeblock ge).
#[local] Abbreviation compile_lam_app := (compile_lam_app ge).
#[local] Abbreviation compile_lam_prod := (compile_lam_prod ge lpos ak sl).
#[local] Abbreviation case_spec := (case_spec ge lpos ak sl).
#[local] Abbreviation nth_add_param := (nth_add_param lpos ak sl).
#[local] Abbreviation ens_step := (ens_step (off:=off) ge c gd lpos).
#[local] Abbreviation code_at := (matchk_at (off:=off) ge c gd lpos).
#[local] Abbreviation branch_at := (branch_at (off:=off) ge c gd lpos).
#[local] Abbreviation branch_env := (branch_env ge c gd lpos ak sl).
#[local] Abbreviation app_prefix := (app_prefix ge c gd lpos ak sl G).
#[local] Abbreviation case_force := (case_force ge c gd lpos ak sl G).
#[local] Abbreviation proj_entry := (proj_entry ge c gd lpos ak sl G).
#[local] Abbreviation clos_entry := (clos_entry ge c gd lpos ak sl).
#[local] Abbreviation fix_unfold_entry := (fix_unfold_entry ge c gd lpos ak sl).
#[local] Abbreviation fun_enter := (fun_enter (off:=off) ge c gd lpos ak sl).
#[local] Abbreviation call_body := (call_body (off:=off) ge c gd lpos ak sl G).
#[local] Abbreviation call_cofix_body := (call_cofix_body (off:=off) ge c gd lpos ak sl G).
#[local] Abbreviation cofix_body_pre := (cofix_body_pre (off:=off) ge c gd lpos ak sl).
#[local] Abbreviation norm_entry := (norm_entry ge c gd lpos ak sl G).
#[local] Abbreviation env_rel_param := (env_rel_param ge c gd lpos ak sl).
#[local] Abbreviation env_rel_local := (env_rel_local ge c gd lpos ak sl).
#[local] Abbreviation env_rel_push := (env_rel_push ge c gd lpos ak sl).
#[local] Abbreviation env_mono := (env_relW_mono ge c gd lpos ak sl).
#[local] Abbreviation vrels_mono := (Forall2_vrelW_mono ge c gd lpos ak sl).
#[local] Abbreviation mode_tail := (mode_tail ge c gd lpos ak sl).
#[local] Abbreviation mode_tail0 := (mode_tail0 ge c gd lpos ak sl).
#[local] Abbreviation mode_npops := (mode_npops ge c gd lpos ak sl).
#[local] Abbreviation mode_branch := (mode_branch ge c gd lpos).
#[local] Abbreviation mode_nopop := (mode_nopop ge c gd lpos).
#[local] Abbreviation vrel_fun := (vrel_fun ge c gd lpos ak sl).
#[local] Abbreviation funs_le := (funs_le ge c gd lpos).
#[local] Abbreviation switch_placed := (switch_placed ge c gd lpos).
#[local] Abbreviation cenv_ok_push := (cenv_ok_push lpos ak sl).
#[local] Abbreviation cenv_ok_param := (cenv_ok_param lpos ak sl).
#[local] Abbreviation cenv_ok_local := (cenv_ok_local lpos ak sl).
#[local] Abbreviation cenv_ok_le := (cenv_ok_le lpos ak sl).
#[local] Abbreviation cenv_ok_fenv := (cenv_ok_fenv lpos ak sl).
#[local] Abbreviation norm_star := (norm_star c gd).
#[local] Abbreviation norm_gstar := (norm_gstar (off:=off) ge c gd lpos ak sl).
#[local] Abbreviation matchk_dec := (Sim.matchk_dec ge c gd lpos).
#[local] Abbreviation ctrl_dec := (ctrl_dec ge c gd lpos).
#[local] Abbreviation ret_exec := (ret_exec ge c gd lpos ak sl).
(** The runs of the simulation ([Dyn.gstar]) as runs. *)
#[local] Abbreviation gs := (Dyn.gstar_star _ _ _ _).

(** The stack below the current frame, for a continuation that returns
    ([P_evalW]'s post-condition quantifies over it). *)
Definition shape_ok (cont : bytecodes) (R : regs) : Prop :=
  forall k, ret_drop cont = Some k ->
    exists extras ra e x rest, stack_shape k R extras ra e x rest.

Lemma shape_none cont R : ret_drop cont = None -> shape_ok cont R.
Proof. by move=> E k; rw E. Qed.

(** A forcing point ([force_point]) where, on an evaluated cofixpoint,
    the machine takes at least one step before it is back with the
    memoised value (a cofixpoint whose body evaluates to itself is
    forced for ever, in L1 as on the machine). *)
Definition sforce_point (rp : codeptr) : Prop :=
  force_point rp /\
  forall R l cl f r, rpend off R -> r_accu R = Vref l -> nth_error (r_store R) l = Some cl ->
    cell_atom cl = Vblock atom_cofixevaluated_tag [f; r] ->
    exists s1, step_rel c gd (at_pc rp R) (Continue s1) /\ Dyn.gdyn off c (at_pc rp R) /\
      Dyn.gstar (off:=off) c gd s1 (at_pc rp (set_accu R r)).

Lemma switch_sforce_point lsw lc lb lacc typ annot sz rest :
  placed (lpos lsw) (emit_code (Kswitch lc lb :: Klabel lacc ::
                                Kmakeswitchblock typ lsw annot sz :: rest)) ->
  (Z.of_nat #|lb| < 256)%Z -> (Z.of_nat #|lc| < 2 ^ 24)%Z -> nth_error lb 0 = Some lacc ->
  sforce_point (Cpos (lpos lsw)).
Proof.
move=> Hpl Hb Hc H0; split; first exact: (switch_force_point (off:=off) ge c gd lpos ak sl) Hpl Hb Hc H0.
move=> [sp ac en ex σ] l cl f r HpR /= Ea Hcl Hat; subst ac.
set R0 := mkRegs sp (Vref l) en ex σ.
have [Hd [_ [Htb _]]] := decode_switch ge c gd lpos lc lb _ _ Hb Hc (switch_placed _ _ _ _ Hpl).
have Hplacc : placed (lpos lacc)
    (emit_code (Klabel lacc :: Kmakeswitchblock typ lsw annot sz :: rest)).
  exact: (placed_label _ _ _ _ [Kswitch lc lb] _ _ _ Hpl).
have [? [_ [_ Hm2]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ R0 Hplacc ltac:(pend)).
have [q [Eq Hplq]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm2 erefl.
have {}Eq : lpos lacc = q by case: Eq.
have [id [Hgd [Hdm Hpl5]]] := decode_msb _ _ _ _ _ _ _ _ _ _ Hplq.
exists (at_pc (Cpos (lpos lacc)) R0); split.
  rw /at_pc /= (_ : lpos lacc = lpos lsw + 2 + (lpos lacc - (lpos lsw + 2)))%Z; first lia.
  apply: SR_switch_ref Hd _ _; first by case: (lb) H0 => //= *; lia.
  by have := Htb _ _ H0; rw Nat.add_0_r.
split; first by eapply Dyn.gdyn_at; [exact: Hd|move=> t /=|pend].
rw Eq; apply: Dyn.gstar_one.
- apply: (SR_makeswitchblock_cofixeval _ _ _ _ _ _ _ _ _ _ _ _ (cell_atom cl) r _ Hdm) => //.
  + by rw /= Hcl.
  + by rw Hat.
  + by rw Hat.
- eapply Dyn.gdyn_at; [exact: Hdm| |pend].
  rw /Dyn.dyn_instr /=; split; last split => //.
  + rw Hcl Hat => atom' [<-]; split => //.
    by split => // t0 [<-]; rw /atom_cofixevaluated_tag; lia.
  + move=> atom args /=; rw Hcl Hat => -[<-] /= E; exfalso.
    by rw /atom_cofix_tag /atom_cofixevaluated_tag in E; congruence.
Qed.

Lemma proj_sforce_point q n p :
  decode c (Cpos q) = Some (Iproj n, p) -> (p - 2 = q)%Z -> sforce_point (Cpos q).
Proof.
move=> Hd Ep; split; first exact: (proj_force_point (off:=off) c gd lpos ak sl) Hd Ep.
move=> [sp ac en ex σ] l cl f r HpR /= Ea Hcl Hat; subst ac.
exists (at_pc (Cpos q) (mkRegs sp r en ex σ)); split; last split; last exact: Dyn.gstar_refl.
- rw /at_pc /= -{2}Ep.
  apply: (SR_proj_cofixeval _ _ _ _ _ _ _ _ _ (cell_atom cl) r _ Hd) => //.
  + by rw /= Hcl.
  + by rw Hat.
  + by rw Hat.
- eapply Dyn.gdyn_at; [exact: Hd| |pend].
  rw /Dyn.dyn_instr /=; split.
    by rw Hcl Hat => _ atom [<-]; split => //; split => // t0 [<-];
      rw /atom_cofix_tag /atom_cofixevaluated_tag; lia.
  split => //; split; first by move=> t' [<-]; rw /closure_tag; lia.
  move=> atom args /=; rw Hcl Hat => -[<-] /= E; exfalso.
  by rw /atom_cofix_tag /atom_cofixevaluated_tag in E; congruence.
Qed.

(** Forcing a value to itself, a null run: the forward simulation then
    gives the state at a forcing point before the value is forced. *)
Lemma force_refl v : P_forceA (off:=off) ge c gd lpos ak sl G W v v.
Proof.
move=> W' HW rp R wv Hfp HpR Hvw Ea Hinv.
exists W', wv, (at_pc rp R); split; first exact: wle_refl.
split; first exact: Dyn.gstar_refl.
do 2 (split => //).
by case: R Ea {Hfp HpR Hvw Hinv} => ? ? ? ? ? /= <-.
Qed.

(** The rules of [eval_sl] and of [wrong] for a match and a projection,
    whether their argument is a cofixpoint (forced) or not. *)
Lemma case_int_sl ρ ci pt sc brs v0 n b v :
  eval_sl sl ρ sc v0 -> force_sl sl v0 (L.Vint n) ->
  nth_error (constant_branches brs) (L.int_tag n) = Some b -> eval_sl sl ρ b v ->
  eval_sl sl ρ (Lcase ci pt sc brs) v.
Proof.
move=> Hc Hf Hb Hv; inversion Hf; subst; first exact: sl_case_int Hc Hb Hv.
exact: sl_case_cofix_int Hc Hf Hb Hv.
Qed.

Lemma case_block_sl ρ ci pt sc brs v0 tag vs ids b v :
  eval_sl sl ρ sc v0 -> force_sl sl v0 (L.Vblock tag vs) -> 0 < tag ->
  nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) -> #|ids| = #|vs| ->
  eval_sl sl (List.rev vs ++ ρ) b v -> eval_sl sl ρ (Lcase ci pt sc brs) v.
Proof.
move=> Hc Hf Ht Hb Hl Hv; inversion Hf; subst; first exact: sl_case_block Hc Ht Hb Hl Hv.
exact: sl_case_cofix_block Hc Hf Ht Hb Hl Hv.
Qed.

Lemma case_accu_sl ρ ci pt sc brs v0 a args :
  eval_sl sl ρ sc v0 -> force_sl sl v0 (L.Vaccu a args) -> ~ slot sl (L.Vaccu a args) ->
  eval_sl sl ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ pt brs) []).
Proof.
move=> Hc Hf Hns; inversion Hf; subst; first exact: sl_case_accu Hc Hns.
exact: sl_case_cofix_accu Hc Hf Hns.
Qed.

Lemma proj_block_sl ρ p cx v0 tag vs v :
  eval_sl sl ρ cx v0 -> force_sl sl v0 (L.Vblock tag vs) ->
  tag < last_non_constant_constructor_tag -> nth_error vs (proj_arg p) = Some v ->
  eval_sl sl ρ (Lproj p cx) v.
Proof.
move=> Hc Hf Ht Hn; inversion Hf; subst; first exact: sl_proj Hc Ht Hn.
exact: sl_proj_cofix Hc Hf Ht Hn.
Qed.

Lemma proj_accu_sl ρ p cx v0 a args :
  eval_sl sl ρ cx v0 -> force_sl sl v0 (L.Vaccu a args) -> ~ slot sl (L.Vaccu a args) ->
  eval_sl sl ρ (Lproj p cx) (L.Vaccu (L.Aproj (proj_arg p) (L.Vaccu a args)) []).
Proof.
move=> Hc Hf Hns; inversion Hf; subst; first exact: sl_proj_accu Hc Hns.
exact: sl_proj_cofix_accu Hc Hf Hns.
Qed.

Lemma wrong_case_nomatch ρ ci pt sc brs v0 v :
  eval_ok ρ sc v0 -> force_ok v0 v -> no_branch brs v -> wrong sl ρ (Lcase ci pt sc brs).
Proof.
move=> Hc Hf Hn; inversion Hf; subst; first exact: (w_case_nomatch _ _ _ _ _ _ Hc Hn).
exact: (w_case_cofix_nomatch _ _ _ _ _ _ _ Hc erefl Hf Hn).
Qed.

Lemma wrong_case_slot ρ ci pt sc brs v0 v :
  eval_ok ρ sc v0 -> force_ok v0 v -> slot sl v -> wrong sl ρ (Lcase ci pt sc brs).
Proof.
move=> Hc Hf Hn; inversion Hf; subst; first exact: (w_case_slot _ _ _ _ _ _ Hc Hn).
exact: (w_case_cofix_slot _ _ _ _ _ _ _ Hc erefl Hf Hn).
Qed.

Lemma wrong_case_int ρ ci pt sc brs v0 n b :
  eval_ok ρ sc v0 -> force_ok v0 (L.Vint n) ->
  nth_error (constant_branches brs) (L.int_tag n) = Some b -> wrong sl ρ b ->
  wrong sl ρ (Lcase ci pt sc brs).
Proof.
move=> Hc Hf Hb Hw; inversion Hf; subst; first exact: (w_case_int _ _ _ _ _ _ _ Hc Hb Hw).
exact: (w_case_cofix_int _ _ _ _ _ _ _ _ Hc erefl Hf Hb Hw).
Qed.

Lemma wrong_case_block ρ ci pt sc brs v0 tag vs ids b :
  eval_ok ρ sc v0 -> force_ok v0 (L.Vblock tag vs) -> 0 < tag ->
  nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) -> #|ids| = #|vs| ->
  wrong sl (List.rev vs ++ ρ) b -> wrong sl ρ (Lcase ci pt sc brs).
Proof.
move=> Hc Hf Ht Hb Hl Hw; inversion Hf; subst;
  first exact: (w_case_block _ _ _ _ _ _ _ _ _ Hc Ht Hb Hl Hw).
exact: (w_case_cofix_block _ _ _ _ _ _ _ _ _ _ Hc erefl Hf Ht Hb Hl Hw).
Qed.

Lemma wrong_proj_nofield ρ p cx v0 v :
  eval_ok ρ cx v0 -> force_ok v0 v -> no_field (proj_arg p) v -> wrong sl ρ (Lproj p cx).
Proof.
move=> Hc Hf Hn; inversion Hf; subst; first exact: (w_proj_nofield _ _ _ _ Hc Hn).
exact: (w_proj_cofix_nofield _ _ _ _ _ Hc erefl Hf Hn).
Qed.

Lemma wrong_proj_slot ρ p cx v0 v :
  eval_ok ρ cx v0 -> force_ok v0 v -> slot sl v -> wrong sl ρ (Lproj p cx).
Proof.
move=> Hc Hf Hn; inversion Hf; subst; first exact: (w_proj_slot _ _ _ _ Hc Hn).
exact: (w_proj_cofix_slot _ _ _ _ _ Hc erefl Hf Hn).
Qed.

(** The motives: from a state matching the code (the preconditions of
    [P_evalW], [P_argsW], [P_applyW], [P_forceW], in a world [W1] larger
    than [W]) whose run stops within [n] steps, the evaluation does not
    diverge. *)
Definition B_eval (n : nat) (ρ : L.env) (t : lambda) : Prop :=
  ~ wrong sl ρ t ->
  forall W1 md r sz cont code st st' FV tt s R, wle W W1 -> mode_ok md ρ ->
    wf_lamM md #|ρ| t -> compile_lam (gmode md) r t sz cont st = (code, st') -> fv_ok st ->
    is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
    cenv_ok r sz tt -> matchk code s R -> env_relW W1 ρ r sz FV R -> store_invW W1 (r_store R) -> npops cont <= sz ->
    (forall k, tail_ret cont = Some k -> k = sz) -> shape_ok cont R ->
    fin n s -> exists v, eval_sl sl ρ t v.

Definition B_args (n : nat) (ρ : L.env) (ls : list lambda) : Prop :=
  ~ wrong_args sl ρ ls ->
  forall W1 md r base i c0 code st st' FV tt s R, wle W W1 -> mode_ok md ρ ->
    forallb (wf_lamM md #|ρ|) ls -> ls <> [] ->
    args_loop (compile_lam (gmode md) r) base i ls c0 st = (code, st') -> fv_ok st ->
    is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
    i + #|ls| - 1 <= base ->
    cenv_ok r (base - (i + #|ls| - 1)) tt -> matchk code s R ->
    env_relW W1 ρ r (base - (i + #|ls| - 1)) FV R -> store_invW W1 (r_store R) ->
    ret_drop (if i =? 0 then c0 else Kpush :: c0) = None -> ~~ pop_head c0 ->
    fin n s -> exists vs, eval_args_sl sl ρ ls vs.

(** The function is related by [frelW], as in [P_applyW]: it may be a
    cofixpoint applied to the first of the arguments passed at once. *)
Definition B_apply (n : nat) (f : L.value) (vs : list L.value) : Prop :=
  ~ wrong_apply sl f vs -> vs <> [] ->
  forall W1 wf ws extras ra e x rest a σ s, wle W W1 ->
    frelW W1 σ f wf -> Forall2 (vrelW W1) vs ws -> store_invW W1 σ ->
    norm (entry a wf (ws ++ extras) (frame ra e x ++ rest) σ) s ->
    fin n s -> exists v, apply_sl sl f vs v.

(** Forcing, from a forcing point whose [accu] is related to [v]. *)
Definition B_force (n : nat) (v : L.value) : Prop :=
  ~ wrong_force sl v ->
  forall W1 rp R, wle W W1 -> sforce_point rp -> rpend off R ->
    vrelW W1 v (r_accu R) -> store_invW W1 (r_store R) ->
    fin n (at_pc rp R) -> exists w, force_sl sl v w.

(** *** Blocks and argument lists *)

Lemma back_makeblock_gen {md} n ρ tag args W1 r sz cont code st st' FV tt s R :
  B_args n ρ args -> ~ wrong_args sl ρ args -> wle W W1 ->
  0 < #|args| -> mode_ok md ρ -> forallb (wf_lamM md #|ρ|) args ->
  compile_lam (gmode md) r (Lmakeblock tag args) sz cont st = (code, st') -> fv_ok st ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
  cenv_ok r sz tt -> matchk code s R -> env_relW W1 ρ r sz FV R ->
  store_invW W1 (r_store R) -> fin n s ->
  exists vs, eval_args_sl sl ρ args vs.
Proof.
move=> IHargs Hnw HW Hn Hmd Hwa Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hfin.
rw compile_lam_makeblock in Hc.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
apply bind_inv in Hc as [c1 [st2 [E2 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [_ Hok2] := mono_code_makeblock _ _ _ _ _ _ _ E2 Hok1.
have [Hrd1 Hpc1] : ret_drop c1 = None /\ ~~ pop_head c1.
  by move: E2; rw /code_makeblock; case: Nat.ltb => [[<- _]|E2] //;
    apply bind_inv in E2 as [[] [? [_ [= <- _]]]].
move: Hc; rw (_ : (#|args| =? 0) = false); first by apply/Nat.eqb_neq; lia.
rw comp_args_loop => Hc.
have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
exact: (IHargs Hnw W1 md r _ 0 _ code st2 st' FV tt s R HW Hmd Hwa
  ltac:(move=> E; rw E /= in Hn; lia) Hc Hok2 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm
  ltac:(by rw Ed) Hsi Hrd1 Hpc1 Hfin).
Qed.

Lemma back_args_cons n ρ l ls : B_eval n ρ l -> B_args n ρ ls -> B_args n ρ (l :: ls).
Proof.
move=> IHl IHls Hnw W1 md r base i c0 code st st' FV tt s R HW Hmd Hwf _ Hloop Hok Hpre Hfuns Hle Hcenv
  Hm Henv Hsi Hrd Hpc0 Hfin.
have Hnl : ~ wrong sl ρ l by move=> H; apply: Hnw; apply: wa_head.
have Hnls : ~ wrong_args sl ρ ls by move=> H; apply: Hnw; apply: wa_tail.
clear Hnw.
have Hpc : ~~ pop_head (if i =? 0 then c0 else Kpush :: c0) by case: (i =? 0).
move: Hwf => /= /andP [Hwl Hwls].
have {}Hloop : bind (compile_lam (gmode md) r l (base - i) (if i =? 0 then c0 else Kpush :: c0))
    (fun c => args_loop (compile_lam (gmode md) r) base (S i) ls c) st = (code, st') by [].
apply bind_inv in Hloop as [c1 [st1 [E1 E2]]].
have [Hle1 Hok1] := compile_lam_mono _ _ _ _ _ _ _ _ E1 Hok.
have [Hle2 _] := mono_args_loop (compile_lam (gmode md) r) base (S i) ls c1
  (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ E2 Hok1.
case: ls Hnls IHls Hwls E2 Hle Hcenv Henv Hle2 => [|l' ls'] Hnls IHls Hwls E2 Hle Hcenv Henv Hle2.
- move: E2 => [Ec Es]; subst c1 st1.
  have Ed : base - (i + #|[l]| - 1) = base - i by rw /=; lia.
  rw Ed in Hcenv Henv.
  have [v Hv] := IHl Hnl W1 md r (base - i) _ code st st' FV tt s R HW Hmd Hwl E1 Hok Hpre Hfuns Hcenv
    Hm Henv Hsi (npops0 _ _ Hpc) (tail_ret_none _ _ Hrd) (shape_none _ _ Hrd) Hfin.
  by exists [v]; constructor => //; constructor.
- set ls := l' :: ls'.
  have Hpc1 : ~~ pop_head c1.
    have Hrok := env_rel_rec_ok ge c gd lpos ak sl _ _ _ _ _ _ Henv.
    by have [i1 [k1 [-> Hi1]]] := compile_lam_head _ _ _ _ _ _ _ _ _ Hrok Hwl E1; case: i1 Hi1.
  have Hle' : S i + #|ls| - 1 <= base by rw /= in Hle *; lia.
  have Ed : S i + #|ls| - 1 = i + #|l :: ls| - 1 by rw /=; lia.
  have [vs Hvs] := IHls Hnls W1 md r base (S i) c1 code st1 st' FV tt s R HW Hmd Hwls ltac:(discriminate)
    E2 Hok1 Hpre Hfuns Hle' ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl Hpc1 Hfin.
  have Hlen := eval_args_sl_length _ _ _ Hvs.
  have [W2 [w1 [ws1 [s1 [HW2 [Hs1 [Hf1 [Hsi1 Hm1]]]]]]]] := (proj1 (proj2 sim)) _ _ _ Hvs W1 HW md r
    base (S i) c1 code st1 st' FV tt s R Hmd Hwls ltac:(discriminate) E2 Hok1 Hpre Hfuns Hle'
    ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl Hpc1.
  rw /= in Hm1.
  have [s2 [Hs2 Hm2]] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
  have Hlw : #|ls| = S #|ws1| by rw Hlen (Forall2_length Hf1).
  have Ed' : base - i = base - (i + #|l :: ls| - 1) + #|map SVal (w1 :: ws1)|.
    by rw length_map /= -Hlw; move: Hle; rw /= => Hle0; lia.
  have Henv1 := env_mono _ _ _ _ _ _ _ HW2 Henv.
  have [v Hv] := IHl Hnl W2 md r (base - i) _ c1 st st1 FV (tt + #|map SVal (w1 :: ws1)|) s2 _
    (wle_trans _ _ _ HW HW2) Hmd Hwl E1
    Hok (prefix_le _ _ _ Hle2 Hpre) (funs_le _ _ Hle2 Hfuns)
    ltac:(rw Ed'; exact: cenv_ok_push Hcenv) Hm2
    ltac:(by rw Ed'; apply: (env_rel_push W2 _ _ _ _ R _ (map SVal (w1 :: ws1)) _ Hcenv _ _ _ Henv1))
    Hsi1 (npops0 _ _ Hpc) (tail_ret_none _ _ Hrd) (shape_none _ _ Hrd)
    (fin_star _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs1 Hs2)).
  by exists (v :: vs); constructor.
Qed.

(** *** Local definitions *)

Lemma back_let n ρ na d b :
  (forall ρ, B_eval n ρ d) -> (forall ρ, B_eval n ρ b) -> B_eval n ρ (Llet na d b).
Proof.
move=> IHd IHb Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi
  Hnp Htr Hsh Hfin.
move: Hwf => /= /andP [Hwd Hwb].
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
apply bind_inv in Hc as [cb [st2 [E2 E3]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [Le2 Hok2] := compile_lam_mono _ _ _ _ _ _ _ _ E2 Hok1.
have [Le3 _] := compile_lam_mono _ _ _ _ _ _ _ _ E3 Hok2.
(* the definition evaluates *)
have [vd Hd] := IHd ρ (fun H => Hnw (w_let_def _ _ _ _ H)) W1 md r sz (Kpush :: cb) code st2 st' FV
  tt s R HW Hmd Hwd E3 Hok2 Hpre Hfuns Hcenv Hm Henv Hsi ltac:(exact: npops0)
  (tail_ret_none (Kpush :: cb) sz erefl) (shape_none (Kpush :: cb) R erefl) Hfin.
(* where the machine is then *)
have := (proj1 sim) _ _ _ Hd W1 HW md r sz (Kpush :: cb) code st2 st' FV tt s R Hmd Hwd E3 Hok2 Hpre
  Hfuns Hcenv Hm Henv Hsi ltac:(exact: npops0) (tail_ret_none (Kpush :: cb) sz erefl).
rw /PostW /= => -[W2 [w [s1 [HW2 [Hs1 [Hvw [Hsi1 Hm1]]]]]]].
have [s2 [Hs2 Hm2]] := advance ge c gd lpos _ _ _ _ _ Hm1 erefl erefl.
set R2 := mkRegs (SVal w :: r_sp R) w (r_env R) (r_extra R) (st_store s1).
have Hm2' : matchk cb s2 R2 := Hm2.
have Henv2 : env_relW W2 (vd :: ρ) (push_local sz r) (S sz) FV R2 :=
  env_rel_local W2 _ _ _ _ R R2 _ _ _ Hcenv (env_mono _ _ _ _ _ _ _ HW2 Henv) Hvw erefl erefl erefl.
have Hnp2 : npops (add_pop 1 cont) <= S sz by have := npops_add_pop 1 cont; lia.
have Htr2 : forall k, tail_ret (add_pop 1 cont) = Some k -> k = S sz.
  move=> k; rw tail_ret_add_pop; case E: (tail_ret cont) => [k'|] //= [<-].
  by rw (Htr _ E).
have Hsh2 : shape_ok (add_pop 1 cont) R2.
  move=> k; rw ret_drop_add_pop; case E: (ret_drop cont) => [k'|] //= [<-].
  have [extras [ra [e [x [rest [L [F1 [F2 F3]]]]]]]] := Hsh _ E.
  exists extras, ra, e, x, rest, (SVal w :: L); rw /R2 /= F1 F3; split => //; split => //=; lia.
(* the body evaluates *)
have [v Hv] := IHb (vd :: ρ) (fun H => Hnw (w_let_body _ _ _ _ _ (ok_of_sl _ _ _ Hd) H))
  W2 md (push_local sz r) (S sz)
  (add_pop 1 cont) cb st1 st2 FV 0 s2 R2 (wle_trans _ _ _ HW HW2) (mode_ok_rev _ _ _ _ _ _ _ _ [vd] _ _ (Forall2_cons _ _ Hvw (Forall2_nil _)) Hmd) Hwb E2 Hok1
  (prefix_le _ _ _ Le3 Hpre)
  (funs_le _ _ Le3 Hfuns) (cenv_ok_local _ _ _ Hcenv) Hm2' Henv2 Hsi1 Hnp2 Htr2 Hsh2
  (fin_star _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs1 Hs2)).
by exists v; apply: sl_let Hd Hv.
Qed.

(** *** Projections *)

(** The argument evaluates, and is forced at PROJ when it is a
    cofixpoint; L1 then reads the field, or builds the projection atom:
    it does not go wrong, so the value has the field. *)
Lemma back_proj n ρ p cx :
  (forall v, B_force n v) -> (forall ρ, B_eval n ρ cx) -> B_eval n ρ (Lproj p cx).
Proof.
move=> IHforce IHc Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv
  Hsi Hnp Htr Hsh Hfin.
have Hwc : wf_lamM md #|ρ| cx by move: Hwf => /= /andP [].
have Hc0 := Hc.
move: Hc0 => /= Hc0; apply bind_inv in Hc0 as [[] [st1 [E1 Hc0]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [v Hv] := IHc ρ (fun H => Hnw (w_proj_arg _ _ _ H)) W1 md r sz (Kproj (proj_arg p) :: cont) code
  st1 st' FV tt s R HW Hmd Hwc Hc0 Hok1 Hpre Hfuns Hcenv Hm Henv Hsi ltac:(exact: npops0)
  (tail_ret_none (Kproj (proj_arg p) :: cont) sz erefl)
  (shape_none (Kproj (proj_arg p) :: cont) R erefl) Hfin.
have Hokv := ok_of_sl _ _ _ Hv.
(* the machine is at PROJ, where the value is forced *)
have [W2 [w [q [σ2 [HW2 [Hs2 [Hvw [Hsi2 [Hd Hpl]]]]]]]]] :=
  proj_entry W1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((proj1 sim) _ _ _ Hv W1 HW) Hmd Hwf Hc Hok Hpre Hfuns
    Hcenv Hm Henv Hsi.
have Hfp := proj_sforce_point _ _ _ Hd ltac:(rw /=; lia).
have Hnwf : ~ wrong_force sl v by move=> H; apply: Hnw; exact: (w_proj_force _ _ _ _ Hokv H).
have [v1 Hv1] := IHforce v Hnwf W2 (Cpos q) (set_store (set_accu R w) σ2) (wle_trans _ _ _ HW HW2)
  Hfp ltac:(pend) Hvw Hsi2 (fin_star _ _ _ _ _ Hfin Hs2).
have Hokf := force_sl_ok G sl _ _ Hv1.
have Hnc := force_sl_not_cofix _ _ _ _ Hv1.
have Hnf : ~ no_field (proj_arg p) v1.
  by move=> H; apply: Hnw; exact: wrong_proj_nofield Hokv Hokf H.
case: v1 Hv1 Hokf Hnc Hnf => [ρ' k b|tag|tag vs|a args|ρ' defs i args|ρ' defs i args|?|? ?] Hv1 Hokf Hnc
  Hnf //; try by case: Hnf.
- case E: (nth_error vs (proj_arg p)) => [v'|]; last by case: Hnf; right.
  have Ht : tag < last_non_constant_constructor_tag.
    by case: (Nat.ltb_spec tag last_non_constant_constructor_tag) => // H; case: Hnf; left.
  by exists v'; apply: proj_block_sl Hv Hv1 Ht E.
- have Hns : ~ slot sl (L.Vaccu a args).
    by move=> Hs; apply: Hnw; exact: wrong_proj_slot Hokv Hokf Hs.
  by eexists; apply: proj_accu_sl Hv Hv1 Hns.
Qed.

(** *** Matches *)

Lemma back_case n ρ ci pt sc brs :
  (forall v, B_force n v) ->
  (forall ρ, B_eval n ρ sc) ->
  (forall t b, nth_error (constant_branches brs) t = Some b -> forall ρ, B_eval n ρ b) ->
  (forall t ids b, nth_error (nonconstant_branches brs) t = Some (ids, b) ->
     forall ρ, B_eval n ρ b) ->
  B_eval n ρ (Lcase ci pt sc brs).
Proof.
move=> IHforce IHsc IHc IHb Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv
  Hm Henv Hsi Hnp Htr Hsh Hfin.
have [code_sw [st_a [lsw [lc [lb [lacc [typ [annot [c3 [branch [szb [Ec [Oka [Lea [Hshape
  [Hlc [Hlb [H0 [Hcb [Hbb [Htyp [Htail _]]]]]]]]]]]]]]]]]]]]]] :=
  case_spec _ _ _ _ _ _ _ _ _ _ _ Hwf Hc Hok.
have Hpsw : ~~ pop_head code_sw.
  by case: Hshape => [[? [_ [_ [_ [_ ->]]]]]|[? [? [? [_ [_ [_ [-> _]]]]]]]].
move: (Hwf) => /andP [/andP [/andP [/andP [/andP [/andP [Hwsc /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] Hwcb]
  Hwnb] _] _].
rw /last_non_constant_constructor_tag in Hnb.
have [La _] := compile_lam_mono _ _ _ _ _ _ _ _ Ec Oka.
have Hrd : ret_drop code_sw = None.
  by case: Hshape => [[? [_ [_ [_ [_ ->]]]]]|[? [? [? [_ [_ [_ [-> _]]]]]]]].
have Hblb : (Z.of_nat #|lb| < 256)%Z by rw Hlb /last_non_constant_constructor_tag; lia.
have Hblc : (Z.of_nat #|lc| < 2 ^ 24)%Z by rw Hlc; exact: Hnc.
(* the scrutinee evaluates *)
have [vsc Hsc] := IHsc ρ (fun H => Hnw (w_case_scrut _ _ _ _ _ H)) W1 md r sz code_sw code st_a st'
  FV tt s R HW Hmd Hwsc Ec Oka Hpre Hfuns Hcenv Hm Henv Hsi (npops0 _ _ Hpsw) (tail_ret_none _ _ Hrd)
  (shape_none _ _ Hrd) Hfin.
have Hoksc := ok_of_sl _ _ _ Hsc.
(* the machine is at the SWITCH, where the value is forced *)
have [V1 [w0 [Rb0 [HV1 [Hs0 [Hvw0 [Hplsw0 [Hmode0 Hsib0]]]]]]]] :=
  case_force W W1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((proj1 sim) _ _ _ Hsc)
    (force_refl vsc) HW Hshape Hmd Hwsc Ec Oka Hpre Hfuns Hcenv Hm Henv Hsi Hblb Hblc H0.
have Hacc0 : r_accu Rb0 = w0 by case: Hmode0.
have Hfp := switch_sforce_point _ _ _ _ _ _ _ _ Hplsw0 Hblb Hblc H0.
have Hnwf : ~ wrong_force sl vsc.
  by move=> H; apply: Hnw; exact: (w_case_force _ _ _ _ _ _ Hoksc H).
have [v1 Hv1] := IHforce vsc Hnwf V1 (Cpos (lpos lsw)) Rb0 (wle_trans _ _ _ HW HV1) Hfp
  (mode_rpend ge c gd lpos ak sl _ _ _ _ _ _ _ _ Hmode0 ltac:(pend)) ltac:(by rw Hacc0) Hsib0 (fin_star _ _ _ _ _ Hfin Hs0).
have Hokf := force_sl_ok G sl _ _ Hv1.
have Hnc1 := force_sl_not_cofix _ _ _ _ Hv1.
(* the machine is back at the SWITCH with the forced value *)
have [V2 [w [Rb [HV2 [Hs2 [Hvw [Hplsw [Hmode Hsib]]]]]]]] :=
  case_force W W1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((proj1 sim) _ _ _ Hsc)
    ((proj2 (proj2 (proj2 sim))) _ _ Hv1) HW Hshape Hmd Hwsc Ec Oka Hpre Hfuns Hcenv Hm Henv Hsi
    Hblb Hblc H0.
have HW2 : wle W V2 := wle_trans _ _ _ HW HV2.
have Henv2 : env_relW V2 ρ r sz FV (set_store R (r_store Rb)) := env_mono _ _ _ _ _ _ _ HV2 Henv.
have Hacc : r_accu Rb = w by case: Hmode.
have [Hd [Htc [Htb _]]] := decode_switch ge c gd lpos lc lb _ _ Hblb Hblc
  (switch_placed _ _ _ _ Hplsw).
have [Hcb' Heb] := branch_env V2 _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hcenv Henv2.
have Hfin2 : fin n (at_pc (Cpos (lpos lsw)) Rb) := fin_star _ _ _ _ _ Hfin Hs2.
(* the stack shape at the end of a branch *)
have Hshb : forall L ct Rb', r_sp Rb' = L ++ r_sp Rb -> r_extra Rb' = r_extra Rb ->
    shape_ok (add_pop #|L| (branch :: ct)) Rb'.
{ move=> L ct Rb' E1 E2 k.
  case: (Hmode) => _ [_ [[k0 [Ek [Eb [_ [_ [Esp Ex]]]]]]|[l [Eb [_ [_ [Esp [Ex _]]]]]]]];
    subst branch; rw ret_drop_add_pop /= => -[<-]; rw /= in Esp Ex.
  - have [extras [ra [e [x [rest [L0 [F1 [F2 F3]]]]]]]] := Hsh _ Ek.
    exists extras, ra, e, x, rest, (L ++ L0); rw E1 Esp /= F1 -app_assoc length_app E2 Ex /= F3.
    by split => //; split => //; lia.
  - exists [], (Cpos (lpos l)), (r_env R), (r_extra R), (r_sp R), L.
    by rw E1 Esp E2 Ex /=; split => //; split => //; lia. }
case: v1 Hv1 Hokf Hnc1 Hvw => [ρc m bc|n0|tag vs|a args|ρc defs i args|ρc defs i args|?|? ?] Hv1 Hokf
  Hnc1 Hvw //.
- (* a closure: no branch *)
  by exfalso; apply: Hnw; exact: (wrong_case_nomatch _ _ _ _ _ _ _ Hoksc Hokf I).
- (* an immediate: the constant constructor of its tag; the tag is below
     the number of constant branches, so its immediate is the tag *)
  set tag := L.int_tag n0.
  case Hb: (nth_error (constant_branches brs) tag) => [b|]; last first.
    by exfalso; apply: Hnw; exact: (wrong_case_nomatch _ _ _ _ _ _ _ Hoksc Hokf Hb).
  have Etag : imm_of_int n0 = Z.of_nat tag.
    by apply: imm_of_int_int_tag; have := nth_error_Some_length Hb; move: Hnc; lia.
  have Ew : w = Vint n0 by inversion Hvw.
  clear Hacc; subst w.
  have Hacc : r_accu Rb = Vint n0 by case: Hmode.
  have [l [A [ct [st1 [aux [st2 [X [Hl [Ok1 [Le1 [Le2 [Hcomp [HA HX]]]]]]]]]]]]] := Hcb _ _ Hb.
  have Hlt : tag < #|lc| by rw Hlc; apply: nth_error_Some_length Hb.
  have Hjump : Dyn.gstar (off:=off) c gd (at_pc (Cpos (lpos lsw)) Rb) (at_pc (Cpos (lpos l)) Rb).
    apply: Dyn.gstar_one; last by eapply Dyn.gdyn_at; [exact: Hd|move=> t /=; rw Hacc|pend].
    have -> : Rb = mkRegs (r_sp Rb) (Vint n0) (r_env Rb) (r_extra Rb) (r_store Rb).
      by case: (Rb) Hacc => ? ? ? ? ? /= ->.
    rw /at_pc /= (_ : lpos l = lpos lsw + 2 + (lpos l - (lpos lsw + 2)))%Z; first lia.
    have Hf := Htc _ _ Hl; rw -Etag in Hf.
    apply: SR_switch_int Hd _ Hf; rw Etag; lia.
  have Hm2 : matchk aux (at_pc (Cpos (lpos l)) Rb) Rb.
    apply: (branch_at (Kswitch lc lb :: Klabel lacc ::
                       Kmakeswitchblock typ lsw annot sz :: branch :: A) l X aux (lpos lsw) Rb _ HX
             ltac:(pend)).
    by move: Hplsw; rw HA.
  have Hwb : wf_lamM md #|ρ| b.
    by move: Hwcb => /forallb_forall; apply; apply: nth_error_In Hb.
  have Lst2 := st_le_trans _ _ _ Le2 La.
  have := Hshb [] ct Rb erefl erefl.
  rw (_ : #|@nil stack_item| = 0) // (mode_branch _ _ _ _ _ _ _ _ Hmode ct) => Hsh0.
  have [v Hv] := IHc _ _ Hb ρ
    (fun H => Hnw (wrong_case_int _ _ _ _ _ _ _ _ Hoksc Hokf Hb H)) V2 md r szb
    (branch :: ct) aux st1 st2 FV 0 _ Rb HW2 Hmd Hwb Hcomp Ok1 (prefix_le _ _ _ Lst2 Hpre)
    (funs_le _ _ Lst2 Hfuns) Hcb' Hm2 Heb Hsib (npops0 _ _ (mode_nopop _ _ _ _ _ _ _ _ Hmode ct))
    (mode_tail0 _ _ _ _ _ _ _ _ Hmode Htail Htr ct) Hsh0 (fin_star _ _ _ _ _ Hfin2 Hjump).
  by exists v; apply: case_int_sl Hsc Hv1 Hb Hv.
- (* a block *)
  have Hnb0 : ~ no_branch brs (L.Vblock tag vs).
    by move=> H; apply: Hnw; exact: (wrong_case_nomatch _ _ _ _ _ _ _ Hoksc Hokf H).
  have Htag0 : 0 < tag by case: tag Hnb0 {Hv1 Hokf Hvw Hnc1} => [|t] H //=; [case: H; left|lia].
  move: Hnb0; rw /no_branch => Hnb0.
  case Hb: (nth_error (nonconstant_branches brs) (tag - 1)) Hnb0 => [[ids b]|] Hnb0; last first.
    by case: Hnb0; right.
  have Hids : #|ids| = #|vs| by case: (Nat.eq_dec #|ids| #|vs|) => // H; case: Hnb0; right.
  have [ws [Ew [Hvsne Hf]]] := vrel_block_inv _ _ _ _ _ _ _ _ _ _ Hvw.
  have Hwsne : ws <> [] by move=> Ew'; move: Hf; rw Ew'; inversion 1; subst; exact: Hvsne.
  clear Hacc; subst w.
  have Hacc : r_accu Rb = block_val tag ws by case: Hmode.
  have [le [Hle [Hnest Hbb']]] := Hbb.
  have [ct [st1 [aux [st2 [Ok1 [Le1 [Le2 [Hcomp Hent]]]]]]]] := Hbb' _ _ _ Hb.
  rw (_ : S (tag - 1) = tag) in Hent; first lia.
  have Hlen : #|ids| = #|ws| by rw Hids (Forall2_length Hf).
  have H3 : (Z.of_nat #|le| < 2 ^ 24)%Z by rw Hle; exact: Hnb.
  have H4 := nested_entry_app _ _ [Klabel lacc; Kmakeswitchblock typ lsw annot sz; branch] _ Hnest.
  have H5 := block_entry_app _ _ [Klabel lacc; Kmakeswitchblock typ lsw annot sz; branch] _ _ _ _
    Hent.
  have [s3 [Hs3 Hm3]] := switch_block_run (off:=off) ge c gd lpos ak sl _ _ _ _ _ _ _ _ ws Rb Hplsw Hblc Hblb
    H3 H4 H5 Hacc (esym Hlen) Hwsne ltac:(pend).
  have Hwb : wf_lamM md #|List.rev vs ++ ρ| b.
    rw length_app List.length_rev -Hids.
    by move: Hwnb => /forallb_forall /(_ _ (nth_error_In _ _ Hb)).
  have Lst2 := st_le_trans _ _ _ Le2 La.
  have Henv' := env_rel_param V2 _ _ _ _ Rb (set_sp Rb (map SVal ws ++ r_sp Rb)) _ _ Hcb' Heb Hf
    erefl erefl erefl.
  rw -Hids in Henv'.
  have Hsh1 := Hshb (map SVal ws) ct (set_sp Rb (map SVal ws ++ r_sp Rb)) erefl erefl.
  rw length_map -Hlen in Hsh1.
  have [v Hv] := IHb _ _ _ Hb (List.rev vs ++ ρ)
    (fun H => Hnw (wrong_case_block _ _ _ _ _ _ _ _ _ _ Hoksc Hokf Htag0 Hb Hids H))
    V2 md (push_param #|ids| szb r) (szb + #|ids|) _ aux st1 st2 FV 0 _ _ HW2 (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf Hmd) Hwb Hcomp Ok1
    (prefix_le _ _ _ Lst2 Hpre) (funs_le _ _ Lst2 Hfuns) (cenv_ok_param _ _ _ Hcb') Hm3 Henv' Hsib
    (Nat.le_trans _ _ _ (mode_npops _ _ _ _ _ _ _ _ Hmode _ _) (Nat.le_add_l _ _))
    (mode_tail _ _ _ _ _ _ _ _ Hmode Htail Htr _ _) Hsh1
    (fin_star _ _ _ _ _ Hfin2 Hs3).
  by exists v; apply: case_block_sl Hsc Hv1 Htag0 Hb Hids Hv.
- (* an accumulator *)
  (* not a bare slot: SWITCH would read its code pointer as a block *)
  have Hns : ~ slot sl (L.Vaccu a args).
    by move=> H; apply: Hnw; exact: (wrong_case_slot _ _ _ _ _ _ _ Hoksc Hokf H).
  by eexists; apply: case_accu_sl Hsc Hv1 Hns.
- (* a fixpoint: no branch *)
  by exfalso; apply: Hnw; exact: (wrong_case_nomatch _ _ _ _ _ _ _ Hoksc Hokf I).
- (* an instance: no branch *)
  by exfalso; apply: Hnw; exact: (wrong_case_nomatch _ _ _ _ _ _ _ Hoksc Hokf I).
- (* an array: no branch *)
  by exfalso; apply: Hnw; exact: (wrong_case_nomatch _ _ _ _ _ _ _ Hoksc Hokf I).
Qed.

(** *** Applications *)

Lemma app_prefix_back {md} n ρ f args W1 r d K cf st1 st2 code st3 FV tt s R :
  B_args n ρ args -> B_eval n ρ f -> ~ wrong_args sl ρ args -> ~ wrong sl ρ f -> wle W W1 ->
  mode_ok md ρ -> wf_lamM md #|ρ| f -> forallb (wf_lamM md #|ρ|) args -> args <> [] ->
  compile_lam (gmode md) r f (d + #|args|) K st1 = (cf, st2) ->
  args_loop (compile_lam (gmode md) r) (d + (#|args| - 1)) 0 args (Kpush :: cf) st2 = (code, st3) ->
  fv_ok st1 -> is_prefix (rev (fv_rev (cs_fv st3))) FV ->
  Funs (cs_funs st3) ->
  cenv_ok r d tt -> matchk code s R -> env_relW W1 ρ r d FV R -> store_invW W1 (r_store R) ->
  ret_drop K = None -> ~~ pop_head K -> fin n s ->
  exists vf vs, eval_args_sl sl ρ args vs /\ eval_sl sl ρ f vf.
Proof.
move=> IHargs IHf Hnargs Hnf HW Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi Hrd Hpk Hfin.
have [Hle2 Hok2] := compile_lam_mono _ _ _ _ _ _ _ _ Ec Hok1.
have [Hle3 _] := mono_args_loop (compile_lam (gmode md) r) _ 0 args _
  (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ Ea Hok2.
have Hn : 1 <= #|args| by case: (args) Hne => //= *; lia.
have Ed : d + (#|args| - 1) - (0 + #|args| - 1) = d by lia.
have [vs Hargs] := IHargs Hnargs W1 md r _ 0 _ code st2 st3 FV tt s R HW Hmd Hwa Hne Ea Hok2 Hpre Hfuns
  ltac:(lia) ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl isT Hfin.
have Hlen := eval_args_sl_length _ _ _ Hargs.
have [W2 [w [ws [s1 [HW2 [Hs1 [Hf1 [Hsi1 Hm1]]]]]]]] := (proj1 (proj2 sim)) _ _ _ Hargs W1 HW md r _
  0 _ code st2 st3 FV tt s R Hmd Hwa Hne Ea Hok2 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm
  ltac:(by rw Ed) Hsi erefl isT.
rw /= in Hm1.
have [s2 [Hs2 Hm2]] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
have Hlw : #|args| = #|map SVal (w :: ws)| by rw length_map Hlen (Forall2_length Hf1).
have Henv1 := env_mono _ _ _ _ _ _ _ HW2 Henv.
have [vf Hvf] := IHf Hnf W2 md r (d + #|args|) K cf st1 st2 FV (tt + #|args|) s2 _
  (wle_trans _ _ _ HW HW2) Hmd Hwf Ec Hok1
  (prefix_le _ _ _ Hle3 Hpre) (funs_le _ _ Hle3 Hfuns)
  ltac:(exact: cenv_ok_push Hcenv) Hm2
  ltac:(by rw Hlw; apply: (env_rel_push W2 _ _ _ _ R _ (map SVal (w :: ws)) _ Hcenv _ _ _ Henv1))
  Hsi1 (npops0 _ _ Hpk) (tail_ret_none _ _ Hrd) (shape_none _ _ Hrd)
  (fin_star _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs1 Hs2)).
by exists vf, vs.
Qed.

Lemma back_app n ρ f args :
  const_head f = None ->
  (forall m, n = S m -> forall f vs, B_apply m f vs) ->
  B_eval n ρ f -> B_args n ρ args -> B_eval n ρ (Lapp f args).
Proof.
move=> Hch IHapp IHf IHargs Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm
  Henv Hsi Hnp _ Hsh Hfin.
have Hnargs : ~ wrong_args sl ρ args by move=> H; apply: Hnw; apply: w_app_args.
have Hnf : ~ wrong sl ρ f by move=> H; apply: Hnw; apply: w_app_f.
move: Hwf => /andP [/andP [/Nat.ltb_lt Hn Hwf] Hwa].
have Hne : args <> [] by move=> E; rw E /= in Hn; lia.
have Hvne : forall vs, eval_args_sl sl ρ args vs -> vs <> [].
  move=> vs /eval_args_sl_length Hl E; subst vs; apply: Hne.
  by apply/length_zero_iff_nil.
rw compile_lam_app in Hc; first exact: Hch.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /comp_app (_ : (#|args| =? 0) = false); first by apply/Nat.eqb_neq; lia.
case Etc: (is_tailcall cont) => [k|] Hc.
- (* tail call: APPTERM *)
  apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; rw comp_args_loop in Ea.
  have [vf [vs [Hargs Hvf]]] := app_prefix_back n ρ f args W1 r sz _ cf st1 st2 code st' FV tt s R
    IHargs IHf Hnargs Hnf HW Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi erefl isT Hfin.
  have Hnapp : ~ wrong_apply sl vf vs.
    by move=> H; apply: Hnw; apply: w_app (ok_of_args_sl _ _ _ Hargs) (ok_of_sl _ _ _ Hvf) H.
  have Hfun := not_wrong_fun _ _ Hnapp.
  have [V1 [wf [ws [s1 [σ1 [HV1 [Hs1 [Hvfw [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
    app_prefix W W1 _ _ _ _ _ _ sz _ _ _ _ _ _ _ _ _ _
      ((proj1 (proj2 sim)) _ _ _ Hargs) ((proj1 sim) _ _ _ Hvf) HW (ok_of_args_sl _ _ _ Hargs)
      Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi erefl isT.
  have [extras [ra [e [x [rest [L [E1' [E2' E3']]]]]]]] := Hsh _ (is_tailcall_ret _ _ Etc).
  have [cp Ewf] := vrel_fun _ _ _ Hvfw Hfun.
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl ltac:(by apply/Nat.leb_le; lia).
  subst s1.
  have [s2 Hn2] := norm_entry V1 _ _ wf (ws ++ extras) ra e x rest σ1 Hvfw Hfun
    ltac:(by case: (ws) Hlw => //= E; rw -E in Hn; lia) Hsi1.
  have Hstep : step_rel c gd
      (at_pc (Cpos q) (mkRegs (map SVal ws ++ r_sp R) wf (r_env R) (r_extra R) σ1))
      (Continue (entry wf wf (ws ++ extras) (frame ra e x ++ rest) σ1)).
  { case: #|args| Hlw Hn Hd => [|n'] Hlw Hn Hd; first lia.
    have -> : entry wf wf (ws ++ extras) (frame ra e x ++ rest) σ1 =
              mkState cp (map SVal ws ++ map SVal extras ++ frame ra e x ++ rest) wf wf
                      (r_extra R + n') σ1.
      by rw /entry Ewf map_app -app_assoc length_app E3' Hlw; congr mkState; lia.
    have Hp : pop_vals (S n') (map SVal ws ++ r_sp R) = Some (ws, r_sp R).
      by rw -Hlw pop_vals_map.
    rw /at_pc /=; apply: SR_appterm Hd _ Hp _ _.
    + lia.
    + rw E1' (_ : k + S n' - S n' = k); first lia.
      rw (drop_app lpos ak sl); first lia.
      by rw -E2' skipn_all.
    + by rw Ewf. }
  have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin Hs1 Hstep
    ltac:(by eapply Dyn.gdyn_safe; [exact: Hd| |pend]).
  have [v Hv] := IHapp m Em vf vs Hnapp (Hvne _ Hargs) V1 wf ws extras ra e x rest wf σ1 s2
    (wle_trans _ _ _ HW HV1) (or_introl Hvfw) Hf Hsi1 Hn2
    (fin_star _ _ _ _ _ Hfm (norm_gstar V1 _ _ _ _ _ _ _ Hvfw Hn2)).
  by exists v; apply: sl_app Hargs Hvf Hv.
- case: (Nat.leb_spec #|args| 4) Hc => Hle4 Hc.
  + (* short application: APPLY1..4 *)
    apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; rw comp_args_loop in Ea.
    have [vf [vs [Hargs Hvf]]] := app_prefix_back n ρ f args W1 r sz _ cf st1 st2 code st' FV tt s
      R IHargs IHf Hnargs Hnf HW Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi erefl isT
      Hfin.
    have Hnapp : ~ wrong_apply sl vf vs.
      by move=> H; apply: Hnw; apply: w_app (ok_of_args_sl _ _ _ Hargs) (ok_of_sl _ _ _ Hvf) H.
    have Hfun := not_wrong_fun _ _ Hnapp.
    have [V1 [wf [ws [s1 [σ1 [HV1 [Hs1 [Hvfw [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
      app_prefix W W1 _ _ _ _ _ _ sz _ _ _ _ _ _ _ _ _ _
        ((proj1 (proj2 sim)) _ _ _ Hargs) ((proj1 sim) _ _ _ Hvf) HW (ok_of_args_sl _ _ _ Hargs)
        Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi erefl isT.
    have [cp Ewf] := vrel_fun _ _ _ Hvfw Hfun.
    have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl
      ltac:(by apply/andP; split; apply/Nat.leb_le; lia).
    subst s1.
    set p := (q + isize (emit_instr (Kshort_apply #|args|)))%Z in Hd Hpl.
    have [s2 Hn2] := norm_entry V1 _ _ wf (ws ++ []) (Cpos p) (r_env R) (r_extra R) (r_sp R) σ1
      Hvfw Hfun ltac:(by rw app_nil_r; case: (ws) Hlw => //= E; rw -E in Hn; lia) Hsi1.
    have Hstep : step_rel c gd
        (at_pc (Cpos q) (mkRegs (map SVal ws ++ r_sp R) wf (r_env R) (r_extra R) σ1))
        (Continue (entry wf wf (ws ++ []) (frame (Cpos p) (r_env R) (r_extra R) ++ r_sp R) σ1)).
      rw /entry Ewf app_nil_r /at_pc /=; move: Hd; rw -Hlw => Hd.
      by apply: SR_apply_short Hd (pop_vals_map _ _) _.
    have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin Hs1 Hstep
    ltac:(by eapply Dyn.gdyn_safe; [exact: Hd| |pend]).
    have [v Hv] := IHapp m Em vf vs Hnapp (Hvne _ Hargs) V1 wf ws [] (Cpos p) (r_env R) (r_extra R)
      (r_sp R) wf σ1 s2 (wle_trans _ _ _ HW HV1) (or_introl Hvfw) Hf Hsi1 Hn2
      (fin_star _ _ _ _ _ Hfm (norm_gstar V1 _ _ _ _ _ _ _ Hvfw Hn2)).
    by exists v; apply: sl_app Hargs Hvf Hv.
  + (* long application: PUSH_RETADDR ... APPLY *)
    apply bind_inv in Hc as [[lbl cont1] [st2 [El Hc]]]; cbv beta iota zeta in Hc.
    apply bind_inv in Hc as [cf [st3 [Ec Hc]]].
    apply bind_inv in Hc as [ca [st4 [Ea Hc]]]; move: Hc => [Ecode Est]; subst code st4.
    rw comp_args_loop in Ea.
    have [_ Hok2] := mono_label_code _ _ _ _ El Hok1.
    have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm erefl erefl erefl.
    subst s.
    set p := (q + isize (emit_instr (Kpush_retaddr lbl)))%Z in Hd Hpl.
    set R' := mkRegs (frame (Cpos (lpos lbl)) (r_env R) (r_extra R) ++ r_sp R) (r_accu R)
                     (r_env R) 0 (r_store R).
    have Hcenv' : cenv_ok r (sz + 3) 0.
      by apply: cenv_ok_le (cenv_ok_push _ _ _ 3 Hcenv); lia.
    have Henv' : env_relW W1 ρ r (sz + 3) FV R'.
      exact: (env_rel_push W1 _ _ _ _ R R' (frame (Cpos (lpos lbl)) (r_env R) (r_extra R)) _ Hcenv
               erefl erefl (Nat.le_0_l _) Henv).
    have Hs0 : Dyn.gstar (off:=off) c gd (at_pc (Cpos q) R) (at_pc (Cpos p) R').
      by apply: Dyn.gstar_one; [apply: SR_push_retaddr Hd|eapply Dyn.gdyn_safe; [exact: Hd| |pend]].
    have Hm0 := code_at _ _ R' Hpl ltac:(pend).
    have [vf [vs [Hargs Hvf]]] := app_prefix_back n ρ f args W1 r (sz + 3) _ cf st2 st3 ca st' FV 0
      _ R' IHargs IHf Hnargs Hnf HW Hmd Hwf Hwa Hne Ec Ea Hok2 Hpre Hfuns Hcenv' Hm0 Henv' Hsi erefl
      isT (fin_star _ _ _ _ _ Hfin Hs0).
    have Hnapp : ~ wrong_apply sl vf vs.
      by move=> H; apply: Hnw; apply: w_app (ok_of_args_sl _ _ _ Hargs) (ok_of_sl _ _ _ Hvf) H.
    have Hfun := not_wrong_fun _ _ Hnapp.
    have [V1 [wf [ws [s1 [σ1 [HV1 [Hs1 [Hvfw [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
      app_prefix W W1 _ _ _ _ _ _ (sz + 3) _ _ _ _ _ _ _ _ _ _
        ((proj1 (proj2 sim)) _ _ _ Hargs) ((proj1 sim) _ _ _ Hvf) HW (ok_of_args_sl _ _ _ Hargs)
        Hmd Hwf Hwa Hne Ec Ea Hok2 Hpre Hfuns Hcenv' Hm0 Henv' Hsi erefl isT.
    have [cp Ewf] := vrel_fun _ _ _ Hvfw Hfun.
    have [q1 [Eq1 [Hd1 Hpl1]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl erefl.
    subst s1.
    have [s2 Hn2] := norm_entry V1 _ _ wf (ws ++ []) (Cpos (lpos lbl)) (r_env R) (r_extra R)
      (r_sp R) σ1 Hvfw Hfun
      ltac:(by rw app_nil_r; case: (ws) Hlw => //= E; rw -E in Hn; lia) Hsi1.
    have Hstep : step_rel c gd
        (at_pc (Cpos q1) (mkRegs (map SVal ws ++ r_sp R') wf (r_env R') (r_extra R') σ1))
        (Continue (entry wf wf (ws ++ []) (frame (Cpos (lpos lbl)) (r_env R) (r_extra R) ++
                                            r_sp R) σ1)).
      case: #|args| Hlw Hn Hd1 => [|n'] Hlw Hn Hd1; first lia.
      rw /entry Ewf app_nil_r /at_pc /= Hlw (_ : S n' - 1 = n'); first lia.
      by apply: SR_apply Hd1 _.
    have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs0 Hs1) Hstep
      ltac:(by eapply Dyn.gdyn_safe; [exact: Hd1| |pend]).
    have [v Hv] := IHapp m Em vf vs Hnapp (Hvne _ Hargs) V1 wf ws [] (Cpos (lpos lbl)) (r_env R)
      (r_extra R) (r_sp R) wf σ1 s2 (wle_trans _ _ _ HW HV1) (or_introl Hvfw) Hf Hsi1 Hn2
      (fin_star _ _ _ _ _ Hfm (norm_gstar V1 _ _ _ _ _ _ _ Hvfw Hn2)).
    by exists v; apply: sl_app Hargs Hvf Hv.
Qed.

(** *** Function bodies *)

(** The state at the start of a function body, with all the arguments
    (the first half of [call_body]). *)
Lemma body_pre {md} W1 N pr b p FVT envv ρ0 vsall wsall extras ra e x rest a σ :
  body_at md N pr b p FVT -> env_at W1 ρ0 pr envv FVT ->
  Forall2 (vrelW W1) vsall wsall -> #|wsall| = N -> wsall ++ extras <> [] ->
  exists st body st' s' R',
    Dyn.gstar (off:=off) c gd (at_fun p envv (wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    compile_lam (gmode md) (fenv N pr) b N [Kreturn N] st = (body, st') /\ fv_ok st /\
    is_prefix (rev (fv_rev (cs_fv st'))) FVT /\ Funs (cs_funs st') /\
    cenv_ok (fenv N pr) N 0 /\ matchk body s' R' /\
    env_relW W1 (List.rev vsall ++ ρ0) (fenv N pr) N FVT R' /\ shape_ok [Kreturn N] R' /\
    r_store R' = σ.
Proof.
move=> Hba [Hpr [HFV HU]] Hf HN Hne.
have [st [body [st' [s' [Hok [Eb [Hpre [Hfuns [Hs Hm]]]]]]]]] :=
  fun_enter _ _ _ _ _ envv (wsall ++ extras) (frame ra e x ++ rest) a σ Hba
    ltac:(rw length_app; lia) Hne.
have Hlv : #|vsall| = N by rw (Forall2_length Hf).
set R' := mkRegs (map SVal (wsall ++ extras) ++ frame ra e x ++ rest) a envv
            (#|wsall ++ extras| - N) σ.
have Henv : env_relW W1 (List.rev vsall ++ ρ0) (fenv N pr) N FVT R'.
{ split; first by rw /= length_app length_map length_app; lia.
  split; [|split; [|split]].
  - move=> i Hi; rw /= in Hi.
    have [v0 Hv0] : exists v0, nth_error vsall (N - 1 - i) = Some v0.
      case E: (nth_error vsall (N - 1 - i)) => [v0|]; first by exists v0.
      by move/nth_error_None: E; lia.
    have [w0 [Hw0 Hvw]] := Forall2_nth_error_Some _ _ Hf Hv0.
    exists (S i), v0, w0; split.
      by rw /= nth_add_param; case: Nat.ltb_spec => H; [rw Nat.add_0_r|lia].
    split.
      have Hi' : i < #|List.rev vsall| by rw List.length_rev; lia.
      rw (nth_error_app1 _ _ Hi').
      rw List.nth_error_rev Hlv; case: Nat.ltb_spec => H; last lia.
      by rw (_ : N - S i = N - 1 - i); first lia.
    split => //.
    rw (_ : N - S i = N - 1 - i); first lia.
    have Hi2 : N - 1 - i < #|map SVal wsall| by rw length_map; lia.
    by rw /= map_app -app_assoc /nth_val (nth_error_app1 _ _ Hi2) nth_error_map Hw0.
  - move=> j Hj; have [Ej [v0 [w0 [Hv0 [Hw0 Hvw]]]]] := Hpr j Hj.
    exists v0, w0; split; last by split => //; left.
    rw /= nth_error_app2 List.length_rev; first lia.
    by rw (_ : N + j - #|vsall| = j); first lia.
  - move=> q j Hq; have [Hj [v0 [w0 [Hv0 [Hw0 Hvw]]]]] := HFV q j Hq.
    split => //; exists v0, w0; split; last by split.
    rw /= nth_error_app2 List.length_rev; first lia.
    by rw (_ : N + #|pr| + j - 1 - #|vsall| = #|pr| + j - 1); first lia.
  - split => // q Hq; have [ι [Ei Hι]] := HU q Hq.
    by exists ι; split => //; exact: cur_inst_app_some. }
exists st, body, st', s', R'.
split; first exact: Hs.
split; first exact: Eb.
split; first exact: Hok.
split; first exact: Hpre.
split; first exact: Hfuns.
split; first exact: cenv_ok_fenv.
split; first exact: Hm.
split; first exact: Henv.
split => //.
move=> k [<-]; exists extras, ra, e, x, rest, (map SVal wsall).
by rw /R' /= map_app -app_assoc length_map length_app; split => //; split => //; lia.
Qed.

(** The entry of the closure of the body of a polymorphic constant
    ([body_pre], in [comp_env_fun_univs m]). *)
Lemma poly_body_pre W1 nu m b lbl envv vsall wsall extras ra e x rest a σ :
  poly_code ge c gd lpos nu m b lbl -> mode_ok (Bound nu) (List.rev vsall) ->
  pargs_rel ge (vrelW W1) (Bound nu) [] vsall wsall -> #|wsall| = S m ->
  exists st body st' s' R',
    Dyn.gstar (off:=off) c gd (at_fun (lpos lbl) envv (wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    compile_lam (gmode (Bound nu)) (comp_env_fun_univs m) b (S m) [Kreturn (S m)] st = (body, st') /\
    fv_ok st /\ is_prefix (rev (fv_rev (cs_fv st'))) [] /\ Funs (cs_funs st') /\
    cenv_ok (comp_env_fun_univs m) (S m) 0 /\ matchk body s' R' /\
    env_relW W1 (List.rev vsall) (comp_env_fun_univs m) (S m) [] R' /\ shape_ok [Kreturn (S m)] R' /\
    r_store R' = σ.
Proof.
move=> Hpc Hmd Hf HN.
move: Hpc => [st [body [st' [mx [E0 [Eb [EF [[q Hpl] [Hfuns Hwf]]]]]]]]].
have [s' [Hs Hm]] := grab_enter (off:=off) ge c gd lpos ak sl _ _ _ _ _ envv (wsall ++ extras)
  (frame ra e x ++ rest) a σ Hpl ltac:(lia) ltac:(rw length_app; lia).
have Henv := poly_env_rel (off:=off) ge c gd lpos ak sl W1 nu m vsall wsall
  (map SVal extras ++ frame ra e x ++ rest) a envv (#|wsall ++ extras| - S m) σ Hmd Hf HN
  ltac:(rw !length_app !length_map; lia).
rw app_assoc -map_app in Henv.
exists st, body, st', s', (mkRegs (map SVal (wsall ++ extras) ++ frame ra e x ++ rest) a envv
  (#|wsall ++ extras| - S m) σ).
split; first exact: Hs.
split; first exact: Eb.
split; first by rw /fv_ok E0.
split; first by rw EF; exists [].
split; first exact: Hfuns.
split; first exact: cenv_ok_univs.
split; first exact: Hm.
split; first exact: Henv.
split => //.
move=> k [<-]; exists extras, ra, e, x, rest, (map SVal wsall).
by rw /= map_app -app_assoc length_map length_app; split => //; split => //; lia.
Qed.


Lemma vrel_clos_pos W1 ρ m b w : vrelW W1 (L.Vclos ρ m b) w -> 0 < m.
Proof.
move=> H; inversion H; subst; try lia.
match goal with Hfc : fun_code _ _ _ _ _ _ _ _ _ |- _ =>
  by case: Hfc => [? [? [? [? [_ [_ [_ [_ [_ ?]]]]]]]]] end.
Qed.

(** The function of a block of fixpoints holds fewer arguments than its
    recursive argument needs. *)
Lemma vrel_fix_inv W1 ρ defs i args w :
  vrelW W1 (L.Vfix ρ defs i args) w ->
  exists md, mode_ok md ρ /\ wf_lamM md #|ρ| (Lfix i defs) /\
    forall d, nth_error defs i = Some d -> #|args| <= lf_rarg d.
Proof.
move=> H; inversion H; subst;
  (eexists; split; [eassumption|split; [eassumption|move=> d0 Hd0]]); first by rw /=; lia.
match goal with Hd : nth_error ?ds ?j = Some ?d1, Hr : _ <= lf_rarg ?d1 |- _ =>
  by rw Hd in Hd0; case: Hd0 => <- end.
Qed.

(** Applying the function [i] of a block of fixpoints: as the forward
    cases [sim_apply_fix_*], after [fix_entry]/[fix_unfold_entry]. *)
Lemma back_apply_fix n ρ defs i args vs :
  (forall m, n = S m -> forall f vs, B_apply m f vs) -> (forall ρ t, B_eval n ρ t) ->
  B_apply n (L.Vfix ρ defs i args) vs.
Proof.
move=> IHm IHe Hnw Hne W1 wf ws extras ra e x rest a σ s HW Hvf0 Hf Hsi Hnorm Hfin.
have Hvf := frel_vrel ge c gd lpos ak sl G _ _ _ _ Hvf0 erefl.
have Hwne : ws <> [].
  by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; rw (Forall2_length Hf).
have [md0 [Hmo0 [Hwf Hargs]]] := vrel_fix_inv _ _ _ _ _ _ Hvf.
have [d Hd] : exists d, nth_error defs i = Some d.
  case E: (nth_error defs i) => [d|]; first by exists d.
  by exfalso; apply: Hnw; apply: wap_fix_nodef.
have Hla := Hargs d Hd.
case: (Nat.leb_spec #|args ++ vs| (lf_rarg d)) => Hle.
  by eexists; apply: sl_apply_fix_partial Hne Hd Hle.
have [vr Hnth] : exists vr, nth_error (args ++ vs) (lf_rarg d) = Some vr.
  case E: (nth_error (args ++ vs) (lf_rarg d)) => [vr|]; first by exists vr.
  by move/nth_error_None: E; lia.
case Ector: (L.is_ctor_value vr); last first.
  case: vr Hnth Ector => [ρ1 m1 b1|t1|t1 vs1|a1 aargs|ρ1 defs1 i1 args1|ρ1 defs1 i1 args1|?|? ?] Hnth
    Ector;
    try (by exfalso; apply: Hnw; exact: (wap_fix_rarg _ _ _ _ _ _ _ Hd Hnth Ector)).
  (* not a bare slot: GRABREC would unfold on it *)
  have Hns : ~ slot sl (L.Vaccu a1 aargs).
    by move=> H; apply: Hnw; apply: (wap_fix_slot _ _ _ _ _ _ _ Hd Hnth H).
  by eexists; apply: sl_apply_fix_accu Hne Hd Hnth Hns.
have Hctor : L.is_ctor_value vr by rw Ector.
have [ids [b [Hb _]]] := wf_fix_def _ _ _ _ _ Hwf Hd.
have [md [pr [p [envv [FVT [wsall [Hs1 [Hall [Hba [Hmo [Hwb [Henv _]]]]]]]]]]]] :=
  fix_unfold_entry W1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor.
have Hdyn1 := fix_unfold_dyn (off:=off) ge c gd lpos ak sl W1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne
  Hnorm Hd Hb Hnth Hctor.
have Hs := Dyn.gstar_step _ _ _ _ _ Hs1 Hdyn1 (Dyn.gstar_refl _ _ _).
have Hwall : wsall <> [].
  by move=> E; move: (Forall2_length Hall); rw E length_app; case: (vs) Hne => //= *; lia.
case: (Nat.lt_trichotomy #|args ++ vs| #|ids|) => [Hlt|[Heq|Hgt]].
- (* too few arguments: the closure GRAB builds *)
  by eexists; apply: sl_apply_fix_grab Hne Hd Hb Hnth Hctor Hlt.
- (* exactly enough: the body *)
  have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
    body_pre W1 #|ids| pr b p FVT envv (L.fix_env ρ defs) (args ++ vs) wsall extras ra e x rest a
      σ Hba Henv Hall ltac:(by rw -(Forall2_length Hall)) (ne_app_l _ _ Hwall).
  have Hwb' : wf_lamM md #|List.rev (args ++ vs) ++ L.fix_env ρ defs| b.
    by rw length_app List.length_rev Heq.
  have [v Hv] := IHe _ _ (fun H => Hnw (wap_fix_exact _ _ _ _ _ _ _ _ _ Hd Hb Hnth Hctor Heq H))
    W1 md (fenv #|ids| pr) #|ids| [Kreturn #|ids|] body st st' FVT 0 s' R' HW (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hall Hmo) Hwb' Eb Hok Hpre Hfuns
    Hcenv Hm Henv' ltac:(by rw Hst) (npops0 [Kreturn #|ids|] #|ids| isT) ltac:(by move=> k0 [<-])
    Hsh (fin_star _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs Hs')).
  by exists v; apply: sl_apply_fix_exact Hne Hd Hb Hnth Hctor Heq Hv.
- (* too many: the body, then the rest; GRABREC is a step, so the rest is
     applied at a lower level (with a body that is not an abstraction, or
     a recursive argument after a let-in, the rest may be all the
     arguments) *)
  have [vs1 [vs2 [Evs Hl1]]] : exists vs1 vs2, args ++ vs = vs1 ++ vs2 /\ #|vs1| = #|ids|.
    exists (firstn #|ids| (args ++ vs)), (skipn #|ids| (args ++ vs)).
    by rw firstn_skipn length_firstn; split => //; lia.
  have Hl2 : #|vs2| = #|args ++ vs| - #|ids| by rw Evs length_app; lia.
  have Hne2 : vs2 <> [] by move=> E; subst vs2; move: Hl2 => /= Hl2; lia.
  rw Evs in Hall.
  have [ws1 [ws2 [Hf1 [Hf2 Ews]]]] := Forall2_app_inv_l _ _ Hall; subst wsall; clear Hall.
  case: ws2 Hf2 Hs Hs1 Hdyn1 Hwall => [|w2 ws2] Hf2 Hs Hs1 Hdyn1 Hwall.
    by exfalso; apply: Hne2; apply/length_zero_iff_nil; rw (Forall2_length Hf2).
  rw -app_assoc in Hs Hs1 Hdyn1.
  have Hlw1 : #|ws1| = #|ids| by rw -(Forall2_length Hf1).
  have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
    body_pre W1 #|ids| pr b p FVT envv (L.fix_env ρ defs) vs1 ws1 ((w2 :: ws2) ++ extras) ra e x
      rest a σ Hba Henv Hf1 Hlw1 (ne_app_r _ _ (ne_cons_app _ _ _)).
  have Hwb' : wf_lamM md #|List.rev vs1 ++ L.fix_env ρ defs| b.
    by rw length_app List.length_rev Hl1.
  have [v1 Hv1] := IHe _ _
    (fun H => Hnw (wap_fix_over_body _ _ _ _ _ _ _ _ _ _ _ Hd Hb Hnth Hctor Evs Hl1 Hne2 H))
    W1 md (fenv #|ids| pr) #|ids| [Kreturn #|ids|] body st st' FVT 0 s' R' HW (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf1 Hmo) Hwb' Eb Hok Hpre Hfuns
    Hcenv Hm Henv' ltac:(by rw Hst) (npops0 [Kreturn #|ids|] #|ids| isT) ltac:(by move=> k0 [<-])
    Hsh (fin_star _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs Hs')).
  have Hnw2 : ~ wrong_apply sl v1 vs2.
    move=> H; apply: Hnw.
    by apply: wap_fix_over Hd Hb Hnth Hctor Evs Hl1 Hne2 (ok_of_sl _ _ _ Hv1) H.
  have Hfun1 := not_wrong_fun _ _ Hnw2.
  have [V1 [w1 [s1 [HV1 [Hs2 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
    call_body W1 #|ids| pr b p FVT envv (L.fix_env ρ defs) vs1
      ws1 ((w2 :: ws2) ++ extras) ra e x rest a v1 σ ((proj1 sim) _ _ _ Hv1 W1 HW) Hba Hmo Hwb Henv
      Hf1 Hlw1 (fun _ => Hfun1) (ne_app_r _ _ (ne_cons_app _ _ _)) Hsi.
  have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin (Dyn.gstar_refl _ _ _) Hs1 Hdyn1.
  have [v Hv] := IHm m Em v1 vs2 Hnw2 Hne2 V1 w1 (w2 :: ws2)
    extras ra e x rest a1 σ1 s1 (wle_trans _ _ _ HW HV1) Hvw1 (vrels_mono _ _ _ _ HV1 Hf2) Hsi1
    Hn1 (fin_star _ _ _ _ _ Hfm Hs2).
  by exists v; apply: sl_apply_fix_over Hne Hd Hb Hnth Hctor Evs Hl1 Hne2 Hv1 Hv.
Qed.

Lemma back_apply n :
  (forall m, n = S m -> forall f vs, B_apply m f vs) -> (forall ρ t, B_eval n ρ t) ->
  forall f vs, B_apply n f vs.
Proof.
move=> IHm IHe f vs.
move: {2}#|vs| (le_n #|vs|) => k Hk.
elim: k f vs Hk => [|k IHk] f vs Hk.
  move=> _ Hne; exfalso.
  by case: vs Hk Hne => [|v0 vs0] /= Hk Hne; [case: Hne|lia].
case: f => [ρ m b|tag|tag vs0|a0 args0|ρf defs i args0|ρf defs i args0|?|? ?].
5: exact: back_apply_fix IHm IHe.
5: { (* a cofixpoint: within its arity, more arguments in a new cell *)
  move=> Hnw Hne *.
  case Ed: (nth_error defs i) => [[ty bd]|]; last first.
    by exfalso; apply: Hnw; apply: wap_cofix_nodef.
  case Eb: (decompose_Llam bd) => [ids b].
  case: (Nat.leb_spec #|args0 ++ vs| #|ids|) => Hle; last first.
    by exfalso; apply: Hnw; apply: (wap_cofix_arity _ _ _ _ _ _ _ _ _ Ed Eb).
  by eexists; apply: sl_apply_cofix Hne Ed Eb Hle. }
all: move=> Hnw Hne W1 wf ws extras ra e x rest a σ s HW Hvf0 Hf Hsi Hnorm Hfin.
all: try by exfalso; apply: Hnw; apply: wap_notfun => -[].
all: try by eexists; apply: sl_apply_accu.
have Hvf := frel_vrel ge c gd lpos ak sl G _ _ _ _ Hvf0 erefl.
have Hwne : ws <> [].
  by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; rw (Forall2_length Hf).
have Hm0 := vrel_clos_pos _ _ _ _ _ Hvf.
case: (Nat.lt_trichotomy #|vs| m) => [Hlt|[Heq|Hgt]].
- (* partial application *)
  by eexists; apply: sl_apply_partial.
- (* exact application: the body *)
  case: (clos_entry W1 _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm) => [|[|]]; revgoals.
  { (* the body of a polymorphic constant *)
    move=> [nu [mm [lbl [fvs [vs0 [ws0 [Hpc [Hmo [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]].
    subst s ρ.
    have HN : #|ws0 ++ ws| = S mm.
      by rw length_app -(pargs_length Hf0) -(Forall2_length Hf) EN; lia.
    have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
      poly_body_pre W1 nu mm b lbl (Vclos (Cpos (lpos lbl)) closure_info fvs) (vs0 ++ vs) (ws0 ++ ws) extras ra e x rest a σ Hpc
        ltac:(by rw List.rev_app_distr; exact: mode_ok_appB) (pargs_app Hf0 Hf) HN.
    rw List.rev_app_distr in Henv'.
    have Hwb : wf_lamM (Bound nu) #|List.rev vs ++ List.rev vs0| b.
      by rw length_app !List.length_rev (_ : #|vs| + #|vs0| = S mm); [lia|exact: poly_wf Hpc].
    have [v Hv] := IHe _ _ (fun H => Hnw (wap_exact _ _ _ _ Heq H)) W1 (Bound nu)
      (comp_env_fun_univs mm) (S mm) [Kreturn (S mm)] body st st' [] 0 s' R' HW
      ltac:(by first [exact: mode_ok_appB|rw -List.rev_app_distr; exact: mode_ok_appB]) Hwb Eb Hok Hpre Hfuns Hcenv Hm Henv' ltac:(by rw Hst)
      (npops0 [Kreturn (S mm)] (S mm) isT) ltac:(by move=> k0 [<-]) Hsh (fin_star _ _ _ _ _ Hfin Hs').
    by exists v; apply: sl_apply_exact. }
    (* the body of a cofixpoint ([mk_cofix_body]) *)
    move=> [md [N [lb [envv [ls [ρ0 [vs0 [ws0 [Hcb [Hf0 [Eρ [EN [Hn0 Es]]]]]]]]]]]]].
    subst s ρ.
    have HN : #|ws0 ++ ws| = N.
      by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf) EN; lia.
    have [r [FVT [st [body [st' [s2 [Hs2 [Hcomp [Hok [Hpre [Hfuns [Hcenv [Hmo [Hwfb [Hm Henv']]]]]]]]]]]]]]] :=
      cofix_body_pre W1 ρ0 N b lb envv ls (vs0 ++ vs) (ws0 ++ ws) extras (frame ra e x ++ rest) a σ
        Hcb (Forall2_app Hf0 Hf) HN.
    rw List.rev_app_distr -app_assoc in Henv' Hmo Hwfb.
    have [v Hv] := IHe _ _ (fun H => Hnw (wap_exact _ _ _ _ Heq H)) W1 md r (N + 1) (cont_cofix N)
      body st st' FVT 1 s2 _ HW Hmo Hwfb Hcomp Hok Hpre Hfuns Hcenv Hm Henv' Hsi
      (Nat.le_0_l _) ltac:(by []) (shape_none (cont_cofix N) _ erefl) (fin_star _ _ _ _ _ Hfin Hs2).
    by exists v; apply: sl_apply_exact.
  move=> [md [N [pr [p [FVT [envv [ρ0 [vs0 [ws0 [Hba [Hmo [Hwf [Henv [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]]]]]]].
  subst s ρ.
  have HN : #|ws0 ++ ws| = N.
    by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf) EN; lia.
  have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
    body_pre W1 N pr b p FVT envv ρ0 (vs0 ++ vs) (ws0 ++ ws) extras ra e x rest a σ Hba Henv
      (Forall2_app Hf0 Hf) HN (ne_app_l _ _ (ne_app_r _ _ Hwne)).
  rw List.rev_app_distr -app_assoc in Henv'.
  have Hwb : wf_lamM md #|List.rev vs ++ List.rev vs0 ++ ρ0| b.
    by rw !length_app !List.length_rev (_ : #|vs| + (#|vs0| + #|ρ0|) = N + #|ρ0|) //; lia.
  have [v Hv] := IHe _ _ (fun H => Hnw (wap_exact _ _ _ _ Heq H)) W1 md (fenv N pr) N [Kreturn N]
    body st st' FVT 0 s' R' HW ltac:(by apply: (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf); apply: (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf0)) Hwb Eb Hok Hpre Hfuns Hcenv Hm Henv' ltac:(by rw Hst)
    (npops0 [Kreturn N] N isT)
    ltac:(by move=> k0 [<-]) Hsh (fin_star _ _ _ _ _ Hfin Hs').
  by exists v; apply: sl_apply_exact.
- (* over-application: the body, then the rest *)
  have [vs1 [vs2 [Evs Hl1]]] : exists vs1 vs2, vs = vs1 ++ vs2 /\ #|vs1| = m.
    by exists (firstn m vs), (skipn m vs); rw firstn_skipn length_firstn; split => //; lia.
  subst vs.
  have Hne2 : vs2 <> [] by move=> E; subst vs2; rw app_nil_r in Hgt; lia.
  have Hne1 : vs1 <> [] by move=> E; subst vs1; rw /= in Hl1; lia.
  have [ws1 [ws2 [Hf1 [Hf2 Ews]]]] := Forall2_app_inv_l _ _ Hf; subst ws; clear Hf.
  have Hw1 : ws1 <> [].
    by move=> E; subst ws1; apply: Hne1; apply/length_zero_iff_nil; rw (Forall2_length Hf1).
  case: ws2 Hf2 Hnorm Hwne => [|w2 ws2] Hf2 Hnorm Hwne.
    by exfalso; apply: Hne2; apply/length_zero_iff_nil; rw (Forall2_length Hf2).
  rw -app_assoc in Hnorm.
  case: (clos_entry W1 _ _ _ _ _ _ _ _ _ _ _ Hvf Hf1 Hw1 Hnorm) => [|[|]]; revgoals.
  { (* the body of a polymorphic constant *)
    move=> [nu [mm [lbl [fvs [vs0 [ws0 [Hpc [Hmo [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]].
    subst s ρ.
    have HN : #|ws0 ++ ws1| = S mm.
      by rw length_app -(pargs_length Hf0) -(Forall2_length Hf1) EN; lia.
    have Hmo1 : mode_ok (Bound nu) (List.rev (vs0 ++ vs1)) by rw List.rev_app_distr; exact: mode_ok_appB.
    have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
      poly_body_pre W1 nu mm b lbl (Vclos (Cpos (lpos lbl)) closure_info fvs) (vs0 ++ vs1) (ws0 ++ ws1)
        ((w2 :: ws2) ++ extras) ra e x rest a σ Hpc Hmo1 (pargs_app Hf0 Hf1) HN.
    rw List.rev_app_distr in Henv'.
    have Hwb : wf_lamM (Bound nu) #|List.rev vs1 ++ List.rev vs0| b.
      by rw length_app !List.length_rev (_ : #|vs1| + #|vs0| = S mm); [lia|exact: poly_wf Hpc].
    have [v1 Hv1] := IHe _ _ (fun H => Hnw (wap_over_body _ _ _ _ _ Hl1 Hne2 H)) W1 (Bound nu)
      (comp_env_fun_univs mm) (S mm) [Kreturn (S mm)] body st st' [] 0 s' R' HW ltac:(by first [exact: mode_ok_appB|rw -List.rev_app_distr; exact: mode_ok_appB]) Hwb Eb Hok
      Hpre Hfuns Hcenv Hm Henv' ltac:(by rw Hst)
      (npops0 [Kreturn (S mm)] (S mm) isT) ltac:(by move=> k0 [<-]) Hsh (fin_star _ _ _ _ _ Hfin Hs').
    have Hv1' : eval_sl sl (List.rev (vs0 ++ vs1)) b v1 by rw List.rev_app_distr.
    have Hnw2 : ~ wrong_apply sl v1 vs2.
      by move=> H; apply: Hnw; apply: wap_over Hl1 Hne2 (ok_of_sl _ _ _ Hv1) H.
    have Hfun1 := not_wrong_fun _ _ Hnw2.
    have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
      call_poly_body (off:=off) ge c gd lpos ak sl G W1 nu mm b lbl (Vclos (Cpos (lpos lbl)) closure_info fvs)
        (vs0 ++ vs1) (ws0 ++ ws1) ((w2 :: ws2) ++ extras) ra e x rest a v1 σ ((proj1 sim) _ _ _ Hv1' W1 HW)
        Hpc Hmo1 (pargs_app Hf0 Hf1) HN (fun _ => Hfun1) Hsi.
    have [v Hv] := IHk v1 vs2 ltac:(rw length_app in Hk; lia) Hnw2 Hne2 V1 w1 (w2 :: ws2) extras ra
      e x rest a1 σ1 s1 (wle_trans _ _ _ HW HV1) Hvw1 (vrels_mono _ _ _ _ HV1 Hf2) Hsi1 Hn1
      (fin_star _ _ _ _ _ Hfin Hs1).
    by exists v; apply: sl_apply_over Hv1 Hv. }
    (* the body of a cofixpoint ([mk_cofix_body]) *)
    move=> [md [N [lb [envv [ls [ρ0 [vs0 [ws0 [Hcb [Hf0 [Eρ [EN [Hn0 Es]]]]]]]]]]]]].
    subst s ρ.
    have HN : #|ws0 ++ ws1| = N.
      by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf1) EN; lia.
    have [r [FVT [st [body [st' [s2 [Hs2 [Hcomp [Hok [Hpre [Hfuns [Hcenv [Hmo [Hwfb [Hm Henv']]]]]]]]]]]]]]] :=
      cofix_body_pre W1 ρ0 N b lb envv ls (vs0 ++ vs1) (ws0 ++ ws1) ((w2 :: ws2) ++ extras)
        (frame ra e x ++ rest) a σ Hcb (Forall2_app Hf0 Hf1) HN.
    rw List.rev_app_distr -app_assoc in Henv' Hmo Hwfb.
    have [v1 Hv1] := IHe _ _ (fun H => Hnw (wap_over_body _ _ _ _ _ Hl1 Hne2 H)) W1 md r (N + 1)
      (cont_cofix N) body st st' FVT 1 s2 _ HW Hmo Hwfb Hcomp Hok Hpre Hfuns Hcenv Hm Henv' Hsi
      (Nat.le_0_l _) ltac:(by []) (shape_none (cont_cofix N) _ erefl) (fin_star _ _ _ _ _ Hfin Hs2).
    have Hnw2 : ~ wrong_apply sl v1 vs2.
      by move=> H; apply: Hnw; apply: wap_over Hl1 Hne2 (ok_of_sl _ _ _ Hv1) H.
    have Hfun1 := not_wrong_fun _ _ Hnw2.
    have Hv1' : eval_sl sl (List.rev (vs0 ++ vs1) ++ ρ0) b v1 by rw List.rev_app_distr -app_assoc.
    have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
      call_cofix_body W1 ρ0 N b lb envv ls (vs0 ++ vs1) (ws0 ++ ws1)
        ((w2 :: ws2) ++ extras) ra e x rest a v1 σ ((proj1 sim) _ _ _ Hv1' W1 HW) Hcb
        (Forall2_app Hf0 Hf1) HN (fun _ => Hfun1) Hsi.
    have [v Hv] := IHk v1 vs2 ltac:(rw length_app in Hk; lia) Hnw2 Hne2 V1 w1 (w2 :: ws2) extras ra
      e x rest a1 σ1 s1 (wle_trans _ _ _ HW HV1) Hvw1 (vrels_mono _ _ _ _ HV1 Hf2) Hsi1 Hn1
      (fin_star _ _ _ _ _ Hfin Hs1).
    by exists v; apply: sl_apply_over Hv1 Hv.
  move=> [md [N [pr [p [FVT [envv [ρ0 [vs0 [ws0 [Hba [Hmo [Hwf [Henv [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]]]]]]].
  subst s ρ.
  have HN : #|ws0 ++ ws1| = N.
    by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf1) EN; lia.
  have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
    body_pre W1 N pr b p FVT envv ρ0 (vs0 ++ vs1) (ws0 ++ ws1) ((w2 :: ws2) ++ extras) ra e x rest
      a σ Hba Henv (Forall2_app Hf0 Hf1) HN (ne_app_r _ _ (ne_cons_app _ _ _)).
  rw List.rev_app_distr -app_assoc in Henv'.
  have Hwb : wf_lamM md #|List.rev vs1 ++ List.rev vs0 ++ ρ0| b.
    by rw !length_app !List.length_rev (_ : #|vs1| + (#|vs0| + #|ρ0|) = N + #|ρ0|) //; lia.
  have [v1 Hv1] := IHe _ _ (fun H => Hnw (wap_over_body _ _ _ _ _ Hl1 Hne2 H)) W1 md (fenv N pr) N
    [Kreturn N] body st st' FVT 0 s' R' HW ltac:(by apply: (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf1); apply: (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hf0)) Hwb Eb Hok Hpre Hfuns Hcenv Hm Henv' ltac:(by rw Hst)
    (npops0 [Kreturn N] N isT) ltac:(by move=> k0 [<-]) Hsh (fin_star _ _ _ _ _ Hfin Hs').
  have Hnw2 : ~ wrong_apply sl v1 vs2.
    by move=> H; apply: Hnw; apply: wap_over Hl1 Hne2 (ok_of_sl _ _ _ Hv1) H.
  have Hfun1 := not_wrong_fun _ _ Hnw2.
  have Hv1' : eval_sl sl (List.rev (vs0 ++ vs1) ++ ρ0) b v1 by rw List.rev_app_distr -app_assoc.
  have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
    call_body W1 N pr b p FVT envv ρ0 (vs0 ++ vs1) (ws0 ++ ws1)
      ((w2 :: ws2) ++ extras) ra e x rest a v1 σ ((proj1 sim) _ _ _ Hv1' W1 HW) Hba Hmo Hwf Henv
      (Forall2_app Hf0 Hf1) HN (fun _ => Hfun1) (ne_app_r _ _ (ne_cons_app _ _ _)) Hsi.
  have [v Hv] := IHk v1 vs2 ltac:(rw length_app in Hk; lia) Hnw2 Hne2 V1 w1 (w2 :: ws2) extras ra
    e x rest a1 σ1 s1 (wle_trans _ _ _ HW HV1) Hvw1 (vrels_mono _ _ _ _ HV1 Hf2) Hsi1 Hn1
    (fin_star _ _ _ _ _ Hfin Hs1).
  by exists v; apply: sl_apply_over Hv1 Hv.
Qed.

(** *** Forcing *)

(** The continuation of the body of a cofixpoint ([cont_cofix], as in
    [sim_force_cofix]): with the value [wr] of the body in [accu], above
    the forced accumulator [Vref l] and its arguments, it overwrites the
    atom of the cell [l] with the evaluated atom and returns [wr]. *)
Lemma cofix_memo_run ar s3 wr l cargs rp e x sp clos σ3 cl3 t3 clos3 fs3 :
  #|cargs| = ar ->
  matchk (cont_cofix ar) s3
    (mkRegs (SVal (Vref l) :: map SVal cargs ++ frame rp e x ++ sp) wr clos 0 σ3) ->
  nth_error σ3 l = Some cl3 -> cell_atom cl3 = Vblock t3 (clos3 :: fs3) ->
  let blk := Vblock atom_cofixevaluated_tag [clos3; wr] in
  let σ4 := firstn l σ3 ++ mkCell blk (cell_args cl3) :: skipn (S l) σ3 in
  set_atom σ3 l blk = Some σ4 /\ Dyn.gstar (off:=off) c gd s3 (mkState rp sp wr e x σ4).
Proof.
move=> Har Hm3 Hcl3 Hat3' blk σ4.
set sp1 := SVal (Vref l) :: map SVal cargs ++ frame rp e x ++ sp in Hm3.
(* PUSH; PUSH; ACC 2 *)
have [s4 [Hs4 Hm4]] := advance _ _ _ _ _ _ _ _ _ Hm3 erefl erefl.
have [s5 [Hs5 Hm5]] := advance _ _ _ _ _ _ _ _ _ Hm4 erefl erefl.
set R6 := mkRegs (SVal wr :: SVal wr :: sp1) (Vref l) clos 0 σ3.
have [s6 [Hs6 Hm6]] := advance _ _ _ _ _ _ _ _ _ Hm5 erefl erefl.
have {}Hm6 : matchk _ s6 R6 := Hm6.
(* GETFIELD 2: the atom of the cell *)
have [q6 [Es6 [Hd6 Hpl6]]] := matchk_dec _ _ _ _ _ Hm6 erefl erefl erefl.
set q7 := (q6 + isize (emit_instr (Kfield 2)))%Z in Hd6 Hpl6.
have Hst6 : Dyn.gstar (off:=off) c gd s6 (at_pc (Cpos q7) (set_accu R6 (Vblock t3 (clos3 :: fs3)))).
  rw Es6; apply: Dyn.gstar_one; last by eapply Dyn.gdyn_at; [exact: Hd6| |pend].
  by rw /at_pc /=; apply: SR_getfield Hd6 _; rw /= Hcl3 /= Hat3'.
(* GETFIELD 0: the closure of the body *)
have [Hd7 Hpl7] := ctrl_dec (Kfield 0) _ q7 _ erefl erefl erefl Hpl6.
set q8 := (q7 + isize (emit_instr (Kfield 0)))%Z in Hd7 Hpl7.
have Hst7 : Dyn.gstar (off:=off) c gd (at_pc (Cpos q7) (set_accu R6 (Vblock t3 (clos3 :: fs3))))
                 (at_pc (Cpos q8) (set_accu R6 clos3)).
  apply: Dyn.gstar_one; last by eapply Dyn.gdyn_at; [exact: Hd7| |pend].
  by rw /at_pc /=; apply: SR_getfield Hd7 _.
(* MAKEBLOCK 2: the evaluated atom *)
have [Hd8 Hpl8] := ctrl_dec (Kmakeblock 2 cofix_evaluated_tag) _ q8 _ erefl erefl erefl Hpl7.
set q9 := (q8 + isize (emit_instr (Kmakeblock 2 cofix_evaluated_tag)))%Z in Hd8 Hpl8.
set R9 := mkRegs (SVal wr :: sp1) blk clos 0 σ3.
have Hst8 : Dyn.gstar (off:=off) c gd (at_pc (Cpos q8) (set_accu R6 clos3)) (at_pc (Cpos q9) R9).
  apply: Dyn.gstar_one; last by eapply Dyn.gdyn_safe; [exact: Hd8| |pend].
  by rw /at_pc /=; apply: SR_makeblock Hd8 _ _.
(* PUSH; ACC 2; SETFIELD 2 *)
have Hm9 := code_at _ _ R9 Hpl8 ltac:(pend).
have [s10 [Hs10 Hm10]] := advance _ _ _ _ _ _ _ _ _ Hm9 erefl erefl.
set R11 := mkRegs (SVal blk :: SVal wr :: sp1) (Vref l) clos 0 σ3.
have [s11 [Hs11 Hm11]] := advance _ _ _ _ _ _ _ _ _ Hm10 erefl erefl.
have {}Hm11 : matchk _ s11 R11 := Hm11.
have [q11 [Es11 [Hd11 Hpl11]]] := matchk_dec _ _ _ _ _ Hm11 erefl erefl erefl.
set q12 := (q11 + isize (emit_instr (Ksetfield 2)))%Z in Hd11 Hpl11.
have Hset : set_atom σ3 l blk = Some σ4 by rw /set_atom Hcl3.
set R12 := mkRegs (SVal wr :: sp1) (Vref l) clos 0 σ4.
have Hst11 : Dyn.gstar (off:=off) c gd s11 (at_pc (Cpos q12) R12).
  rw Es11; apply: Dyn.gstar_one; last by eapply Dyn.gdyn_safe; [exact: Hd11| |pend].
  by rw /at_pc /=; apply: SR_setfield Hd11 Hset.
(* ACC 0; RETURN *)
have Hm12 := code_at _ _ R12 Hpl11 ltac:(pend).
set R13 := mkRegs (SVal wr :: sp1) wr clos 0 σ4.
have [s13 [Hs13 Hm13]] := advance _ _ _ _ _ _ _ _ _ Hm12 erefl erefl.
have {}Hm13 : matchk _ s13 R13 := Hm13.
have Hret := ret_exec _ _ _ _ [] rp e x sp Hm13 erefl
  ltac:(by exists (SVal wr :: SVal (Vref l) :: map SVal cargs); split => //;
           rw /= length_map; split => //; lia) ltac:(by []).
split => //.
apply: (Dyn.gstar_trans _ _ _ _ _ Hs4); apply: (Dyn.gstar_trans _ _ _ _ _ Hs5).
apply: (Dyn.gstar_trans _ _ _ _ _ Hs6); apply: (Dyn.gstar_trans _ _ _ _ _ Hst6).
apply: (Dyn.gstar_trans _ _ _ _ _ Hst7); apply: (Dyn.gstar_trans _ _ _ _ _ Hst8).
apply: (Dyn.gstar_trans _ _ _ _ _ Hs10); apply: (Dyn.gstar_trans _ _ _ _ _ Hs11).
apply: (Dyn.gstar_trans _ _ _ _ _ Hst11); apply: (Dyn.gstar_trans _ _ _ _ _ Hs13).
exact: Hret.
Qed.

(** Forcing a cofixpoint. Its cell is evaluated: the machine takes a
    step and forces the memoised value, which is the value of the body
    by the store invariant. Or it is not: the machine calls the body,
    which evaluates at a lower level (the call is a step), memoises its
    value and forces it. L1 does not go wrong, so the cofixpoint has all
    its arguments. *)
Lemma back_force n :
  (forall m, n = S m -> forall ρ t, B_eval m ρ t) ->
  (forall m, n = S m -> forall v, B_force m v) ->
  forall v, B_force n v.
Proof.
move=> IHe IHf v Hnw W1 rp R HW [Hfp Hfps] HpR Hvw Hsi Hfin.
case Ec: (L.is_cofix v); last by exists v; apply: sl_force_done.
case: v Ec Hnw Hvw => // ρ defs i args _ Hnw Hvw.
have [l [Ea Hl]] := vrel_cofix_inv ge c gd lpos ak sl _ _ _ _ _ _ Hvw.
have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [Hfa [Hcc [Hmo [Hwf [HFV [Huf [Hcyc [Hlb Hat]]]]]]]]]]]]]]]]] :=
  cell_cofix ge c gd lpos ak sl G _ _ _ _ _ _ _ Hsi Hl.
case: Hat => [Hat|[r [wr [Hat [Hun Hvr]]]]]; last first.
- (* evaluated: the memoised value is the value of the body *)
  have [s1 [Hst1 [Hdy1 Hs1]]] := Hfps R l cl _ _ HpR Ea Hcl Hat.
  have [m [Em Hfm]] := fin_step_star _ _ _ _ _ _ Hfin Hst1 Hdy1 Hs1.
  move: Hun => [ρ' [defs' [i' [args' [ty [bd [ids [b [[<- <- <- <-] [Hd [Hb [_ Hr]]]]]]]]]]]].
  have Hlen : #|args| = #|ids|.
    case: (Nat.eq_dec #|args| #|ids|) => // H; exfalso; apply: Hnw.
    exact: (wfo_arity _ _ _ _ _ _ _ _ Hd Hb H).
  rw -Hlen firstn_all in Hr.
  have Hnwr : ~ wrong_force sl r.
    move=> H; apply: Hnw.
    exact: (wfo_next _ _ _ _ _ _ _ _ _ Hd Hb Hlen Hr H).
  have {}Hr : eval_sl sl (List.rev args ++ L.cofix_env ρ defs) b r.
    apply: (eval_sl_of_ok_all _ _).1 Hr _ => H; apply: Hnw.
    exact: (wfo_body _ _ _ _ _ _ _ _ Hd Hb Hlen H).
  have [w Hw] := IHf m Em r Hnwr W1 rp (set_accu R wr) HW (conj Hfp Hfps) HpR Hvr Hsi Hfm.
  by exists w; apply: sl_force_cofix Hd Hb Hlen Hr Hw.
- (* not evaluated: the body is called, and its continuation memoises *)
  case Ed: (nth_error defs i) => [[ty bd]|]; last by exfalso; apply: Hnw; apply: wfo_nodef.
  case Eb: (decompose_Llam bd) => [ids b].
  have Hlen : #|args| = #|ids|.
    case: (Nat.eq_dec #|args| #|ids|) => // H; exfalso; apply: Hnw.
    exact: (wfo_arity _ _ _ _ _ _ _ _ Ed Eb H).
  set clos := cofix_clos lpos #|defs| l0 fvs tcs lb in Hat.
  have [Hf1 _] := Hfp R l cl HpR Ea Hcl.
  have Hlw0 : #|cell_args cl| = #|ids| by rw -(Forall2_length Hfa).
  have Hs1 := Hf1 clos (Cpos (lpos lb)) Hat erefl
    (cofix_args_code ge c gd lpos ak sl _ _ _ _ _ _ _ _ _ _ _ Hcc Ed Eb Hlb Hlw0).
  have [_ [_ [Hbodies _]]] := Hcc.
  have [ids' [b' [lb' [st [body [st' [mx [Hb' [Hlb' [Hok [Hcomp [Hpre [Hfuns [q Hpl]]]]]]]]]]]]]] :=
    Hbodies _ _ _ Ed.
  rw Eb in Hb'; case: Hb' => ? ?; subst ids' b'.
  rw Hlb in Hlb'; case: Hlb' => ?; subst lb'.
  have Hlw : #|cell_args cl| = #|ids| by rw -(Forall2_length Hfa).
  set stk := frame rp (r_env R) (r_extra R) ++ r_sp R in Hs1.
  set sp1 := SVal (Vref l) :: map SVal (cell_args cl) ++ stk in Hs1.
  set R1 := mkRegs sp1 (Vref l) clos 0 (r_store R).
  have [s2 [Hs2 Hm2]] : exists s2,
      Dyn.gstar (off:=off) c gd (mkState (Cpos (lpos lb)) sp1 (Vref l) clos #|cell_args cl| (r_store R)) s2 /\
      matchk body s2 R1.
  { have [H1 H2] := add_grab_layout ge c gd lpos ak sl _ _ _ _ Hpl.
    case: (Nat.eq_dec (#|ids| + 1) 1) => HN.
    + have [s2 [Hs2 Hm2]] := ens_step _ _ _ R1 (H1 HN) ltac:(pend).
      exists s2; split => //.
      by move: Hs2; rw /at_pc /R1 /= Hlw (_ : #|ids| = 0) //; lia.
    + have [_ [Hdg Hpl2]] := H2 HN.
      have [s2 [Hs2 Hm2]] := ens_step _ _ _ R1 Hpl2 ltac:(pend).
      exists s2; split => //.
      rw (_ : #|ids| + 1 = S #|ids|) ?grab_instr_pos in Hdg; first lia.
      apply: (Dyn.gstar_step _ _ _ _ _ _ _ Hs2); last by eapply Dyn.gdyn_safe; [exact: Hdg| |pend].
      rw /at_pc /R1 /= (_ : 0 = #|cell_args cl| - #|ids|); first lia.
      by apply: SR_grab Hdg _; lia. }
  have Henv1 : env_relW W1 (List.rev args ++ L.cofix_env ρ defs) (comp_env_cofix #|defs| #|ids|)
                 (#|ids| + 1) FVT R1.
    by rw -Hlen; apply: (cofix_body_env ge c gd lpos ak sl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcc HFV Huf Hcyc Hfa); pend.
  have Hcenv1 : cenv_ok (comp_env_cofix #|defs| #|ids|) (#|ids| + 1) 1.
    split; first by rw /= length_add_param /= Nat.add_0_r.
    move=> k pos /=; rw nth_add_param; case: Nat.ltb_spec => Hk; last by rw nth_error_nil.
    by move=> [<-]; lia.
  have Hwfb : wf_lamM md #|List.rev args ++ L.cofix_env ρ defs| b.
    rw length_app List.length_rev /L.cofix_env length_app L.length_cofix_vals Hlen.
    exact: wf_cofix_def Hwf Ed Eb.
  (* the call is at least a step: the stack grows *)
  have [m [Em Hfm]] : exists m, n = S m /\ fin m s2.
    case: (Dyn.gstar_inv _ _ _ _ Hs1) => [E|[s1' [Hst [Hdy Hs']]]].
      have := f_equal (fun s => #|st_sp s|) E.
      by rw /= /sp1 /stk /= !length_app length_map /=; lia.
    exact: fin_step_star Hfin Hst Hdy (Dyn.gstar_trans _ _ _ _ _ Hs' Hs2).
  (* the body evaluates *)
  have Hmob : mode_ok md (List.rev args ++ L.cofix_env ρ defs).
    by rw /L.cofix_env; apply: (mode_ok_rev _ _ _ _ _ _ _ _ _ _ _ Hfa); apply: mode_ok_app (no_uinst_cofix_vals _ _ _) Hmo.
  have [v Hv] := IHe m Em _ _ (fun H => Hnw (wfo_body _ _ _ _ _ _ _ _ Ed Eb Hlen H)) W1 md
    (comp_env_cofix #|defs| #|ids|) (#|ids| + 1) (cont_cofix #|ids|) body st st' FVT 1 s2 R1 HW
    Hmob Hwfb Hcomp Hok Hpre Hfuns Hcenv1 Hm2 Henv1 Hsi (Nat.le_0_l _) ltac:(move=> k; discriminate)
    (shape_none (cont_cofix #|ids|) R1 erefl) Hfm.
  (* where the machine is then: its value is memoised *)
  have := (proj1 sim) _ _ _ Hv W1 HW md (comp_env_cofix #|defs| #|ids|) (#|ids| + 1)
    (cont_cofix #|ids|) body st st' FVT 1 s2 R1 Hmob Hwfb Hcomp Hok Hpre Hfuns Hcenv1 Hm2 Henv1 Hsi
    (Nat.le_0_l _) ltac:(by []).
  rw /PostW /= => -[W2 [wr [s3 [HW2 [Hs3 [Hvr [Hinv1 Hm3]]]]]]].
  set σ3 := st_store s3 in Hinv1 Hm3.
  have Hl1 := wle_nth _ _ _ _ HW2 Hl.
  have [md3 [cl3 [lbls3 [FVT3 [fvs3 [tcs3 [l03 [lb3
      [Hcl3 [Hfa3 [Hcc3 [Hmo3 [Hwf3 [HFV3 [Huf3 [Hcyc3 [Hlb3 [Hat3 Hbl3]]]]]]]]]]]]]]]]]] :=
    cell_cofix_block ge c gd lpos ak sl G _ _ _ _ _ _ _ Hinv1 Hl1.
  set clos3 := cofix_clos lpos #|defs| l03 fvs3 tcs3 lb3 in Hat3.
  have [t3 [fs3 Hat3']] : exists t fs, cell_atom cl3 = Vblock t (clos3 :: fs).
    by case: Hat3 => [->|[r [w0 [-> _]]]]; eexists _, _.
  have [Hset Hs4] := cofix_memo_run #|ids| s3 wr l (cell_args cl) rp (r_env R) (r_extra R) (r_sp R)
    clos σ3 cl3 t3 clos3 fs3 Hlw Hm3 Hcl3 Hat3'.
  set blk := Vblock atom_cofixevaluated_tag [clos3; wr] in Hset Hs4.
  set σ4 := firstn l σ3 ++ mkCell blk (cell_args cl3) :: skipn (S l) σ3 in Hset Hs4.
  have Hinv4 : store_invW W2 σ4.
    have Hca : atom_clos blk = atom_clos (cell_atom cl3) by rw Hat3'.
    apply: (store_invW_set ge c gd lpos ak sl G _ _ _ _ _ _ _ Hinv1 Hl1 Hcl3 Hca _ Hset).
    left; exists md3, ρ, defs, i, args, lbls3, FVT3, fvs3, tcs3, l03, lb3; do 9 (split => //).
    split; last by apply: cofix_block_sto Hbl3; exact: sto_le_set Hcl3 Hca Hset.
    right; exists v, wr; split => //; split => //.
    exists ρ, defs, i, args, ty, bd, ids, b; do 3 (split => //); split; first lia.
    rw -Hlen firstn_all; exact: ok_of_sl Hv.
  (* its value is forced, at a lower level *)
  have Hfin4 : fin m (at_pc rp (set_store (set_accu R wr) σ4)).
    exact: fin_star Hfm (Dyn.gstar_trans _ _ _ _ _ Hs3 Hs4).
  have Hnwv : ~ wrong_force sl v.
    move=> H; apply: Hnw.
    exact: (wfo_next _ _ _ _ _ _ _ _ _ Ed Eb Hlen (ok_of_sl _ _ _ Hv) H).
  have [w Hw] := IHf m Em v Hnwv W2 rp (set_store (set_accu R wr) σ4) (wle_trans _ _ _ HW HW2)
    (conj Hfp Hfps) HpR Hvr Hinv4 Hfin4.
  by exists w; apply: sl_force_cofix Ed Eb Hlen Hv Hw.
Qed.

(** *** The converse simulation *)

(** Immediates are integers. *)
Lemma imm_ints vs : forallb L.is_imm vs -> exists xs, vs = map L.Vint xs.
Proof.
elim: vs => [|v vs IH] /=; first by exists [].
case: v => // i /IH [xs ->]; by exists (i :: xs).
Qed.


(** Entering the closure of the body of a polymorphic constant (the
    value of its global data slot) with the instance and the arguments,
    as the polymorphic cases of [back_apply]. *)
Lemma back_poly_apply m nu mm b lbl u' vs W1 ws envv extras ra e x rest a σ :
  (forall ρ t, B_eval m ρ t) -> (forall f vs, B_apply m f vs) ->
  poly_code ge c gd lpos nu mm b lbl -> mode_ok (Bound nu) [L.Vuinst u'] -> wle W W1 ->
  pargs_rel ge (vrelW W1) (Bound nu) [] (L.Vuinst u' :: vs) ws -> store_invW W1 σ ->
  ~ wrong_apply sl (L.Vclos [] (S mm) b) (L.Vuinst u' :: vs) ->
  fin m (at_fun (lpos lbl) envv (ws ++ extras) (frame ra e x ++ rest) a σ) ->
  exists v, apply_sl sl (L.Vclos [] (S mm) b) (L.Vuinst u' :: vs) v.
Proof.
move=> IHe IHapp Hpc Hmd1 HW Hf Hsi Hnw Hfin.
have Hmo : forall l, mode_ok (Bound nu) (List.rev (L.Vuinst u' :: l)).
  by move=> l; rw /=; apply: mode_ok_appB Hmd1.
case: (Nat.lt_trichotomy #|L.Vuinst u' :: vs| (S mm)) => [Hlt|[Heq|Hgt]].
- by eexists; apply: sl_apply_partial.
- have HN : #|ws| = S mm by rw -(pargs_length Hf).
  have Hmo1 := Hmo vs.
  have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
    poly_body_pre W1 nu mm b lbl envv _ ws extras ra e x rest a σ Hpc Hmo1 Hf HN.
  have Hwb : wf_lamM (Bound nu) #|List.rev (L.Vuinst u' :: vs)| b.
    by rw List.length_rev Heq; exact: poly_wf Hpc.
  have Hnb : ~ wrong sl (List.rev (L.Vuinst u' :: vs)) b.
    by move=> H; apply: Hnw; apply: wap_exact Heq _; rw app_nil_r.
  have [v Hv] := IHe _ _ Hnb W1 (Bound nu) (comp_env_fun_univs mm) (S mm) [Kreturn (S mm)] body st st'
    [] 0 s' R' HW Hmo1 Hwb Eb Hok Hpre Hfuns Hcenv Hm Henv' ltac:(by rw Hst)
    (npops0 [Kreturn (S mm)] (S mm) isT) ltac:(by move=> k0 [<-]) Hsh (fin_star _ _ _ _ _ Hfin Hs').
  by exists v; apply: sl_apply_exact => //; rw app_nil_r.
- have [vs1 [vs2 [Evs Hl1]]] : exists vs1 vs2, L.Vuinst u' :: vs = vs1 ++ vs2 /\ #|vs1| = S mm.
    by exists (firstn (S mm) (L.Vuinst u' :: vs)), (skipn (S mm) (L.Vuinst u' :: vs));
      rw firstn_skipn length_firstn; split => //; lia.
  have Hne2 : vs2 <> [] by move=> E; rw E app_nil_r in Evs; rw Evs in Hgt; lia.
  have Hne1 : vs1 <> [] by move=> E; rw E in Hl1.
  have Hmo1 : mode_ok (Bound nu) (List.rev vs1).
    by case: vs1 Evs Hne1 {Hl1} => [_ /(_ erefl) []|a1 vs1 /= [<- _] _]; exact: Hmo.
  rw Evs in Hf Hnw *.
  have [ws1 [ws2 [Hf1 [Hf2 Ews]]]] := pargs_app_inv Hf Hne1; subst ws; clear Hf.
  case: ws2 Hf2 Hfin => [|w2 ws2] Hf2 Hfin.
    by exfalso; apply: Hne2; apply/length_zero_iff_nil; rw (Forall2_length Hf2).
  rw -app_assoc in Hfin.
  have HN : #|ws1| = S mm by rw -(pargs_length Hf1).
  have [st [body [st' [s' [R' [Hs' [Eb [Hok [Hpre [Hfuns [Hcenv [Hm [Henv' [Hsh Hst]]]]]]]]]]]]]] :=
    poly_body_pre W1 nu mm b lbl envv vs1 ws1 ((w2 :: ws2) ++ extras) ra e x rest a σ Hpc Hmo1 Hf1 HN.
  have Hwb : wf_lamM (Bound nu) #|List.rev vs1| b.
    by rw List.length_rev Hl1; exact: poly_wf Hpc.
  have Hnb : ~ wrong sl (List.rev vs1) b.
    by move=> H; apply: Hnw; apply: wap_over_body Hl1 Hne2 _; rw app_nil_r.
  have [v1 Hv1] := IHe _ _ Hnb W1 (Bound nu) (comp_env_fun_univs mm) (S mm) [Kreturn (S mm)] body st
    st' [] 0 s' R' HW Hmo1 Hwb Eb Hok Hpre Hfuns Hcenv Hm Henv' ltac:(by rw Hst)
    (npops0 [Kreturn (S mm)] (S mm) isT) ltac:(by move=> k0 [<-]) Hsh (fin_star _ _ _ _ _ Hfin Hs').
  have Hv1' : eval_sl sl (List.rev vs1 ++ []) b v1 by rw app_nil_r.
  have Hnw2 : ~ wrong_apply sl v1 vs2.
    by move=> H; apply: Hnw; apply: wap_over Hl1 Hne2 (ok_of_sl _ _ _ Hv1') H.
  have Hfun1 := not_wrong_fun _ _ Hnw2.
  have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
    call_poly_body (off:=off) ge c gd lpos ak sl G W1 nu mm b lbl envv vs1 ws1 ((w2 :: ws2) ++ extras) ra e x
      rest a v1 σ ((proj1 sim) _ _ _ Hv1 W1 HW) Hpc Hmo1 Hf1 HN (fun _ => Hfun1) Hsi.
  have [v Hv] := IHapp v1 vs2 Hnw2 Hne2 V1 w1 (w2 :: ws2) extras ra e x rest a1 σ1 s1
    (wle_trans _ _ _ HW HV1) Hvw1 (vrels_mono _ _ _ _ HV1 Hf2) Hsi1 Hn1 (fin_star _ _ _ _ _ Hfin Hs1).
  by exists v; apply: sl_apply_over Hv1' Hv.
Qed.

Lemma back_args_of n ls :
  Forall (fun t => forall ρ, B_eval n ρ t) ls -> forall ρ, B_args n ρ ls.
Proof.
elim=> [|l ls0 Hl _ IH] ρ.
- by move=> _ W1 md r base i c0 code st st' FV tt s R _ Hmd _ Hne; case: Hne.
- exact: back_args_cons (Hl ρ) (IH ρ).
Qed.

(** The arguments, then the instance and the constant, of
    [compile_constant] with arguments: the arguments evaluate, and the
    machine reaches the application. *)
Lemma const_app_prefix_back n md ρ kn u u' args W1 r d K st2 code st3 FV tt s R :
  B_args n ρ args -> ~ wrong_args sl ρ args -> wle W W1 -> mode_ok md ρ ->
  isB md \/ u <> [] ->
  forallb (wf_lamM md #|ρ|) args -> args <> [] -> L.inst_eval (L.cur_inst ρ) u = Some u' ->
  comp_args (fun a sz cont => a sz cont)
    (compile_instance (gmode md) r u ::
     map (fun a sz cont => compile_lam (gmode md) r a sz cont) args)
    d (Kpush :: Kgetglobal kn :: K) st2 = (code, st3) ->
  fv_ok st2 -> is_prefix (rev (fv_rev (cs_fv st3))) FV -> Funs (cs_funs st3) ->
  cenv_ok r d tt -> matchk code s R -> env_relW W1 ρ r d FV R -> store_invW W1 (r_store R) ->
  fin n s ->
  exists vs V1 ws s1 σ1, eval_args_sl sl ρ args vs /\ wle W1 V1 /\ Dyn.gstar (off:=off) c gd s s1 /\
    Forall2 (vrelW V1) vs ws /\ #|ws| = #|args| /\ store_invW V1 σ1 /\
    matchk K s1 (mkRegs (map SVal (inst_val ge u' :: ws) ++ r_sp R) (ge_const_val ge kn) (r_env R)
                  (r_extra R) σ1).
Proof.
move=> IHargs Hnargs HW Hmd Hcl Hwa Hne Hi Ea Hok2 Hpre Hfuns Hcenv Hm Henv Hsi Hfin.
rw comp_args_loop /= length_map Nat.sub_0_r in Ea.
apply bind_inv in Ea as [ci [st4 [Eci Ea]]]; rw Nat.sub_0_r in Eci.
have Ea' : args_loop (compile_lam (gmode md) r) (d + (#|args| - 1)) 0 args (Kpush :: ci) st4 =
    (code, st3).
  move: Ea; rw args_loop_map (args_loop_shift lpos ak sl).
  rw (_ : d + (#|args| - 0) - 1 = d + (#|args| - 1)); first by case: (args) Hne => //= *; lia.
  by case: (args) Hne.
have [_ Hok4] := mono_compile_instance _ _ _ _ _ _ _ _ Eci Hok2.
have Hn : 1 <= #|args| by case: (args) Hne => //= *; lia.
have Ed : d + (#|args| - 1) - (0 + #|args| - 1) = d by lia.
have [vs Hargs] := IHargs Hnargs W1 md r _ 0 _ code st4 st3 FV tt s R HW Hmd Hwa Hne Ea' Hok4
  Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl isT Hfin.
have [V1 [ws [s1 [σ1 [HV1 [Hs1 [Hf [Hlw [Hsi1 Hm1]]]]]]]]] :=
  const_args_prefix (off:=off) ge c gd lpos ak sl G W W1 md ρ args vs r d kn u u' K ci st2 st4 code st3
    FV tt s R ((proj1 (proj2 sim)) _ _ _ Hargs) HW (ok_of_args_sl _ _ _ Hargs) Hmd Hcl Hwa Hne Eci Ea'
    Hok2 Hpre Hfuns Hcenv Hm Henv Hsi Hi.
by exists vs, V1, ws, s1, σ1.
Qed.

(** A constant applied to a universe instance and arguments
    ([compile_constant]). *)
Lemma back_app_const n ρ f args kn u :
  const_head f = Some (kn, u) ->
  (forall m, n = S m -> forall f vs, B_apply m f vs) ->
  (forall m, n = S m -> forall ρ t, B_eval m ρ t) ->
  B_args n ρ args -> B_eval n ρ (Lapp f args).
Proof.
move=> Hch IHapp IHe IHargs Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns
  Hcenv Hm Henv Hsi Hnp _ Hsh Hfin.
case: f Hch Hnw Hwf Hc => // kn0 [//|l0 u0] /= [-> Eu] Hnw Hwf Hc.
have Hu : u <> [] by rw -Eu.
rw Eu in Hnw Hwf *.
have Hnargs : ~ wrong_args sl ρ args by move=> H; apply: Hnw; apply: w_app_args.
move: Hwf => /andP [/andP [/Nat.ltb_lt Hn Hwf] Hwa].
have Hne : args <> [] by move=> E; rw E /= in Hn; lia.
have Hvne : forall vs, eval_args_sl sl ρ args vs -> vs <> [].
  move=> vs /eval_args_sl_length Hl E; subst vs; apply: Hne.
  by apply/length_zero_iff_nil.
have Hcl : isB md \/ u <> [] by destruct md; [right; rw -Eu|left].
have [u' Hi] := inst_eval_total _ _ u Hmd ltac:(by rw -Eu).
have Hpos : 0 < #|u| by rw -Eu /=; lia.
(* the constant: an accumulator, or the closure of a polymorphic body *)
have Hk : G kn = Some BCconstant \/ exists mk b lbl, G kn = Some (BCdefined_poly #|u| mk b) /\
    (Z.of_nat #|u| <= 2 ^ 62)%Z /\ ge_const_val ge kn = Vclos (Cpos (lpos lbl)) closure_info [] /\
    poly_code ge c gd lpos #|u| #|(decompose_Llam b).1| (decompose_Llam b).2 lbl.
{ case Eg: (G kn) => [[mk b|kn'||nu mk b]|];
    try by exfalso; apply: Hnw; apply: w_app_f; apply: w_const_inst_none => // [? ?|]; rw Eg.
  - by left.
  - case: (Nat.eq_dec nu #|u|) => Enu; last first.
      by exfalso; apply: Hnw; apply: w_app_f; apply: w_const_inst_none => // [? ?|]; rw Eg;
        congruence.
    subst nu; right; exists mk, b.
    have [lbl [Ewa Hpc]] := (Hcs kn).2.2 _ _ _ Eg Hpos.
    by have Hb := UB _ _ _ _ Eg; exists lbl. }
have Hacc : forall vs, eval_args_sl sl ρ args vs -> G kn = Some BCconstant ->
    exists v, eval_sl sl ρ (Lapp (Lconst kn u) args) v.
  move=> vs Hargs Eg; eexists.
  exact: sl_app Hargs (sl_const_accu_inst _ _ _ _ _ Hu Eg Hi) (sl_apply_accu _ _ _ _ (Hvne _ Hargs)).
set wa := ge_const_val ge kn.
have Hend : forall mk b lbl, G kn = Some (BCdefined_poly #|u| mk b) -> (Z.of_nat #|u| <= 2 ^ 62)%Z ->
    poly_code ge c gd lpos #|u| #|(decompose_Llam b).1| (decompose_Llam b).2 lbl ->
    forall vs m V1 ws σ1 extras ra e x rest, eval_args_sl sl ρ args vs -> n = S m -> wle W1 V1 ->
    Forall2 (vrelW V1) vs ws -> store_invW V1 σ1 ->
    fin m (at_fun (lpos lbl) wa ((inst_val ge u' :: ws) ++ extras) (frame ra e x ++ rest) wa σ1) ->
    exists v, eval_sl sl ρ (Lapp (Lconst kn u) args) v.
{ move=> mk b lbl Eg Hb Hpc vs m V1 ws σ1 extras ra e x rest Hargs Em HV1 Hf Hsi1 Hfm.
  have Hmd' : mode_ok (Bound #|u|) [L.Vuinst u'].
    by exists u'; rw (inst_eval_length _ _ _ Hi).
  have Hnwa : ~ wrong_apply sl (L.Vclos [] (S #|(decompose_Llam b).1|) (decompose_Llam b).2)
      (L.Vuinst u' :: vs).
    move=> /poly_wrong_split [H|[vf [Hap H]]]; apply: Hnw.
      by apply: w_app_f; exact: w_const_inst Eg (poly_clos_ok G b) Hi H.
    apply: w_app (ok_of_args_sl _ _ _ Hargs) _ H.
    exact: ok_const_inst Hu Eg (poly_clos_ok G b) Hi Hap.
  have [v Hv] := back_poly_apply m _ _ _ lbl u' vs V1 (inst_val ge u' :: ws) wa extras ra e x rest wa
    σ1 (IHe m Em) (IHapp m Em) Hpc Hmd' (wle_trans _ _ _ HW HV1)
    (or_intror (conj erefl (conj erefl (ex_intro _ u' (ex_intro _ vs (ex_intro _ ws
      (conj erefl (conj erefl Hf)))))))) Hsi1 Hnwa Hfm.
  have [vf [H1 H2]] := poly_apply_split _ _ _ _ _ _ _ (Hvne _ Hargs) Hv.
  exists v; apply: sl_app Hargs _ H2; apply: (sl_const_inst _ _ _ _ _ _ _ _ Hu Eg Hi).
  exact: poly_inst_ok_sl _ _ _ _ _ _ (poly_clos_ok G b) H1. }
have {}Hc : bind (set_max_stack_size sz) (fun _ => compile_constant (gmode md) r kn (l0 :: u0)
    (map (fun a sz cont => compile_lam (gmode md) r a sz cont) args) sz cont) st = (code, st')
  by [].
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /compile_constant => Hc.
apply bind_inv in Hc as [[] [st2 [E2 Hc]]].
have [_ Hok2] := mono_set_max_stack_size _ _ _ _ E2 Hok1.
move: Hc; rw /comp_app /= length_map Eu.
case Etc: (is_tailcall cont) => [k|] Hc.
- (* tail call: APPTERM *)
  apply bind_inv in Hc as [cf [st3 [Ec Ea]]]; case: Ec => Ecf Est; subst cf st3.
  have [vs [V1 [ws [s1 [σ1 [Hargs [HV1 [Hs1 [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
    const_app_prefix_back n md ρ kn u u' args W1 r sz _ st2 code st' FV tt s R IHargs Hnargs HW Hmd Hcl
      Hwa Hne Hi Ea Hok2 Hpre Hfuns Hcenv Hm Henv Hsi Hfin.
  case: Hk => [Hk|[mk [b [lbl [Eg [Hb [Ewa Hpc]]]]]]]; first exact: Hacc _ Hargs Hk.
  have Ewf : code_val wa = Some (Cpos (lpos lbl)) by rw /wa Ewa.
  have [extras [ra [e [x [rest [L [E1' [E2' E3']]]]]]]] := Hsh _ (is_tailcall_ret _ _ Etc).
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl ltac:(by apply/Nat.leb_le; lia).
  subst s1.
  have Hstep : step_rel c gd
      (at_pc (Cpos q) (mkRegs (map SVal (inst_val ge u' :: ws) ++ r_sp R) wa (r_env R) (r_extra R) σ1))
      (Continue (entry wa wa ((inst_val ge u' :: ws) ++ extras) (frame ra e x ++ rest) σ1)).
  { have -> : entry wa wa ((inst_val ge u' :: ws) ++ extras) (frame ra e x ++ rest) σ1 =
              mkState (Cpos (lpos lbl)) (map SVal (inst_val ge u' :: ws) ++ map SVal extras ++
                frame ra e x ++ rest) wa wa (r_extra R + #|args|) σ1.
      by rw /entry Ewf map_app -app_assoc length_app E3' /= Hlw; congr mkState; lia.
    have Hp : pop_vals (S #|args|) (map SVal (inst_val ge u' :: ws) ++ r_sp R) =
              Some (inst_val ge u' :: ws, r_sp R).
      by rw -Hlw; exact: (pop_vals_map (inst_val ge u' :: ws)).
    rw /at_pc /=; apply: SR_appterm Hd _ Hp _ _.
    + lia.
    + rw E1' (_ : k + S #|args| - S #|args| = k); first lia.
      rw (drop_app lpos ak sl); first lia.
      by rw -E2' skipn_all.
    + by rw Ewf. }
  have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin Hs1 Hstep
    ltac:(by eapply Dyn.gdyn_safe; [exact: Hd| |pend]).
  move: Hfm; rw /entry Ewf => Hfm.
  exact: Hend mk b lbl Eg Hb Hpc vs m V1 ws σ1 extras ra e x rest Hargs Em HV1 Hf Hsi1 Hfm.
- case: (Nat.leb_spec #|args| 3) Hc => Hle4 Hc.
  + (* short application: APPLY1..4 *)
    apply bind_inv in Hc as [cf [st3 [Ec Ea]]]; case: Ec => Ecf Est; subst cf st3.
    have [vs [V1 [ws [s1 [σ1 [Hargs [HV1 [Hs1 [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
      const_app_prefix_back n md ρ kn u u' args W1 r sz _ st2 code st' FV tt s R IHargs Hnargs HW
        Hmd Hcl Hwa Hne Hi Ea Hok2 Hpre Hfuns Hcenv Hm Henv Hsi Hfin.
    case: Hk => [Hk|[mk [b [lbl [Eg [Hb [Ewa Hpc]]]]]]]; first exact: Hacc _ Hargs Hk.
    have Ewf : code_val wa = Some (Cpos (lpos lbl)) by rw /wa Ewa.
    have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl
      ltac:(by apply/andP; split; apply/Nat.leb_le; lia).
    subst s1.
    set p := (q + isize (emit_instr (Kshort_apply (S #|args|))))%Z in Hd Hpl.
    have Hstep : step_rel c gd
        (at_pc (Cpos q) (mkRegs (map SVal (inst_val ge u' :: ws) ++ r_sp R) wa (r_env R) (r_extra R)
                                σ1))
        (Continue (entry wa wa ((inst_val ge u' :: ws) ++ [])
                         (frame (Cpos p) (r_env R) (r_extra R) ++ r_sp R) σ1)).
      rw /entry Ewf app_nil_r /at_pc /=; move: Hd; rw -Hlw => Hd.
      by apply: SR_apply_short Hd (pop_vals_map (inst_val ge u' :: ws) _) _.
    have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin Hs1 Hstep
      ltac:(by eapply Dyn.gdyn_safe; [exact: Hd| |pend]).
    move: Hfm; rw /entry Ewf => Hfm.
    exact: Hend mk b lbl Eg Hb Hpc vs m V1 ws σ1 [] (Cpos p) (r_env R) (r_extra R) (r_sp R) Hargs Em
      HV1 Hf Hsi1 Hfm.
  + (* long application: PUSH_RETADDR ... APPLY *)
    apply bind_inv in Hc as [[lr cont1] [st3 [El Hc]]]; cbv beta iota zeta in Hc.
    apply bind_inv in Hc as [cf [st4 [Ec Hc]]]; case: Ec => Ecf Est; subst cf st4.
    apply bind_inv in Hc as [ca [st5 [Ea Hc]]]; move: Hc => [Ecode Est]; subst code st5.
    have [_ Hok3] := mono_label_code _ _ _ _ El Hok2.
    have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm erefl erefl erefl.
    subst s.
    set p := (q + isize (emit_instr (Kpush_retaddr lr)))%Z in Hd Hpl.
    set R' := mkRegs (frame (Cpos (lpos lr)) (r_env R) (r_extra R) ++ r_sp R) (r_accu R)
                     (r_env R) 0 (r_store R).
    have Hcenv' : cenv_ok r (sz + 3) 0.
      by apply: cenv_ok_le (cenv_ok_push _ _ _ 3 Hcenv); lia.
    have Henv' : env_relW W1 ρ r (sz + 3) FV R'.
      exact: (env_rel_push W1 _ _ _ _ R R' (frame (Cpos (lpos lr)) (r_env R) (r_extra R)) _ Hcenv
               erefl erefl (Nat.le_0_l _) Henv).
    have Hs0 : Dyn.gstar (off:=off) c gd (at_pc (Cpos q) R) (at_pc (Cpos p) R').
      by apply: Dyn.gstar_one; [apply: SR_push_retaddr Hd|eapply Dyn.gdyn_safe; [exact: Hd| |pend]].
    have Hm0 := code_at _ _ R' Hpl ltac:(pend).
    have [vs [V1 [ws [s1 [σ1 [Hargs [HV1 [Hs1 [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
      const_app_prefix_back n md ρ kn u u' args W1 r (sz + 3) _ st3 ca st' FV 0 _ R' IHargs Hnargs
        HW Hmd Hcl Hwa Hne Hi Ea Hok3 Hpre Hfuns Hcenv' Hm0 Henv' Hsi (fin_star _ _ _ _ _ Hfin Hs0).
    case: Hk => [Hk|[mk [b [lbl [Eg [Hb [Ewa Hpc]]]]]]]; first exact: Hacc _ Hargs Hk.
    have Ewf : code_val wa = Some (Cpos (lpos lbl)) by rw /wa Ewa.
    have [q1 [Eq1 [Hd1 Hpl1]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl erefl.
    subst s1.
    have Hstep : step_rel c gd
        (at_pc (Cpos q1) (mkRegs (map SVal (inst_val ge u' :: ws) ++ r_sp R') wa (r_env R')
                                 (r_extra R') σ1))
        (Continue (entry wa wa ((inst_val ge u' :: ws) ++ [])
                         (frame (Cpos (lpos lr)) (r_env R) (r_extra R) ++ r_sp R) σ1)).
      rw /entry Ewf app_nil_r /at_pc /= Nat.sub_0_r Hlw.
      exact: SR_apply Hd1 Ewf.
    have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs0 Hs1) Hstep
      ltac:(by eapply Dyn.gdyn_safe; [exact: Hd1| |pend]).
    move: Hfm; rw /entry Ewf => Hfm.
    exact: Hend mk b lbl Eg Hb Hpc vs m V1 ws σ1 [] (Cpos (lpos lr)) (r_env R) (r_extra R) (r_sp R)
      Hargs Em HV1 Hf Hsi1 Hfm.
Qed.

(** A constant applied to a universe instance. *)
Lemma back_const_inst n ρ kn u :
  u <> [] -> (forall m, n = S m -> forall f vs, B_apply m f vs) ->
  (forall m, n = S m -> forall ρ t, B_eval m ρ t) -> B_eval n ρ (Lconst kn u).
Proof.
move=> Hu IHapp IHe Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm
  Henv Hsi Hnp _ Hsh Hfin.
have Hcl : isB md \/ u <> [] by destruct md; [right|left].
have [u' Hi] := inst_eval_total _ _ _ Hmd Hwf.
case Eg: (G kn) => [[mk b|kn'||nu mk b]|];
  try by exfalso; apply: Hnw; apply: w_const_inst_none => // [? ?|]; rw Eg.
  by eexists; apply: sl_const_accu_inst Hu Eg Hi.
case: (Nat.eq_dec nu #|u|) => Enu;
  last by exfalso; apply: Hnw; apply: w_const_inst_none => // [? ?|]; rw Eg; congruence.
subst nu.
have Hpos : 0 < #|u| by case: (u) Hu => [|? ?] /=; [done|lia].
have Hb := UB _ _ _ _ Eg; have [lbl [Ewa Hpc]] := (Hcs kn).2.2 _ _ _ Eg Hpos.
have Hmd' : mode_ok (Bound #|u|) [L.Vuinst u'].
  by exists u'; rw (inst_eval_length _ _ _ Hi).
have Hnwa : ~ wrong_apply sl (L.Vclos [] (S #|(decompose_Llam b).1|) (decompose_Llam b).2)
    [L.Vuinst u'].
  by move=> H; apply: Hnw; exact: w_const_inst Eg (poly_clos_ok G b) Hi H.
set wa := ge_const_val ge kn.
have Ewf : code_val wa = Some (Cpos (lpos lbl)) by rw /wa Ewa.
have Hend : forall m σ1 extras ra e x rest, n = S m -> store_invW W1 σ1 ->
    fin m (entry wa wa ([inst_val ge u'] ++ extras) (frame ra e x ++ rest) σ1) ->
    exists v, eval_sl sl ρ (Lconst kn u) v.
{ move=> m σ1 extras ra e x rest Em Hsi1.
  rw /entry Ewf => Hfm.
  have [v Hv] := back_poly_apply m _ _ _ lbl u' [] W1 [inst_val ge u'] wa extras ra e x rest wa σ1
    (IHe m Em) (IHapp m Em) Hpc Hmd' HW
    (or_intror (conj erefl (conj erefl (ex_intro _ u' (ex_intro _ [] (ex_intro _ []
      (conj erefl (conj erefl (Forall2_nil _))))))))) Hsi1 Hnwa Hfm.
  exists v; apply: (sl_const_inst _ _ _ _ _ _ _ _ Hu Eg Hi).
  exact: poly_inst_ok_sl _ _ _ _ _ _ (poly_clos_ok G b) Hv. }
case: u Hu Hi Hwf Hc Eg Hpos Hb Hpc Hmd' Hnw Hnwa Hend Hcl => [//|l u] _ Hi Hwf Hc Eg Hpos Hb Hpc Hmd' Hnw
  Hnwa Hend Hcl.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /compile_constant => Hc.
apply bind_inv in Hc as [[] [st2 [E2 Hc]]].
have [_ Hok2] := mono_set_max_stack_size _ _ _ _ E2 Hok1.
move: Hc; rw /comp_app /=.
case Etc: (is_tailcall cont) => [k|] Hc.
all: apply bind_inv in Hc as [cf [st3 [Ec Ea]]]; case: Ec => Ecf Est; subst cf st3.
all: have [s1 [Hs1 Hm1]] := const_inst_prefix (off:=off) ge c gd lpos ak sl _ _ _ _ _ _ _ _ _ _ _ _ _ _
  Hmd Hcl Henv.2.2.2.2 Hok2 Ea Hpre Hi Hm.
- (* tail call: APPTERM *)
  have [extras [ra [e [x [rest [L [E1' [E2' E3']]]]]]]] := Hsh _ (is_tailcall_ret _ _ Etc).
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl ltac:(by apply/Nat.leb_le; lia).
  subst s1.
  have Hstep : step_rel c gd
      (at_pc (Cpos q) (mkRegs (map SVal [inst_val ge u'] ++ r_sp R) wa (r_env R) (r_extra R)
                              (r_store R)))
      (Continue (entry wa wa ([inst_val ge u'] ++ extras) (frame ra e x ++ rest) (r_store R))).
  { have -> : entry wa wa ([inst_val ge u'] ++ extras) (frame ra e x ++ rest) (r_store R) =
              mkState (Cpos (lpos lbl)) (map SVal [inst_val ge u'] ++ map SVal extras ++
                frame ra e x ++ rest) wa wa (r_extra R + 0) (r_store R).
      by rw /entry Ewf map_app -app_assoc length_app E3' /=; congr mkState; lia.
    have Hp : pop_vals 1 (map SVal [inst_val ge u'] ++ r_sp R) = Some ([inst_val ge u'], r_sp R)
      by [].
    rw /at_pc /=; apply: SR_appterm Hd _ Hp _ _.
    + lia.
    + rw E1' (_ : k + 1 - 1 = k); first lia.
      rw (drop_app lpos ak sl); first lia.
      by rw -E2' skipn_all.
    + by rw Ewf. }
  have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin Hs1 Hstep
    ltac:(by eapply Dyn.gdyn_safe; [exact: Hd| |pend]).
  exact: Hend m _ extras ra e x rest Em Hsi Hfm.
- (* APPLY1 *)
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl
    ltac:(by apply/andP; split; apply/Nat.leb_le; lia).
  subst s1.
  set p := (q + isize (emit_instr (Kshort_apply 1)))%Z in Hd Hpl.
  have Hstep : step_rel c gd
      (at_pc (Cpos q) (mkRegs (map SVal [inst_val ge u'] ++ r_sp R) wa (r_env R) (r_extra R)
                              (r_store R)))
      (Continue (entry wa wa ([inst_val ge u'] ++ []) (frame (Cpos p) (r_env R) (r_extra R) ++ r_sp R)
                       (r_store R))).
    rw /entry Ewf app_nil_r /at_pc.
    by apply: SR_apply_short Hd _ Ewf; exact: (pop_vals_map [inst_val ge u'] _).
  have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin Hs1 Hstep
    ltac:(by eapply Dyn.gdyn_safe; [exact: Hd| |pend]).
  exact: Hend m _ [] (Cpos p) (r_env R) (r_extra R) (r_sp R) Em Hsi Hfm.
Qed.

(** The array cases of [back_eval]. *)
Lemma back_parray n ρ args def :
  Forall (fun t => forall ρ, B_eval n ρ t) args -> (forall ρ, B_eval n ρ def) ->
  B_eval n ρ (Lparray args def).
Proof using Hcs UB GG.
move=> IHargs IHdef Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi
  Hnp Htr Hsh Hfin.
have Hnd : ~ wrong sl ρ def by move=> H; apply: Hnw; apply: w_parray_def.
have Hna : ~ wrong_args sl ρ args by move=> H; apply: Hnw; apply: w_parray_args.
move: Hwf => /= /andP [Hwa Hwd].
rw /= in Hc; case Eav: (as_value args) Hc => [cs|] Hc.
- (* constant elements: they evaluate, and the default is compiled first *)
  have [vs Hvs] : exists vs, eval_args_sl sl ρ args vs.
    clear -Eav; elim: args cs Eav => [|a args IH] cs /=; first by exists []; constructor.
    case Ea: (match a with Lint t => Some (SCint t) | Luint i => Some (SCuint i)
      | Lval c => Some c | _ => None end) => [c0|] //.
    case Er: (as_value args) => [cs'|] // _.
    have [vs Hvs] := IH _ Er.
    have [v Hv] : exists v, eval_sl sl ρ a v.
      by case: a Ea => //= [t|c1|i] _; eexists; [apply: sl_int|apply: sl_val|apply: sl_uint].
    by exists (v :: vs); constructor.
  apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
  apply bind_inv in Hc as [lbl [st2 [E2 Hc]]].
  apply bind_inv in Hc as [[] [st3 [E3 Hc]]].
  apply bind_inv in Hc as [[] [st4 [E4 Hc]]].
  apply bind_inv in Hc as [c1 [st5 [E5 Hc]]].
  have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
  have [_ Hok2] := mono_new_label _ _ _ E2 Hok1.
  have [_ Hok3] := mono_set_max_stack_size _ _ _ _ E3 Hok2.
  have [_ Hok4] := mono_set_max_stack_size _ _ _ _ E4 Hok3.
  move: E5; rw /compile_structured_constant => E5.
  apply bind_inv in E5 as [[] [st6 [E6 E7]]]; case: E7 => Ec1 Est5; subst c1 st5.
  have [_ Hok5] := mono_set_max_stack_size _ _ _ _ E6 Hok4.
  have [vd Hd] := IHdef ρ Hnd W1 md r sz _ code st6 st' FV tt s R HW Hmd Hwd Hc Hok5 Hpre Hfuns Hcenv Hm
    Henv Hsi ltac:(exact: npops0) (tail_ret_none (Kpush :: _) sz erefl) (shape_none (Kpush :: _) R erefl)
    Hfin.
  by eexists; apply: sl_parray Hvs Hd.
- (* the default, then the elements as in [back_makeblock_gen] *)
  apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
  apply bind_inv in Hc as [[] [st2 [E2 Hc]]].
  apply bind_inv in Hc as [[] [st3 [E3 Hc]]].
  apply bind_inv in Hc as [c1 [st4 [E4 Hc]]].
  have Hne : args <> [] by move=> E; rw E in Eav.
  move: E4; rw (_ : (#|args| =? 0) = false); first by apply/Nat.eqb_neq => /length_zero_iff_nil.
  rw comp_args_loop => E4.
  have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
  have [_ Hok2] := mono_set_max_stack_size _ _ _ _ E2 Hok1.
  have [_ Hok3] := mono_set_max_stack_size _ _ _ _ E3 Hok2.
  have [Hle4 Hok4] := mono_args_loop (compile_lam (gmode md) r) _ 0 args _
    (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ E4 Hok3.
  have [Hle5 _] := compile_lam_mono _ _ _ _ _ _ _ _ Hc Hok4.
  have [vd Hd] := IHdef ρ Hnd W1 md r sz _ code st4 st' FV tt s R HW Hmd Hwd Hc Hok4 Hpre Hfuns Hcenv Hm
    Henv Hsi ltac:(exact: npops0) (tail_ret_none (Kpush :: _) sz erefl) (shape_none (Kpush :: _) R erefl)
    Hfin.
  have := (proj1 sim) _ _ _ Hd W1 HW md r sz _ code st4 st' FV tt s R Hmd Hwd Hc Hok4 Hpre
    Hfuns Hcenv Hm Henv Hsi ltac:(exact: npops0) (tail_ret_none (Kpush :: _) sz erefl).
  rw /PostW /= => -[W2 [w [s1 [HW2 [Hs1 [Hvw [Hsi1 Hm1]]]]]]].
  have [s2 [Hs2 Hm2]] := advance ge c gd lpos _ _ _ _ _ Hm1 erefl erefl.
  set R2 := set_sp _ _ in Hm2.
  have Henv2 : env_relW W2 ρ r (sz + 1) FV R2.
    by apply: (env_rel_push W2 _ _ _ _ R R2 [SVal w] _ Hcenv erefl erefl (le_n _)
                (env_mono _ _ _ _ _ _ _ HW2 Henv)).
  have Ed : S sz + (#|args| - 1) - (0 + #|args| - 1) = sz + 1 by lia.
  have [vs Hvs] := back_args_of _ _ IHargs ρ Hna W2 md r _ 0 _ c1 st3 st4 FV (tt + 1) s2 R2
    (wle_trans _ _ _ HW HW2) Hmd Hwa Hne E4 Hok3 (prefix_le _ _ _ Hle5 Hpre) (funs_le _ _ Hle5 Hfuns)
    ltac:(lia) ltac:(rw Ed; exact: (cenv_ok_push r sz tt 1 Hcenv)) Hm2 ltac:(by rw Ed) Hsi1
    erefl isT (fin_star _ _ _ _ _ Hfin (Dyn.gstar_trans _ _ _ _ _ Hs1 Hs2)).
  by eexists; apply: sl_parray Hvs Hd.
Qed.

Lemma back_camlprim n ρ kn u op args :
  (forall m, n = S m -> forall f vs, B_apply m f vs) ->
  (forall m, n = S m -> forall ρ t, B_eval m ρ t) ->
  Forall (fun t => forall ρ, B_eval n ρ t) args -> B_eval n ρ (Lcamlprim kn u op args).
Proof using Hcs UB GG.
move=> _ He IHargs Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi
  Hnp Htr Hsh Hfin.
case: args IHargs Hnw Hwf Hc => [|p args] IHargs Hnw Hwf Hc; first by case: Hnw; apply: w_camlprim_nil.
move: Hwf => /= /andP [/andP [/Nat.eqb_eq Hn /andP [Hwp Hwa]] Hwu].
move/Forall_cons_iff: IHargs => [_ IHas].
have Hna : ~ wrong_args sl ρ args by move=> H; apply: Hnw; apply: w_camlprim_args.
rw /= in Hc.
apply bind_inv in Hc as [[] [st0 [E0 Hc]]].
apply bind_inv in Hc as [[jump cont1] [st1 [E1 Hc]]].
apply bind_inv in Hc as [lbl [st2 [E2 Hc]]].
apply bind_inv in Hc as [cg [st3 [E3 Hc]]].
apply bind_inv in Hc as [cp [st4 [E4 Hc]]].
apply bind_inv in Hc as [[] [st5 [E5 Hc]]].
have [L0 Hok0] := mono_set_max_stack_size _ _ _ _ E0 Hok.
have [L1 Hok1] := mono_make_branch _ _ _ _ E1 Hok0.
have [L2 Hok2] := mono_new_label _ _ _ E2 Hok1.
have [L3 Hok3] : st_le st2 st3 /\ fv_ok st3.
{ move: E3; rw /compile_get_global; case: (u) => [|l0 u0] E3.
  - apply bind_inv in E3 as [[] [st6 [E6 E7]]]; case: E7 => _ <-.
    exact: mono_set_max_stack_size _ _ _ _ E6 Hok2.
  - exact: mono_compile_constant _ _ _ _ [] _ _ (fun _ H => match H with end) _ _ _ E3 Hok2. }
have [L4 Hok4] := compile_lam_mono _ _ _ _ _ _ _ _ E4 Hok3.
have [L5 Hok5] := mono_push_fun _ _ _ _ E5 Hok4.
have Hne : args <> [] by move=> E; move: Hn; rw E; case: (op).
cbv beta in Hc; rw comp_args_loop in Hc.
have [L6 _] := mono_args_loop (compile_lam (gmode md) r) _ 0 args _
  (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ Hc Hok5.
(* the arguments evaluate *)
have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
have [vs Hvs] := back_args_of _ _ IHas ρ Hna W1 md r _ 0 _ code st5 st' FV tt s R HW Hmd Hwa Hne Hc Hok5
  Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl isT Hfin.
have Hvs_ok := ok_of_args_sl _ _ _ Hvs.
case Ex: (existsb L.is_closure_val (firstn (L.arr_ntested op) vs)).
2: { case Ev: (ArrOps.arr_eval L.val_int L.val_arr op vs) => [res|].
     - by eexists; apply: sl_camlprim Hvs _ Ev; rw Ex.
     - by case: Hnw; apply: w_camlprim_stuck Hvs_ok _ Ev; rw Ex. }
(* a tested argument is closure-like: the fallback code *)
have Hu : u <> [] by move=> Eu; apply: Hnw; apply: w_camlprim_const Hvs_ok Ex (or_introl Eu).
have Hg : G kn = Some BCconstant.
  by case Eg: (G kn) => [[]|]; try (exfalso; apply: Hnw;
    apply: w_camlprim_const Hvs_ok Ex (or_intror _); rw Eg; discriminate).
have Hall : Forall (fun v => (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) /\ ~ slot sl v)
    (firstn (L.arr_ntested op) vs).
{ apply/Forall_forall => v Hin; split.
  - move=> ρ' defs i Ev; apply: Hnw; apply: w_camlprim_fix Hvs_ok _.
    by apply/Exists_exists; exists v; split => //; exists ρ', defs, i.
  - move=> Hs; apply: Hnw; apply: w_camlprim_slot Hvs_ok _.
    by apply/Exists_exists; exists v. }
have [u' Hi] := inst_eval_total _ _ u Hmd Hwu.
have Hlen := eval_args_sl_length _ _ _ Hvs.
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf [Hsi1 Hm1]]]]]]]] := (proj1 (proj2 sim)) _ _ _ Hvs W1 HW md r _ 0 _
  code st5 st' FV tt s R Hmd Hwa Hne Hc Hok5 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi
  erefl isT.
rw /= in Hm1.
move: (st_store s1) Hsi1 Hm1 => σ1 Hsi1 Hm1.
have [q [Es1 Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm1 erefl.
subst s1.
move: Hpl => /placed_app [Hpl1 Hpl2].
have [id [Hid Hd]] := decode_camlcall ge c gd lpos _ _ q Hpl1.
have Hk : #|ws| = PrimArray.camlcall_nargs (PrimArray.camlcall_of_arr_op op) - 1.
  by rw PrimArray.camlcall_nargs_op -Hn Hlen (Forall2_length Hf) /=; lia.
have Hya : existsb is_accu
    (firstn (PrimArray.camlcall_ntested (PrimArray.camlcall_of_arr_op op)) (w :: ws)) = true.
  rw (_ : PrimArray.camlcall_ntested _ = L.arr_ntested op); first by case: (op).
  exact: existsb_closure_is_accu Hf Ex Hall.
have Hin : In (Klabel lbl :: Kpush :: cp) (cs_funs st').
  have [_ [[fs Efs] _]] := L6; rw Efs; apply/in_or_app; right.
  by move: E5; rw /push_fun => -[<-]; left.
have [q0 Hpl0] := Funs_In ge c gd lpos _ _ Hfuns Hin.
move: Hpl0; rw emit_code_step /= => -[Hq0 Hpl0].
set Rj := mkRegs (map SVal ws ++ r_sp R) w (r_env R) (r_extra R) σ1.
have Hstep : step_rel c gd (at_pc (Cpos q) Rj) (Continue (at_pc (Cpos q0) Rj)).
  rw /at_pc /= -Hq0; eapply SR_camlcall_accu; [exact: Hd|rw -Hk; exact: pop_vals_map|exact: Hya].
have Hgd : Dyn.gdyn off c (at_pc (Cpos q) Rj).
  (eapply Dyn.gdyn_at; [exact: Hd| |pend]) => ys sp' /=.
  rw -Hk pop_vals_map => -[<- _].
  apply: ccall_tst_firstn Hf _.
  by rw (_ : PrimArray.camlcall_ntested _ = L.arr_ntested op); first by case: (op).
have [m [Em Hfm]] := fin_plus _ _ _ _ _ _ Hfin Hs1 Hstep Hgd.
(* the type parameter evaluates, after the jump *)
have [s2 [Hs2 Hm2]] := advance ge c gd lpos _ _ _ _ _ (code_at _ _ Rj Hpl0 ltac:(pend)) erefl erefl.
set R2 := set_sp _ _ in Hm2.
have Hnw' : S #|ws| = ArrOps.arr_nargs op by rw -Hn Hlen (Forall2_length Hf).
have Henv2 : env_relW V1 ρ r (sz + ArrOps.arr_nargs op) FV R2.
  rw -Hnw' (_ : S #|ws| = #|map SVal (w :: ws)|); first by rw /= length_map.
  apply: (env_rel_push V1 _ _ _ _ R R2 _ _ Hcenv _ erefl (le_n _)
            (env_mono _ _ _ _ _ _ _ HV1 Henv)).
  done.
have L46 := st_le_trans _ _ _ L5 L6.
have [vp Hp] := He m Em ρ p (fun H => Hnw (w_camlprim_param _ _ _ _ _ _ _ Hvs_ok Ex H))
  V1 md r _ _ cp st3 st4 FV (tt + ArrOps.arr_nargs op) s2 R2 (wle_trans _ _ _ HW HV1) Hmd
  Hwp E4 Hok3 (prefix_le _ _ _ L46 Hpre) (funs_le _ _ L46 Hfuns) (cenv_ok_push _ _ _ _ Hcenv) Hm2
  Henv2 Hsi1 ltac:(exact: npops0) (tail_ret_none (Kpush :: _) _ erefl) (shape_none (Kpush :: _) R2 erefl)
  (fin_star _ _ _ _ _ Hfm Hs2).
by eexists; apply: sl_camlprim_accu Hp Hvs Ex Hall Hu Hg Hi.
Qed.

Lemma back_eval n :
  (forall m, n = S m -> forall f vs, B_apply m f vs) ->
  (forall m, n = S m -> forall ρ t, B_eval m ρ t) -> (forall v, B_force n v) ->
  forall t ρ, B_eval n ρ t.
Proof.
move=> Hb He Hfo.
elim/lambda_ind_decompose => [k|ids b _|f args IHf IHargs|tag|tag args IHargs
  |ci pt sc brs _ IHsc IHc IHb|s0|ind uI|d cd IHd IHcd|na d b IHd IHb|sc|init defs _|p cx IHcx
  |init defs _|kn uC|ui|kn op args IHargs|args def IHargs IHdef|kn u op args IHargs] ρ.
- move=> Hnw W1 md r sz cont code st st' FV tt s R _ Hmd /wf_rel_lt Hk *.
  have [v Hv] : exists v, nth_error ρ k = Some v.
    by case E: (nth_error ρ k) => [v|]; [exists v|move/nth_error_None: E; lia].
  by exists v; apply: sl_rel.
- by move=> *; eexists; apply: sl_lam.
- case Eh: (const_head f) => [[kn u]|].
    exact: back_app_const n ρ f args kn u Eh Hb He (back_args_of _ _ IHargs ρ).
  exact: back_app n ρ f args Eh Hb (IHf ρ) (back_args_of _ _ IHargs ρ).
- by move=> *; eexists; apply: sl_int.
- move=> Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi _ _ _
    Hfin.
  move: Hwf => /andP [/andP [_ /Nat.ltb_lt Hn] Hwa].
  have [vs Hvs] := back_makeblock_gen n ρ tag args W1 r sz cont code st st' FV tt s R
    (back_args_of _ _ IHargs ρ) (fun H => Hnw (w_makeblock _ _ _ H)) HW Hn Hmd Hwa Hc Hok Hpre
    Hfuns Hcenv Hm Henv Hsi Hfin.
  by eexists; apply: sl_makeblock Hvs.
- apply: (back_case _ _ _ _ _ _ Hfo IHsc).
  + move=> t b Hb'; move: IHc => /Forall_forall; apply; exact: nth_error_In Hb'.
  + by move=> t ids b Hb'; move: IHb => /Forall_forall /(_ _ (nth_error_In _ _ Hb')).
- move=> _ W1 md r sz cont code st st' FV tt s R _ Hmd Hs *.
  case Hs0: (Universes.closedu_sort 0 s0).
    by eexists; apply: sl_sort; apply: L.closedu_is_closed_sort.
  destruct md as [|nu]; first by eexists; apply: sl_sort; rw Hmd.
  by case: Hmd => ι [Ei _]; eexists; apply: sl_sort_inst Ei Hs0.
- move=> _ W1 md r sz cont code st st' FV tt s R _ Hmd Hu *.
  destruct uI as [|l u]; first by eexists; apply: sl_inductive.
  have [u' Hi] := inst_eval_total _ _ (l :: u) Hmd Hu.
  by eexists; apply: sl_inductive_inst Hi.
- (* a product: the code of a block of the domain and the codomain *)
  move=> Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi _ _ _
    Hfin.
  move: Hwf => /= /andP [Hwd Hwc].
  rw compile_lam_prod in Hc.
  have Hnargs : ~ wrong_args sl ρ [d; cd].
    move=> H; inversion H as [? ? ? Hd'|? ? ? Ht]; subst; first exact: Hnw (w_prod_dom _ _ _ Hd').
    inversion Ht as [? ? ? Hc'|? ? ? Ht']; subst; first exact: Hnw (w_prod_codom _ _ _ Hc').
    by inversion Ht'.
  have [vs Hvs] := back_makeblock_gen n ρ 0 [d; cd] W1 r sz cont code st st' FV tt s R
    (back_args_of _ _ (Forall_cons _ IHd (Forall_cons _ IHcd (Forall_nil _))) ρ) Hnargs HW
    ltac:(rw /=; lia) Hmd
    ltac:(by rw /= Hwd Hwc) Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hfin.
  inversion Hvs as [|? ? ? vd ? Hd' Hvs']; subst.
  inversion Hvs' as [|? ? ? vc ? Hc' Hvs'']; subst.
  inversion Hvs''; subst.
  by eexists; apply: sl_prod Hd' Hc'.
- exact: back_let.
- by move=> *; eexists; apply: sl_val.
- (* a block of fixpoints: CLOSUREREC *)
  by move=> *; eexists; apply: sl_fix.
- exact: back_proj.
- (* a block of cofixpoints: CLOSURECOFIX *)
  by move=> *; eexists; apply: sl_cofix.
- (* a constant: its global data slot (GETGLOBAL); a defined constant
     evaluates by the linking hypothesis *)
  case: uC => [|l u]; last first.
    by apply: back_const_inst Hb He.
  move=> Hnw W1 md r sz cont code st st' FV tt s R _ Hmd _ *.
  case Eg: (G kn) => [[m b|kn'||nu m b]|].
  + have [v [Hv _]] := (Hcs kn).1 _ _ Eg.
    by exists v; apply: sl_const Eg Hv.
  + by exfalso; apply: Hnw; apply: w_const => [m b|]; rw Eg.
  + by eexists; apply: sl_const_accu.
  + by exfalso; apply: Hnw; apply: w_const => [m' b'|]; rw Eg.
  + by exfalso; apply: Hnw; apply: w_const => [m b|]; rw Eg.
- (* an integer literal *)
  by move=> *; eexists; apply: sl_uint.
- (* an operation on primitive integers: the arguments evaluate as in
     [back_makeblock_gen] ([comp_args]); then either all are integers
     ([sl_prim]), or some is not an immediate ([sl_prim_accu], or
     [w_prim_const] when the constant is not a [BCconstant]) *)
  move=> Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi _ _ _
    Hfin.
  move: Hwf => /= /andP [/Nat.eqb_eq Hlen Hwa].
  have Hnargs : ~ wrong_args sl ρ args by move=> H; apply: Hnw; apply: w_prim_args.
  have {}Hc : bind (set_max_stack_size sz) (fun _ =>
      comp_args (fun a sz cont => compile_lam (gmode md) r a sz cont) args sz (Kprim op kn :: cont)) st =
      (code, st') by [].
  apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
  have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
  move: Hc; rw comp_args_loop => Hc.
  have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
  have [vs Hvs] := back_args_of _ _ IHargs ρ Hnargs W1 md r _ 0 _ code st1 st' FV tt s R HW Hmd Hwa
    ltac:(move=> E; have := prim_arity_pos op; rw -Hlen E /=; lia) Hc Hok1 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm
    ltac:(by rw Ed) Hsi erefl erefl Hfin.
  have Hvs_ok := ok_of_args_sl _ _ _ Hvs.
  case Hi: (forallb L.is_imm vs).
  + have [xs Exs] := imm_ints _ Hi; subst vs.
    have [r0 Hr] : exists r0, prim_op_eval op xs = Some r0.
      by apply: prim_op_eval_total; rw -Hlen (eval_args_sl_length _ _ _ Hvs) length_map.
    by eexists; apply: sl_prim Hvs Hr.
  + have Hni : ~~ forallb L.is_imm vs by rw Hi.
    case Eg: (G kn) => [[m b|kn'||nu m b]|];
      try by exfalso; apply: Hnw; apply: (w_prim_const _ _ _ _ _ _ _ Hvs_ok Hni); rw Eg; discriminate.
    by eexists; apply: sl_prim_accu Hvs Hni Eg.
- exact: back_parray.
- exact: back_camlprim.
Qed.

Lemma back_level n :
  (forall m, n = S m ->
     (forall ρ t, B_eval m ρ t) /\ (forall f vs, B_apply m f vs) /\ (forall v, B_force m v)) ->
  (forall ρ t, B_eval n ρ t) /\ (forall ρ ls, B_args n ρ ls) /\ (forall f vs, B_apply n f vs) /\
  (forall v, B_force n v).
Proof.
move=> IH.
have Hb : forall m, n = S m -> forall f vs, B_apply m f vs by move=> m /IH [_ []].
have Hfo : forall v, B_force n v.
  by apply: back_force => m /IH [H1 [_ H3]].
have Hbe : forall m, n = S m -> forall ρ t, B_eval m ρ t by move=> m /IH [].
have He := back_eval n Hb Hbe Hfo.
have He' : forall ρ t, B_eval n ρ t by move=> ρ t; apply: He.
split => //; split; last by split => //; exact: back_apply Hb He'.
by move=> ρ ls; apply: back_args_of; apply/Forall_forall => t _ ρ'; apply: He.
Qed.

(** The converse simulation, with forcing: from a state matching the code
    of [t] whose run stops, [t] evaluates without inspecting a slot,
    unless its evaluation goes wrong. *)
Theorem back_sl_all n :
  (forall ρ t, B_eval n ρ t) /\ (forall ρ ls, B_args n ρ ls) /\ (forall f vs, B_apply n f vs) /\
  (forall v, B_force n v).
Proof.
elim: n => [|n IH]; apply: back_level => // m [<-].
by case: IH => H1 [_ [H3 H4]].
Qed.

Theorem back_sl n :
  (forall ρ t, B_eval n ρ t) /\ (forall ρ ls, B_args n ρ ls) /\ (forall f vs, B_apply n f vs).
Proof. by have [? [? [? _]]] := back_sl_all n. Qed.

End Back.

(** ** Without slots *)

Section Back0.
Context {off : nat}.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak noslot G W).

#[local] Abbreviation eval_ok := (eval_ok G).
#[local] Abbreviation eval_args_ok := (eval_args_ok G).
#[local] Abbreviation apply_ok := (apply_ok G).
#[local] Abbreviation wrong := (wrong G).
#[local] Abbreviation wrong_args := (wrong_args G).
#[local] Abbreviation wrong_apply := (wrong_apply G).

#[local] Abbreviation Placed := (Placed ge c gd lpos).
#[local] Abbreviation Funs := (Funs ge c gd lpos).
#[local] Abbreviation matchk := (matchk (off:=off) ge c gd lpos).
#[local] Abbreviation fin := (fin c gd).
#[local] Abbreviation norm := (norm c gd).
#[local] Abbreviation vrelW := (vrelW ge c gd lpos ak noslot).
#[local] Abbreviation env_relW := (env_relW (off:=off) ge c gd lpos ak noslot).
#[local] Abbreviation store_invW := (store_invW ge c gd lpos ak noslot G).
#[local] Abbreviation gmode := (gmode ge).

(** The motives of [back_sl] for [noslot], concluding [eval_ok]. *)
Definition B_eval_ok (n : nat) (ρ : L.env) (t : lambda) : Prop :=
  ~ wrong noslot ρ t ->
  forall W1 md r sz cont code st st' FV tt s R, wle W W1 -> mode_ok md ρ ->
    wf_lamM md #|ρ| t -> compile_lam (gmode md) r t sz cont st = (code, st') -> fv_ok st ->
    is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
    cenv_ok r sz tt -> matchk code s R -> env_relW W1 ρ r sz FV R -> store_invW W1 (r_store R) -> npops cont <= sz ->
    (forall k, tail_ret cont = Some k -> k = sz) -> shape_ok cont R ->
    fin n s -> exists v, eval_ok ρ t v.

Definition B_args_ok (n : nat) (ρ : L.env) (ls : list lambda) : Prop :=
  ~ wrong_args noslot ρ ls ->
  forall W1 md r base i c0 code st st' FV tt s R, wle W W1 -> mode_ok md ρ ->
    forallb (wf_lamM md #|ρ|) ls -> ls <> [] ->
    args_loop (compile_lam (gmode md) r) base i ls c0 st = (code, st') -> fv_ok st ->
    is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
    i + #|ls| - 1 <= base ->
    cenv_ok r (base - (i + #|ls| - 1)) tt -> matchk code s R ->
    env_relW W1 ρ r (base - (i + #|ls| - 1)) FV R -> store_invW W1 (r_store R) ->
    ret_drop (if i =? 0 then c0 else Kpush :: c0) = None -> ~~ pop_head c0 ->
    fin n s -> exists vs, eval_args_ok ρ ls vs.

Definition B_apply_ok (n : nat) (f : L.value) (vs : list L.value) : Prop :=
  ~ wrong_apply noslot f vs -> vs <> [] ->
  forall W1 wf ws extras ra e x rest a σ s, wle W W1 ->
    vrelW W1 f wf -> Forall2 (vrelW W1) vs ws -> store_invW W1 σ ->
    norm (entry a wf (ws ++ extras) (frame ra e x ++ rest) σ) s ->
    fin n s -> exists v, apply_ok f vs v.

(** The converse simulation for [eval_ok], with no slot. *)
Theorem back n :
  (forall ρ t, B_eval_ok n ρ t) /\ (forall ρ ls, B_args_ok n ρ ls) /\
  (forall f vs, B_apply_ok n f vs).
Proof.
have [H1 [H2 H3]] := back_sl (off:=off) ge c gd lpos ak noslot G W Hcs n.
split; [|split].
- move=> ρ t Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp
    Htr Hsh Hfin.
  have [v Hv] := H1 ρ t Hnw W1 md r sz cont code st st' FV tt s R HW Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm
    Henv Hsi Hnp Htr Hsh Hfin.
  by exists v; apply: ok_of_sl Hv.
- move=> ρ ls Hnw W1 md r base i c0 code st st' FV tt s R HW Hmd Hwf Hne Hl Hok Hpre Hfuns Hle Hcenv Hm
    Henv Hsi Hrd Hpc Hfin.
  have [vs Hvs] := H2 ρ ls Hnw W1 md r base i c0 code st st' FV tt s R HW Hmd Hwf Hne Hl Hok Hpre Hfuns
    Hle Hcenv Hm Henv Hsi Hrd Hpc Hfin.
  by exists vs; apply: ok_of_args_sl Hvs.
- move=> f vs Hnw Hne W1 wf ws extras ra e x rest a σ s HW Hvf Hf Hsi Hn Hfin.
  have [v Hv] := H3 f vs Hnw Hne W1 wf ws extras ra e x rest a σ s HW (or_introl Hvf) Hf Hsi Hn
    Hfin.
  by exists v; apply: (proj2 (proj2 (eval_sl_ok G noslot))) Hv.
Qed.

End Back0.

(** ** The whole program *)

Section Program.
Variables (ge : glob_env) (lam : lambda) (ak : nat -> nat).
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.

(** If the machine started on the compiled program (as in
    [compile_program_correct_ext]: in a code and global data extending
    the program's) reaches a state where it cannot continue, and the
    evaluation of the term does not go wrong, then the term evaluates. *)
Theorem compile_program_terminates_ext ρ sp a envv x s' (c : Machine.code) gd lpos W σ :
  wf_lam #|ρ| lam -> ~ wrong G noslot ρ lam -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  is_prefix (pg_code P) c -> clit c = pg_lit P -> is_prefix (pg_globals P) gd ->
  (forall l, In l (prog_labels ge lam) -> lpos l = prog_lpos ge lam l) ->
  const_slotsW ge c gd lpos ak noslot G W ->
  store_invW ge c gd lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge c gd lpos ak noslot W v0 w0) ->
  star c gd (mkState (Cpos 0) sp a envv x σ) s' ->
  final c gd s' ->
  exists v, eval_ok G ρ lam v.
Proof.
move=> Hwf Hnw Hρ.
have Hpl := program_placed_ext ge lam ak _ _ _ c gd lpos Hwf.
rw /compile_program.
case Em: to_memory Hpl => [code relocs] Hpl /= Hc Hcl Hg Hl Hcs Hσ HFV Hs Hf.
have [n Hfin] := fin_of_star _ _ _ _ Hs Hf.
have {}Hpl := Hpl _ _ erefl (prefix_app_l _ _ _ Hc) Hcl Hg Hl.
move: Hpl HFV; rw /term_items /compile.
case Ecl: (compile_lam ge empty_comp_env lam 0 [Kstop] init_cstate) => [code0 st] /=.
move=> /placed_app [Hp0 Hpf] HFV.
have Hfuns : Sim.Funs ge c gd lpos (cs_funs st) by exists (0 + isize (emit_code (ensure_stack_capacity (cs_max st) code0)))%Z.
set R := mkRegs sp a envv x σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=x) ge c gd lpos _ _ _ R Hp0 (Nat.le_add_l _ _).
have Hscope := compile_lam_scope ge empty_comp_env lam 0 [Kstop] init_cstate code0 st #|ρ| ge_global_eq Hwf Ecl
  ltac:(by []).
have Henv : env_relW (off:=x) ge c gd lpos ak noslot W ρ empty_comp_env 0 (List.rev (fv_rev (cs_fv st))) R.
  split; first by rw /=; lia.
  split; first by move=> i /= Hi; lia.
  split; first by rw /rec_relW /= => j Hj; lia.
  split.
    move=> q j Hq; split; last exact: HFV.
    have Hin : In (FVrel j) (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
    by move: Hscope => /Forall_forall /(_ _ Hin) /=; lia.
  split => // q Hq.
  have Hin : In FVuniv (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
  by move: Hscope => /Forall_forall /(_ _ Hin).
exact: (proj1 (back ge c gd lpos ak G W Hcs n)) ρ lam Hnw W Global
  empty_comp_env 0 [Kstop] code0 init_cstate st _ 0 s1 R (wle_refl _) Hρ Hwf Ecl erefl
  ltac:(by exists []; rw rev_eq app_nil_r) Hfuns
  ltac:(by split => // i pos; rw nth_error_nil) Hm1 Henv Hσ (le_n 0)
  (tail_ret_none [Kstop] 0 erefl) (shape_none [Kstop] R erefl)
  (fin_star _ _ _ _ _ Hfin Hs1).
Qed.

(** The program alone. *)
Theorem compile_program_terminates ρ sp a envv x s' W σ :
  wf_lam #|ρ| lam -> ~ wrong G noslot ρ lam -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot W v0 w0) ->
  star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) s' ->
  final (pg_code P) (pg_globals P) s' ->
  exists v, eval_ok G ρ lam v.
Proof.
move=> Hwf Hnw Hρ P Hcs Hσ HFV Hs Hf.
exact: compile_program_terminates_ext ρ sp a envv x s' _ _ (prog_lpos ge lam) W σ Hwf Hnw Hρ
  (prefix_refl _) erefl (prefix_refl _) (fun _ _ => erefl) Hcs Hσ HFV Hs Hf.
Qed.

End Program.
