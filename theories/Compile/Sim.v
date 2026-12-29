(** * Correctness of the bytecode compiler: L1 -> L2 simulation

    Running the code [compile_lam] produces for a lambda term on the
    abstract machine (Machine.v) simulates its evaluation in L1 (Eval.v).
    The proof is forward, in the style of Leroy's ZINC/CompCert compiler
    proofs; the emission layer (SimEmit.v) handles the peephole optimiser.

    - Side conditions on terms ([wf_lam]): constant tags are immediate
      ([is_immed]), block tags are at least 1 (for a tag from 245 on,
      [tag - 245] is immediate), the tables of a SWITCH have fewer than
      2^24 constant entries (the constant branches; the branches of tag
      245 and more, in the nested switch), non-empty binders,
      applications and blocks, and scoping (including the return-type
      code of a match, whose free variables are free variables of the
      enclosing function).
    - Constructors with arguments of tag 245
      ([last_non_constant_constructor_tag]) and more: L1 keeps the tag
      ([L.Vblock t vs]); the VM nests the block ([Emit.block_val]: tag
      245, field 0 the integer [t - 245], then the fields). [vr_block]
      relates the two; [Lmakeblock] builds the nested block
      ([code_makeblock]), and a match reaches the branch through entry
      245 of its SWITCH and a nested SWITCH on field 0
      ([switch_block_run]).
    - The arity of a matched block must be the number of binders of its
      branch, and a projected block must have a tag below 245 (PROJ reads
      field [n] of the block: it does not skip the field 0 of a nested
      block; a record has one constructor, of tag 1): on well-typed
      terms both follow from typing; here [eval_ok] is [eval] with these
      conditions as extra premises (a deviation from the VM, which relies
      on typing here).
    - [vrel]: the value relation; [env_rel]: environments (stack variable
      [i] is [sp[sz - in_stack[i]]], free variable at table position [q] is
      environment field [2 + q]). Products are blocks of tag 0 in both
      layers; sorts and inductive types are accumulators whose atom holds
      the foreign name the compilation environment gives them
      ([ge_sort_key], [ge_ind_key]). The switch atom relates the
      return-type code [pt] and the branches to the code at [typlbl] and
      after the SWITCH ([switch_code]): the simulation never runs them, the
      re-entries of conversion do (Main/ReentrySwitch.v). For them,
      [P_eval] also requires that a continuation returning through
      [Kreturn k] has [k = sz] ([tail_ret]; asserted by vmbytegen.ml:727).
    - The code of [Lprod dom codom] is the code of
      [Lmakeblock 0 [dom; codom]] ([compile_lam_prod]); [Lsort] and [Lind]
      load a global constant (GETGLOBAL, or PUSHGETGLOBAL after a push).
    - Global constants: [eval_ok] and [eval_sl] read the table [G] of the
      compiled bodies of the constants, as [eval] (Eval.v). [Lconst kn]
      is GETGLOBAL (PUSHGETGLOBAL after a push) of the global data slot
      of [kn], [ge_const_val ge kn]; the linking hypothesis
      [const_slots] (a hypothesis of [sim_sl] and [sim]) says what the
      linker puts there: a value related by [vrel] to the L1 value of the
      body of a defined constant (determinism of [eval_ok],
      [eval_ok_det], makes it the value of [Lconst kn]), the accumulator
      of the atom [Aid (ConstKey kn)] ([ar_const]) for the others. The
      body of a constant is evaluated by [eval_ok] in [eval_sl]
      ([sl_const]): it is closed, so no slot occurs in its evaluation.
    - [Lval] loads its pre-built block from the global data; [Llet d b]
      runs [d], pushes its value and runs [b] with one more stack variable,
      whose continuation pops it ([add_pop], merged with the leading pops
      or the RETURN of the continuation).
    - Cofixpoints: [L.Vcofix ρ defs i args] is related to a reference
      [Vref l] to a cell of the machine's store ([vr_cofix]). What the
      cell [l] denotes is given by a world [W], ghost state that only
      grows; all the relations are indexed by it ([vrelW W], monotone:
      [vrelW_mono]), and the store invariant [store_invW W σ] says what
      each cell holds: arguments related to [args], and an atom that is
      either the closure of the body (not forced yet) or that closure
      and the memoised value, related to the L1 value of one unfolding
      ([cofix_unfold]). L1 does not memoise: when the machine reads a
      memoised value, L1 evaluates the body again, to the same value
      ([eval_ok_det]). The statements of the simulation ([P_evalW],
      [P_argsW], [P_applyW], and [P_forceW] for forcing) take a world
      and the invariant of the current store, and give a larger world
      and the invariant of the final store. Forcing happens at the
      SWITCH of a match and at PROJ ([force_point]): the body is called
      on the cell and its arguments, and its continuation ([cont_cofix])
      overwrites the atom of the cell with the result ([sim_force_cofix]).
      A cofixpoint applied to some arguments is a new cell ([sim_apply_cofix]);
      when the machine passes more arguments than L1 applies at once,
      ACCUMULATE allocates one cell for them all, and the intermediate
      L1 value is related to an immutable accumulator that is never
      built ([snapW]; [frelW] is [vrelW] or [snapW], the relation of a
      function about to be applied).
    - Fixpoints: the code of [Lfix init defs] pushes the free variables
      of the block (the table its types and bodies share) and runs
      CLOSUREREC ([fix_code]: each body, [b] under the abstraction [ids]
      ([decompose_Llam]; [ids = []] for a body with a let-in before its
      first lambda), is compiled in [comp_env_fix], behind its
      [add_grabrec] header: GRAB -1 when [ids = []]). [vrel] relates the
      function [i] of a block to the [Vinfix] pointer to it ([vr_fix]),
      its partial application to the closure GRABREC builds
      ([vr_fix_partial]), a body unfolded on too few arguments to the
      closure GRAB builds after GRABREC ([vr_fix_grab]), and a fixpoint
      stuck on an accumulator to the ATOM_FIX block of GRABREC ([ar_fix]).
      In a body, the functions of the block are reached by OFFSETCLOSURE
      from the environment, the last function of the block ([rec_rel] in
      [env_rel]); function entry is shared by closures and fixpoints
      ([body_at], [env_at], [call_body]).
    - Motives: [eval] forward, ending at the continuation ([matchk]) or, for
      continuations that return ([ret_drop]), at the state after RETURN;
      [apply] from a normalised entry state (after RESTART for a partial
      closure, ACCUMULATE for an accumulator). The post-condition [Post]
      runs the leading pops of the continuation (they may have been merged
      into the pop of an enclosing let). A window of the emitted code may
      fuse the end of the code of a subterm with the code that follows
      (e.g. the code of a let whose definition is a variable, its push and
      the first variable access of its body), with any number of pushes:
      PUSHACCMANY, with the upstream fix of its copy loop
      (rocq-prover/rocq PR #22931), is the effect of [size] times
      [PUSH; ACC first] for any [first].
    - Pending arguments: the arguments counted by [rocq_extra_args] lie on
      the stack below the [sz] words of the current function ([env_relW]),
      up to [off] of them ([Dyn.pending]). Every step of a run starts from
      a state with this property: [matchk] and [env_relW] carry it, and
      the tactic [pend] proves it. A function is entered with its
      arguments on the stack, so [P_applyW] has no such premise.
    - Runs: [star] is [Dyn.gstar] here, runs whose steps meet the dynamic
      conditions of the C handlers ([Dyn.dyn]: SWITCH on a value with
      fields or an integer, RESTART's environment shorter than its GRAB's
      operand, GRABREC's recursive argument a constructor or an
      accumulator, ...), which each step of the proof establishes from
      [vrel]; [vr_block] requires fields, as every L1 block built by the
      code has ([wf_lam], [wf_sconst]), and [fix_code] records the number
      of functions of a block as a word of the code. The coercion
      [gstar_star] lets the files using the simulation read its runs as
      [Machine.star]. *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From Corelib Require PrimInt63.
From Stdlib Require Uint63.
From VMC.Spec Require Import PrimOps.
From VMC.Spec Require ArrOps.
From VMC.Machine Require Import Opcodes Values Machine Dyn PrimInt.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
Import ListNotations.

Open Scope nat_scope.

Module L := VMC.Lambda.Eval.

(** ** Evaluation with matching block arities

    [eval] (Eval.v) with the extra premise [#|ids| = #|vs|] in the rule of
    a match on a block, and the extra premise that the tag is below
    [last_non_constant_constructor_tag] in the rule of a projection of a
    block. The VM relies on them (PUSHFIELDS pushes [#|ids|] fields; PROJ
    reads a field of a block that is not nested); on well-typed terms
    they are consequences of typing. As
    [eval], it is parameterised by the table [G] of the compiled bodies
    of the global constants. *)
Section EvalOk.
Context (G : ctable).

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
    eval_ok ρ (Lint tag) (L.Vint (L.tag_int tag))
| ok_makeblock ρ tag args vs :
    eval_args_ok ρ args vs ->
    eval_ok ρ (Lmakeblock tag args) (L.Vblock tag vs)
| ok_case_int ρ ci pt sc brs n b v :
    eval_ok ρ sc (L.Vint n) ->
    nth_error (constant_branches brs) (L.int_tag n) = Some b ->
    eval_ok ρ b v ->
    eval_ok ρ (Lcase ci pt sc brs) v
| ok_case_block ρ ci pt sc brs tag vs ids b v :
    eval_ok ρ sc (L.Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| ->
    eval_ok (List.rev vs ++ ρ) b v ->
    eval_ok ρ (Lcase ci pt sc brs) v
| ok_case_accu ρ ci pt sc brs a args :
    eval_ok ρ sc (L.Vaccu a args) ->
    eval_ok ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ pt brs) [])
| ok_sort ρ s :
    L.is_closed_sort (L.cur_inst ρ) s ->
    eval_ok ρ (Lsort s) (L.Vaccu (L.Asort s) [])
| ok_inductive ρ ind :
    eval_ok ρ (Lind ind []) (L.Vaccu (L.Aind ind) [])
| ok_prod ρ dom codom vd vc :
    eval_ok ρ dom vd -> eval_ok ρ codom vc ->
    eval_ok ρ (Lprod dom codom) (L.Vblock 0 [vd; vc])
| ok_let ρ na d b vd v :
    eval_ok ρ d vd -> eval_ok (vd :: ρ) b v ->
    eval_ok ρ (Llet na d b) v
| ok_val ρ c :
    eval_ok ρ (Lval c) (L.value_of_sconst c)
| ok_fix ρ init defs :
    eval_ok ρ (Lfix init defs) (L.Vfix ρ defs init [])
| ok_proj ρ p c tag vs v :
    eval_ok ρ c (L.Vblock tag vs) -> tag < last_non_constant_constructor_tag ->
    nth_error vs (proj_arg p) = Some v ->
    eval_ok ρ (Lproj p c) v
| ok_proj_accu ρ p c a args :
    eval_ok ρ c (L.Vaccu a args) ->
    eval_ok ρ (Lproj p c) (L.Vaccu (L.Aproj (proj_arg p) (L.Vaccu a args)) [])
| ok_const ρ kn mask b v :
    G kn = Some (BCdefined mask b) -> eval_ok [] b v ->
    eval_ok ρ (Lconst kn []) v
| ok_const_accu ρ kn :
    G kn = Some BCconstant ->
    eval_ok ρ (Lconst kn []) (L.Vaccu (L.Aconst kn) [])
| ok_uint ρ i :
    eval_ok ρ (Luint i) (L.Vint i)
| ok_prim ρ kn op args xs r :
    eval_args_ok ρ args (map L.Vint xs) -> prim_op_eval op xs = Some r ->
    eval_ok ρ (Lprim kn op args) (L.value_of_prim_res r)
| ok_prim_accu ρ kn op args vs :
    eval_args_ok ρ args vs -> ~~ forallb L.is_imm vs -> G kn = Some BCconstant ->
    eval_ok ρ (Lprim kn op args) (L.Vaccu (L.Aconst kn) vs)
| ok_cofix ρ init defs :
    eval_ok ρ (Lcofix init defs) (L.Vcofix ρ defs init [])
| ok_case_cofix_int ρ ci pt sc brs ρc defs i args n b v :
    eval_ok ρ sc (L.Vcofix ρc defs i args) ->
    force_ok (L.Vcofix ρc defs i args) (L.Vint n) ->
    nth_error (constant_branches brs) (L.int_tag n) = Some b ->
    eval_ok ρ b v ->
    eval_ok ρ (Lcase ci pt sc brs) v
| ok_case_cofix_block ρ ci pt sc brs ρc defs i args tag vs ids b v :
    eval_ok ρ sc (L.Vcofix ρc defs i args) ->
    force_ok (L.Vcofix ρc defs i args) (L.Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| ->
    eval_ok (List.rev vs ++ ρ) b v ->
    eval_ok ρ (Lcase ci pt sc brs) v
| ok_case_cofix_accu ρ ci pt sc brs ρc defs i args a aargs :
    eval_ok ρ sc (L.Vcofix ρc defs i args) ->
    force_ok (L.Vcofix ρc defs i args) (L.Vaccu a aargs) ->
    eval_ok ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a aargs) ci ρ pt brs) [])
| ok_proj_cofix ρ p c ρc defs i args tag vs v :
    eval_ok ρ c (L.Vcofix ρc defs i args) ->
    force_ok (L.Vcofix ρc defs i args) (L.Vblock tag vs) ->
    tag < last_non_constant_constructor_tag ->
    nth_error vs (proj_arg p) = Some v ->
    eval_ok ρ (Lproj p c) v
| ok_proj_cofix_accu ρ p c ρc defs i args a aargs :
    eval_ok ρ c (L.Vcofix ρc defs i args) ->
    force_ok (L.Vcofix ρc defs i args) (L.Vaccu a aargs) ->
    eval_ok ρ (Lproj p c) (L.Vaccu (L.Aproj (proj_arg p) (L.Vaccu a aargs)) [])
| ok_sort_inst ρ s ι :
    L.cur_inst ρ = Some ι -> Universes.closedu_sort 0 s = false ->
    eval_ok ρ (Lsort s) (L.Vaccu (L.Asort s) [L.Vuinst ι])
| ok_inductive_inst ρ ind u u' :
    u <> [] -> L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_ok ρ (Lind ind u) (L.Vaccu (L.Aind ind) [L.Vuinst u'])
| ok_const_inst ρ kn u mask b vf u' v :
    u <> [] -> G kn = Some (BCdefined_poly #|u| mask b) ->
    eval_ok [] (mkLlam [anonR] b) vf ->
    L.inst_eval (L.cur_inst ρ) u = Some u' ->
    apply_ok vf [L.Vuinst u'] v ->
    eval_ok ρ (Lconst kn u) v
| ok_const_accu_inst ρ kn u u' :
    u <> [] -> G kn = Some BCconstant ->
    L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_ok ρ (Lconst kn u) (L.Vaccu (L.Aconst kn) [L.Vuinst u'])
| ok_parray ρ args def vs vd :
    eval_args_ok ρ args vs -> eval_ok ρ def vd ->
    eval_ok ρ (Lparray args def) (L.Varr vs vd)
| ok_camlprim ρ kn u op p args vs r :
    eval_args_ok ρ args vs ->
    ~~ existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
    ArrOps.arr_eval L.val_int L.val_arr op vs = Some r ->
    eval_ok ρ (Lcamlprim kn u op (p :: args)) (L.value_of_arr_res r)
| ok_camlprim_accu ρ kn u u' op p args vp vs :
    eval_ok ρ p vp -> eval_args_ok ρ args vs ->
    existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
    Forall (fun v => forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) (firstn (L.arr_ntested op) vs) ->
    u <> [] -> G kn = Some BCconstant ->
    L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_ok ρ (Lcamlprim kn u op (p :: args)) (L.Vaccu (L.Aconst kn) (L.Vuinst u' :: vp :: vs))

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
    apply_ok (L.Vaccu a args) vs (L.Vaccu a (args ++ vs))
| ok_apply_fix_partial ρ defs i args vs d :
    vs <> [] -> nth_error defs i = Some d ->
    #|args ++ vs| <= lf_rarg d ->
    apply_ok (L.Vfix ρ defs i args) vs (L.Vfix ρ defs i (args ++ vs))
| ok_apply_fix_accu ρ defs i args vs d a aargs :
    vs <> [] -> nth_error defs i = Some d ->
    nth_error (args ++ vs) (lf_rarg d) = Some (L.Vaccu a aargs) ->
    apply_ok (L.Vfix ρ defs i args) vs
      (L.Vaccu (L.Afix (L.Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
               (skipn (S (lf_rarg d)) (args ++ vs)))
| ok_apply_fix_exact ρ defs i args vs d ids b vr v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    #|args ++ vs| = #|ids| ->
    eval_ok (List.rev (args ++ vs) ++ L.fix_env ρ defs) b v ->
    apply_ok (L.Vfix ρ defs i args) vs v
| ok_apply_fix_grab ρ defs i args vs d ids b vr :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    #|args ++ vs| < #|ids| ->
    apply_ok (L.Vfix ρ defs i args) vs
      (L.Vclos (List.rev (args ++ vs) ++ L.fix_env ρ defs) (#|ids| - #|args ++ vs|) b)
| ok_apply_fix_over ρ defs i args vs vs1 vs2 d ids b vr v1 v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    args ++ vs = vs1 ++ vs2 -> #|vs1| = #|ids| -> vs2 <> [] ->
    eval_ok (List.rev vs1 ++ L.fix_env ρ defs) b v1 ->
    apply_ok v1 vs2 v ->
    apply_ok (L.Vfix ρ defs i args) vs v
| ok_apply_cofix ρ defs i args vs ty bd ids b :
    vs <> [] ->
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args ++ vs| <= #|ids| ->
    apply_ok (L.Vcofix ρ defs i args) vs (L.Vcofix ρ defs i (args ++ vs))

with force_ok : L.value -> L.value -> Prop :=
| ok_force_done v :
    L.is_cofix v = false ->
    force_ok v v
| ok_force_cofix ρ defs i args ty bd ids b v w :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args| = #|ids| ->
    eval_ok (List.rev args ++ L.cofix_env ρ defs) b v ->
    force_ok v w ->
    force_ok (L.Vcofix ρ defs i args) w.

Scheme eval_ok_mut := Induction for eval_ok Sort Prop
  with eval_args_ok_mut := Induction for eval_args_ok Sort Prop
  with apply_ok_mut := Induction for apply_ok Sort Prop
  with force_ok_mut := Induction for force_ok Sort Prop.

End EvalOk.

Arguments ok_rel {G}. Arguments ok_lam {G}. Arguments ok_app {G}. Arguments ok_int {G}.
Arguments ok_makeblock {G}. Arguments ok_case_int {G}. Arguments ok_case_block {G}.
Arguments ok_case_accu {G}. Arguments ok_sort {G}. Arguments ok_inductive {G}.
Arguments ok_prod {G}. Arguments ok_let {G}. Arguments ok_val {G}. Arguments ok_fix {G}.
Arguments ok_proj {G}. Arguments ok_proj_accu {G}. Arguments ok_const {G}.
Arguments ok_const_accu {G}. Arguments ok_args_nil {G}. Arguments ok_args_cons {G}.
Arguments ok_apply_exact {G}. Arguments ok_apply_partial {G}. Arguments ok_apply_over {G}.
Arguments ok_apply_accu {G}. Arguments ok_apply_fix_partial {G}. Arguments ok_apply_fix_accu {G}.
Arguments ok_apply_fix_exact {G}. Arguments ok_apply_fix_grab {G}. Arguments ok_apply_fix_over {G}.
Arguments ok_cofix {G}. Arguments ok_case_cofix_int {G}. Arguments ok_case_cofix_block {G}.
Arguments ok_case_cofix_accu {G}. Arguments ok_proj_cofix {G}. Arguments ok_proj_cofix_accu {G}.
Arguments ok_apply_cofix {G}. Arguments ok_force_done {G}. Arguments ok_force_cofix {G}.
Arguments ok_sort_inst {G}. Arguments ok_inductive_inst {G}. Arguments ok_const_inst {G}.
Arguments ok_const_accu_inst {G}.
Arguments ok_parray {G}. Arguments ok_camlprim {G}. Arguments ok_camlprim_accu {G}.
Arguments eval_ok_mut {G}. Arguments eval_args_ok_mut {G}. Arguments apply_ok_mut {G}.
Arguments force_ok_mut {G}.

(** ** Evaluation that inspects no function slot

    [Vm.reduce_fix] runs the bodies of a block of fixpoints in a copy of
    the block whose code pointers are [MAKEACCU (k + j)] fragments
    ([mk_fix_body], vmvalues.ml:558-569): the function [j] is the fresh
    variable [k + j] of the comparison, an accumulator when applied. The
    VM never matches on it nor tests it as a recursive argument (SWITCH
    would read the jump table with an [Infix_tag], GRABREC's [Is_accu]
    its tag): the bodies are well typed and the functions have product
    types. [eval_sl S] is [eval_ok] where these two inspections are
    excluded on the bare variables [Arel n] of levels [sl n] (the
    function slots), the VM's reliance on typing made an explicit
    premise. [eval_ok] is [eval_sl] without slots ([eval_ok_sl]).

    The body of a defined constant is evaluated by [eval_ok]
    ([sl_const]): it is closed and run in the empty environment, where
    no slot (a fresh variable of the comparison) can occur. *)
Definition slot (sl : nat -> Prop) (v : L.value) : Prop :=
  exists n, v = L.Vaccu (L.Arel n) [] /\ sl n.

Definition noslot : nat -> Prop := fun _ => False.

(** The value of [mkLlam [anonR] b] applied to an instance is the value of
    [poly_inst_body b] in the environment of the instance. *)
Definition poly_inst_body (b : lambda) : lambda :=
  match decompose_Llam b with
  | ([], body) => body
  | (ids, body) => Llam ids body
  end.

Section EvalSl.
Context (G : ctable).

Inductive eval_sl (sl : nat -> Prop) : L.env -> lambda -> L.value -> Prop :=
| sl_rel ρ n v :
    nth_error ρ n = Some v ->
    eval_sl sl ρ (Lrel n) v
| sl_lam ρ ids b :
    eval_sl sl ρ (Llam ids b) (L.Vclos ρ #|ids| b)
| sl_app ρ f args vf vs v :
    eval_args_sl sl ρ args vs ->
    eval_sl sl ρ f vf ->
    apply_sl sl vf vs v ->
    eval_sl sl ρ (Lapp f args) v
| sl_int ρ tag :
    eval_sl sl ρ (Lint tag) (L.Vint (L.tag_int tag))
| sl_makeblock ρ tag args vs :
    eval_args_sl sl ρ args vs ->
    eval_sl sl ρ (Lmakeblock tag args) (L.Vblock tag vs)
| sl_case_int ρ ci pt sc brs n b v :
    eval_sl sl ρ sc (L.Vint n) ->
    nth_error (constant_branches brs) (L.int_tag n) = Some b ->
    eval_sl sl ρ b v ->
    eval_sl sl ρ (Lcase ci pt sc brs) v
| sl_case_block ρ ci pt sc brs tag vs ids b v :
    eval_sl sl ρ sc (L.Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| ->
    eval_sl sl (List.rev vs ++ ρ) b v ->
    eval_sl sl ρ (Lcase ci pt sc brs) v
| sl_case_accu ρ ci pt sc brs a args :
    eval_sl sl ρ sc (L.Vaccu a args) -> ~ slot sl (L.Vaccu a args) ->
    eval_sl sl ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ pt brs) [])
| sl_sort ρ s :
    L.is_closed_sort (L.cur_inst ρ) s ->
    eval_sl sl ρ (Lsort s) (L.Vaccu (L.Asort s) [])
| sl_inductive ρ ind :
    eval_sl sl ρ (Lind ind []) (L.Vaccu (L.Aind ind) [])
| sl_prod ρ dom codom vd vc :
    eval_sl sl ρ dom vd -> eval_sl sl ρ codom vc ->
    eval_sl sl ρ (Lprod dom codom) (L.Vblock 0 [vd; vc])
| sl_let ρ na d b vd v :
    eval_sl sl ρ d vd -> eval_sl sl (vd :: ρ) b v ->
    eval_sl sl ρ (Llet na d b) v
| sl_val ρ c :
    eval_sl sl ρ (Lval c) (L.value_of_sconst c)
| sl_fix ρ init defs :
    eval_sl sl ρ (Lfix init defs) (L.Vfix ρ defs init [])
| sl_proj ρ p c tag vs v :
    eval_sl sl ρ c (L.Vblock tag vs) -> tag < last_non_constant_constructor_tag ->
    nth_error vs (proj_arg p) = Some v ->
    eval_sl sl ρ (Lproj p c) v
| sl_proj_accu ρ p c a args :
    eval_sl sl ρ c (L.Vaccu a args) -> ~ slot sl (L.Vaccu a args) ->
    eval_sl sl ρ (Lproj p c) (L.Vaccu (L.Aproj (proj_arg p) (L.Vaccu a args)) [])
| sl_const ρ kn mask b v :
    G kn = Some (BCdefined mask b) -> eval_ok G [] b v ->
    eval_sl sl ρ (Lconst kn []) v
| sl_const_accu ρ kn :
    G kn = Some BCconstant ->
    eval_sl sl ρ (Lconst kn []) (L.Vaccu (L.Aconst kn) [])
| sl_uint ρ i :
    eval_sl sl ρ (Luint i) (L.Vint i)
| sl_prim ρ kn op args xs r :
    eval_args_sl sl ρ args (map L.Vint xs) -> prim_op_eval op xs = Some r ->
    eval_sl sl ρ (Lprim kn op args) (L.value_of_prim_res r)
| sl_prim_accu ρ kn op args vs :
    eval_args_sl sl ρ args vs -> ~~ forallb L.is_imm vs -> G kn = Some BCconstant ->
    eval_sl sl ρ (Lprim kn op args) (L.Vaccu (L.Aconst kn) vs)
| sl_cofix ρ init defs :
    eval_sl sl ρ (Lcofix init defs) (L.Vcofix ρ defs init [])
| sl_case_cofix_int ρ ci pt sc brs ρc defs i args n b v :
    eval_sl sl ρ sc (L.Vcofix ρc defs i args) ->
    force_sl sl (L.Vcofix ρc defs i args) (L.Vint n) ->
    nth_error (constant_branches brs) (L.int_tag n) = Some b ->
    eval_sl sl ρ b v ->
    eval_sl sl ρ (Lcase ci pt sc brs) v
| sl_case_cofix_block ρ ci pt sc brs ρc defs i args tag vs ids b v :
    eval_sl sl ρ sc (L.Vcofix ρc defs i args) ->
    force_sl sl (L.Vcofix ρc defs i args) (L.Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| ->
    eval_sl sl (List.rev vs ++ ρ) b v ->
    eval_sl sl ρ (Lcase ci pt sc brs) v
| sl_case_cofix_accu ρ ci pt sc brs ρc defs i args a aargs :
    eval_sl sl ρ sc (L.Vcofix ρc defs i args) ->
    force_sl sl (L.Vcofix ρc defs i args) (L.Vaccu a aargs) -> ~ slot sl (L.Vaccu a aargs) ->
    eval_sl sl ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a aargs) ci ρ pt brs) [])
| sl_proj_cofix ρ p c ρc defs i args tag vs v :
    eval_sl sl ρ c (L.Vcofix ρc defs i args) ->
    force_sl sl (L.Vcofix ρc defs i args) (L.Vblock tag vs) ->
    tag < last_non_constant_constructor_tag ->
    nth_error vs (proj_arg p) = Some v ->
    eval_sl sl ρ (Lproj p c) v
| sl_proj_cofix_accu ρ p c ρc defs i args a aargs :
    eval_sl sl ρ c (L.Vcofix ρc defs i args) ->
    force_sl sl (L.Vcofix ρc defs i args) (L.Vaccu a aargs) -> ~ slot sl (L.Vaccu a aargs) ->
    eval_sl sl ρ (Lproj p c) (L.Vaccu (L.Aproj (proj_arg p) (L.Vaccu a aargs)) [])
| sl_sort_inst ρ s ι :
    L.cur_inst ρ = Some ι -> Universes.closedu_sort 0 s = false ->
    eval_sl sl ρ (Lsort s) (L.Vaccu (L.Asort s) [L.Vuinst ι])
| sl_inductive_inst ρ ind u u' :
    u <> [] -> L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_sl sl ρ (Lind ind u) (L.Vaccu (L.Aind ind) [L.Vuinst u'])
| sl_const_inst ρ kn u mask b u' v :
    u <> [] -> G kn = Some (BCdefined_poly #|u| mask b) ->
    L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_sl sl [L.Vuinst u'] (poly_inst_body b) v ->
    eval_sl sl ρ (Lconst kn u) v
| sl_const_accu_inst ρ kn u u' :
    u <> [] -> G kn = Some BCconstant ->
    L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_sl sl ρ (Lconst kn u) (L.Vaccu (L.Aconst kn) [L.Vuinst u'])
| sl_parray ρ args def vs vd :
    eval_args_sl sl ρ args vs -> eval_sl sl ρ def vd ->
    eval_sl sl ρ (Lparray args def) (L.Varr vs vd)
| sl_camlprim ρ kn u op p args vs r :
    eval_args_sl sl ρ args vs ->
    ~~ existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
    ArrOps.arr_eval L.val_int L.val_arr op vs = Some r ->
    eval_sl sl ρ (Lcamlprim kn u op (p :: args)) (L.value_of_arr_res r)
| sl_camlprim_accu ρ kn u u' op p args vp vs :
    eval_sl sl ρ p vp -> eval_args_sl sl ρ args vs ->
    existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
    Forall (fun v => (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) /\ ~ slot sl v)
      (firstn (L.arr_ntested op) vs) ->
    u <> [] -> G kn = Some BCconstant ->
    L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_sl sl ρ (Lcamlprim kn u op (p :: args)) (L.Vaccu (L.Aconst kn) (L.Vuinst u' :: vp :: vs))

with eval_args_sl (sl : nat -> Prop) : L.env -> list lambda -> list L.value -> Prop :=
| sl_args_nil ρ : eval_args_sl sl ρ [] []
| sl_args_cons ρ l ls v vs :
    eval_sl sl ρ l v -> eval_args_sl sl ρ ls vs -> eval_args_sl sl ρ (l :: ls) (v :: vs)

with apply_sl (sl : nat -> Prop) : L.value -> list L.value -> L.value -> Prop :=
| sl_apply_exact ρ n b vs v :
    vs <> [] -> #|vs| = n ->
    eval_sl sl (List.rev vs ++ ρ) b v ->
    apply_sl sl (L.Vclos ρ n b) vs v
| sl_apply_partial ρ n b vs :
    vs <> [] -> #|vs| < n ->
    apply_sl sl (L.Vclos ρ n b) vs (L.Vclos (List.rev vs ++ ρ) (n - #|vs|) b)
| sl_apply_over ρ n b vs1 vs2 v1 v :
    vs1 <> [] -> #|vs1| = n -> vs2 <> [] ->
    eval_sl sl (List.rev vs1 ++ ρ) b v1 ->
    apply_sl sl v1 vs2 v ->
    apply_sl sl (L.Vclos ρ n b) (vs1 ++ vs2) v
| sl_apply_accu a args vs :
    vs <> [] ->
    apply_sl sl (L.Vaccu a args) vs (L.Vaccu a (args ++ vs))
| sl_apply_fix_partial ρ defs i args vs d :
    vs <> [] -> nth_error defs i = Some d ->
    #|args ++ vs| <= lf_rarg d ->
    apply_sl sl (L.Vfix ρ defs i args) vs (L.Vfix ρ defs i (args ++ vs))
| sl_apply_fix_accu ρ defs i args vs d a aargs :
    vs <> [] -> nth_error defs i = Some d ->
    nth_error (args ++ vs) (lf_rarg d) = Some (L.Vaccu a aargs) -> ~ slot sl (L.Vaccu a aargs) ->
    apply_sl sl (L.Vfix ρ defs i args) vs
      (L.Vaccu (L.Afix (L.Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
               (skipn (S (lf_rarg d)) (args ++ vs)))
| sl_apply_fix_exact ρ defs i args vs d ids b vr v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    #|args ++ vs| = #|ids| ->
    eval_sl sl (List.rev (args ++ vs) ++ L.fix_env ρ defs) b v ->
    apply_sl sl (L.Vfix ρ defs i args) vs v
| sl_apply_fix_grab ρ defs i args vs d ids b vr :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    #|args ++ vs| < #|ids| ->
    apply_sl sl (L.Vfix ρ defs i args) vs
      (L.Vclos (List.rev (args ++ vs) ++ L.fix_env ρ defs) (#|ids| - #|args ++ vs|) b)
| sl_apply_fix_over ρ defs i args vs vs1 vs2 d ids b vr v1 v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
    args ++ vs = vs1 ++ vs2 -> #|vs1| = #|ids| -> vs2 <> [] ->
    eval_sl sl (List.rev vs1 ++ L.fix_env ρ defs) b v1 ->
    apply_sl sl v1 vs2 v ->
    apply_sl sl (L.Vfix ρ defs i args) vs v
| sl_apply_cofix ρ defs i args vs ty bd ids b :
    vs <> [] ->
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args ++ vs| <= #|ids| ->
    apply_sl sl (L.Vcofix ρ defs i args) vs (L.Vcofix ρ defs i (args ++ vs))

with force_sl (sl : nat -> Prop) : L.value -> L.value -> Prop :=
| sl_force_done v :
    L.is_cofix v = false ->
    force_sl sl v v
| sl_force_cofix ρ defs i args ty bd ids b v w :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args| = #|ids| ->
    eval_sl sl (List.rev args ++ L.cofix_env ρ defs) b v ->
    force_sl sl v w ->
    force_sl sl (L.Vcofix ρ defs i args) w.

Scheme eval_sl_mut := Induction for eval_sl Sort Prop
  with eval_args_sl_mut := Induction for eval_args_sl Sort Prop
  with apply_sl_mut := Induction for apply_sl Sort Prop
  with force_sl_mut := Induction for force_sl Sort Prop.

End EvalSl.

Arguments sl_rel {G}. Arguments sl_lam {G}. Arguments sl_app {G}. Arguments sl_int {G}.
Arguments sl_makeblock {G}. Arguments sl_case_int {G}. Arguments sl_case_block {G}.
Arguments sl_case_accu {G}. Arguments sl_sort {G}. Arguments sl_inductive {G}.
Arguments sl_prod {G}. Arguments sl_let {G}. Arguments sl_val {G}. Arguments sl_fix {G}.
Arguments sl_proj {G}. Arguments sl_proj_accu {G}. Arguments sl_const {G}.
Arguments sl_const_accu {G}. Arguments sl_args_nil {G}. Arguments sl_args_cons {G}.
Arguments sl_apply_exact {G}. Arguments sl_apply_partial {G}. Arguments sl_apply_over {G}.
Arguments sl_apply_accu {G}. Arguments sl_apply_fix_partial {G}. Arguments sl_apply_fix_accu {G}.
Arguments sl_apply_fix_exact {G}. Arguments sl_apply_fix_grab {G}. Arguments sl_apply_fix_over {G}.
Arguments sl_cofix {G}. Arguments sl_case_cofix_int {G}. Arguments sl_case_cofix_block {G}.
Arguments sl_case_cofix_accu {G}. Arguments sl_proj_cofix {G}. Arguments sl_proj_cofix_accu {G}.
Arguments sl_apply_cofix {G}. Arguments sl_force_done {G}. Arguments sl_force_cofix {G}.
Arguments sl_sort_inst {G}. Arguments sl_inductive_inst {G}. Arguments sl_const_inst {G}.
Arguments sl_const_accu_inst {G}.
Arguments sl_parray {G}. Arguments sl_camlprim {G}. Arguments sl_camlprim_accu {G}.
Arguments eval_sl_mut {G}. Arguments eval_args_sl_mut {G}. Arguments apply_sl_mut {G}.
Arguments force_sl_mut {G}.

Combined Scheme eval_ok_all_mut from eval_ok_mut, eval_args_ok_mut, apply_ok_mut, force_ok_mut.
Combined Scheme eval_sl_all_mut from eval_sl_mut, eval_args_sl_mut, apply_sl_mut, force_sl_mut.

Section EvalOkSl.
Context (G : ctable).

#[local] Abbreviation eval_ok := (eval_ok G).
#[local] Abbreviation eval_args_ok := (eval_args_ok G).
#[local] Abbreviation apply_ok := (apply_ok G).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation eval_args_sl := (eval_args_sl G).
#[local] Abbreviation apply_sl := (apply_sl G).

#[local] Abbreviation force_ok := (force_ok G).
#[local] Abbreviation force_sl := (force_sl G).

Lemma mkLlam_anon b :
  mkLlam [anonR] b = Llam (anonR :: (decompose_Llam b).1) (decompose_Llam b).2.
Proof. by case: b. Qed.

Lemma poly_inst_ok_sl sl b vf u' v :
  eval_ok [] (mkLlam [anonR] b) vf -> apply_sl sl vf [L.Vuinst u'] v ->
  eval_sl sl [L.Vuinst u'] (poly_inst_body b) v.
Proof.
rw mkLlam_anon /poly_inst_body => Hf Ha; inversion Hf; subst.
case: (decompose_Llam b) Ha => [[|id ids] body] /= Ha; inversion Ha; subst => //=.
- by move: H5 => /= Hl; lia.
- by move: H3 H5 H2; clear; case: vs1 vs2 => [|? [|? ?]] [|? ?].
- by rw (_ : S #|ids| = #|id :: ids|) //; exact: sl_lam.
- by move: H3 H5 H2; clear; case: vs1 vs2 => [|? [|? ?]] [|? ?].
Qed.

Lemma poly_inst_sl_ok b u' v :
  eval_ok [L.Vuinst u'] (poly_inst_body b) v ->
  exists vf, eval_ok [] (mkLlam [anonR] b) vf /\ apply_ok vf [L.Vuinst u'] v.
Proof.
rw mkLlam_anon /poly_inst_body => Hb; eexists; split; first exact: ok_lam.
case: (decompose_Llam b) Hb => [[|id ids] body] /= Hb.
- exact: ok_apply_exact.
- inversion Hb; subst.
  have := ok_apply_partial [] (S (S #|ids|)) body [L.Vuinst u'] ltac:(done) ltac:(simpl; lia).
  by move=> /(_ G).
Qed.

Lemma eval_ok_sl_all :
  (forall ρ t v, eval_ok ρ t v -> eval_sl noslot ρ t v) /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> eval_args_sl noslot ρ ts vs) /\
  (forall f vs v, apply_ok f vs v -> apply_sl noslot f vs v) /\
  (forall v w, force_ok v w -> force_sl noslot v w).
Proof.
have Hn : forall v, ~ slot noslot v by move=> v [n [_ []]].
apply: eval_ok_all_mut; try by econstructor; eauto.
- move=> ρ kn u mask b vf u' v Hu Hk Hf _ Hi _ Ha.
  by apply: sl_const_inst Hu Hk Hi _; exact: poly_inst_ok_sl Hf Ha.
- move=> ρ kn u u' op p args vp vs _ Hp _ Hargs Hex Hf Hu Hk Hi.
  apply: sl_camlprim_accu Hp Hargs Hex _ Hu Hk Hi.
  eapply Forall_impl; first exact: Hf.
  by move=> v Hv; split; [exact: Hv|exact: Hn].
Qed.

Lemma eval_ok_sl :
  (forall ρ t v, eval_ok ρ t v -> eval_sl noslot ρ t v) /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> eval_args_sl noslot ρ ts vs) /\
  (forall f vs v, apply_ok f vs v -> apply_sl noslot f vs v).
Proof. by have [? [? [? _]]] := eval_ok_sl_all. Qed.

Lemma force_ok_sl v w : force_ok v w -> force_sl noslot v w.
Proof. exact: eval_ok_sl_all.2.2.2. Qed.

Lemma eval_sl_ok_all sl :
  (forall ρ t v, eval_sl sl ρ t v -> eval_ok ρ t v) /\
  (forall ρ ts vs, eval_args_sl sl ρ ts vs -> eval_args_ok ρ ts vs) /\
  (forall f vs v, apply_sl sl f vs v -> apply_ok f vs v) /\
  (forall v w, force_sl sl v w -> force_ok v w).
Proof.
apply: eval_sl_all_mut; try by econstructor; eauto.
- move=> ρ kn u mask b u' v Hu Hk Hi _ /poly_inst_sl_ok [vf [Hf Ha]].
  exact: ok_const_inst Hu Hk Hf Hi Ha.
- move=> ρ kn u u' op p args vp vs _ Hp _ Hargs Hex Hf Hu Hk Hi.
  apply: ok_camlprim_accu Hp Hargs Hex _ Hu Hk Hi.
  eapply Forall_impl; first exact: Hf.
  by move=> v [].
Qed.

Lemma eval_sl_ok sl :
  (forall ρ t v, eval_sl sl ρ t v -> eval_ok ρ t v) /\
  (forall ρ ts vs, eval_args_sl sl ρ ts vs -> eval_args_ok ρ ts vs) /\
  (forall f vs v, apply_sl sl f vs v -> apply_ok f vs v).
Proof. by have [? [? [? _]]] := eval_sl_ok_all sl. Qed.

Lemma force_sl_ok sl v w : force_sl sl v w -> force_ok v w.
Proof. exact: (eval_sl_ok_all sl).2.2.2. Qed.

Lemma eval_ok_eval_all :
  (forall ρ t v, eval_ok ρ t v -> L.eval G ρ t v) /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> L.eval_args G ρ ts vs) /\
  (forall f vs v, apply_ok f vs v -> L.apply G f vs v) /\
  (forall v w, force_ok v w -> L.force G v w).
Proof. apply: eval_ok_all_mut; by econstructor; eauto. Qed.

Lemma eval_ok_eval :
  (forall ρ t v, eval_ok ρ t v -> L.eval G ρ t v) /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> L.eval_args G ρ ts vs) /\
  (forall f vs v, apply_ok f vs v -> L.apply G f vs v).
Proof. by have [? [? [? _]]] := eval_ok_eval_all. Qed.

Lemma force_ok_force v w : force_ok v w -> L.force G v w.
Proof. exact: eval_ok_eval_all.2.2.2. Qed.

End EvalOkSl.

(** ** Determinism of [eval_ok] *)


(** Contradictions on the lengths of non-empty argument lists. *)
Ltac len_contra :=
  repeat match goal with Hv : ?l <> [] |- _ =>
    is_var l; destruct l; [by case: Hv|clear Hv] end;
  repeat match goal with H : context [#|_ ++ _|] |- _ => rw length_app in H end;
  simpl in *; lia.

(** Identify the function of the block, its body and its recursive
    argument given by two rules for the same fixpoint. *)
Ltac unify_eqs :=
  repeat match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ =>
      assert_fails (constr_eq a b); rw H1 in H2; injection H2; clear H2; intros; subst
  | H1 : ?x = (?i1, ?b1), H2 : ?x = (?i2, ?b2) |- _ =>
      assert_fails (constr_eq (i1, b1) (i2, b2)); rw H1 in H2; injection H2;
      clear H2; intros; subst
  end.

(** Two splits of the same list at the same length. *)
Ltac split_same :=
  match goal with E1 : ?l = ?a1 ++ ?b1, E2 : ?l = ?a2 ++ ?b2 |- _ =>
    assert_fails (constr_eq a1 a2); rw E1 in E2;
    let F1 := fresh in let F2 := fresh in
    have [F1 F2] := MetaRocq.Utils.MRList.app_inj_length_l _ _ _ _ E2 ltac:(congruence); subst
  end.

(** The rules for fixpoints that cannot both apply. *)
Ltac fix_contra :=
  first
  [ done
  | congruence
  | match goal with Hn : nth_error _ _ = Some _ |- _ => have := nth_error_Some_length Hn; lia end
  | match goal with H : is_true (L.is_ctor_value (L.Vaccu _ _)) |- _ => by inversion H end
  | lia
  | len_contra
  | match goal with E : _ ++ _ = _ ++ _ |- _ =>
      have := f_equal (@length _) E; rw !length_app => ?; len_contra end ].

(** The scrutinee is the same cofixpoint, forced to the same value. *)
Ltac cofix_det IHs IHf :=
  let E := fresh "E" in
  have E := IHs _ ltac:(eassumption); try discriminate E;
  injection E; intros; subst;
  let E2 := fresh "E" in
  have E2 := IHf _ ltac:(eassumption); try discriminate E2;
  injection E2; intros; subst.

Lemma forallb_is_imm_Vint xs : forallb L.is_imm (map L.Vint xs) = true.
Proof. by elim: xs. Qed.

Section Det.
Context (G : ctable).

#[local] Abbreviation eval_ok := (eval_ok G).
#[local] Abbreviation eval_args_ok := (eval_args_ok G).
#[local] Abbreviation apply_ok := (apply_ok G).

(** [eval_ok] is deterministic. *)
Lemma eval_ok_det :
  (forall ρ t v, eval_ok ρ t v -> forall v', eval_ok ρ t v' -> v = v') /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> forall vs', eval_args_ok ρ ts vs' -> vs = vs') /\
  (forall f vs v, apply_ok f vs v -> forall v', apply_ok f vs v' -> v = v').
Proof.
suff : (forall ρ t v, eval_ok ρ t v -> forall v', eval_ok ρ t v' -> v = v') /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> forall vs', eval_args_ok ρ ts vs' -> vs = vs') /\
  (forall f vs v, apply_ok f vs v -> forall v', apply_ok f vs v' -> v = v') /\
  (forall v w, force_ok G v w -> forall w', force_ok G v w' -> w = w').
  by move=> [? [? [? _]]].
apply: eval_ok_all_mut.
- by move=> ρ n v E v' H; inversion H; congruence.
- by move=> ρ ids b v' H; inversion H.
- move=> ρ f args vf vs v _ IHa _ IHf _ IHp v' H; inversion H; subst.
  have E1 := IHa _ ltac:(eassumption); have E2 := IHf _ ltac:(eassumption); subst.
  exact: IHp.
- by move=> ρ tag v' H; inversion H.
- by move=> ρ tag args vs _ IHa v' H; inversion H; subst; rw (IHa _ ltac:(eassumption)).
- move=> ρ ci pt sc brs tag b v _ IHs Hb _ IHb v' H; inversion H; subst;
    have E := IHs _ ltac:(eassumption); try discriminate E.
  case: E => ?; subst; apply: IHb; congruence.
- move=> ρ ci pt sc brs tag vs ids b v _ IHs Ht Hb _ _ IHb v' H; inversion H; subst;
    have E := IHs _ ltac:(eassumption); try discriminate E.
  case: E => ? ?; subst; apply: IHb; congruence.
- move=> ρ ci pt sc brs a args _ IHs v' H; inversion H; subst;
    have E := IHs _ ltac:(eassumption); try discriminate E.
  by case: E => ? ?; subst.
- move=> ρ s0 Hs v' H; inversion H; subst => //.
  by match goal with E : L.cur_inst _ = _, E' : Universes.closedu_sort _ _ = _ |- _ =>
    move: Hs; rw /L.is_closed_sort E E' end.
- by move=> ρ ind v' H; inversion H.
- move=> ρ d cd vd vc _ IHd _ IHc v' H; inversion H; subst.
  by rw (IHd _ ltac:(eassumption)) (IHc _ ltac:(eassumption)).
- move=> ρ na d b vd v _ IHd _ IHb v' H; inversion H; subst.
  have E := IHd _ ltac:(eassumption); subst; exact: IHb.
- by move=> ρ c0 v' H; inversion H.
- by move=> ρ init defs v' H; inversion H.
- move=> ρ p c tag vs v _ IHc Ht Hn v' H; inversion H; subst;
    have E := IHc _ ltac:(eassumption); try discriminate E.
  by case: E => ? ?; subst; congruence.
- move=> ρ p c a args _ IHc v' H; inversion H; subst;
    have E := IHc _ ltac:(eassumption); try discriminate E.
  by case: E => ? ?; subst.
- move=> ρ kn m b v Hg _ IHb v' H; inversion H; subst; unify_eqs; first [exact: IHb|congruence].
- by move=> ρ kn Hg v' H; inversion H; subst; unify_eqs; congruence.
- by move=> ρ i v' H; inversion H.
- move=> ρ kn op args xs r _ IHa Hr v' H; inversion H; subst;
    have E := IHa _ ltac:(eassumption); subst.
  + by have E' := L.map_Vint_inj _ _ E; subst; congruence.
  + by match goal with H : is_true (~~ _) |- _ => rw forallb_is_imm_Vint in H end.
- move=> ρ kn op args vs _ IHa Hi Hg v' H; inversion H; subst;
    have E := IHa _ ltac:(eassumption); subst => //.
  by rw forallb_is_imm_Vint in Hi.
- by move=> ρ init defs v' H; inversion H.
- move=> ρ ci pt sc brs ρc defs i args tag b v _ IHs _ IHf Hb _ IHb v' H; inversion H; subst;
    cofix_det IHs IHf.
  by apply: IHb; congruence.
- move=> ρ ci pt sc brs ρc defs i args tag vs ids b v _ IHs _ IHf Ht Hb Hl _ IHb v' H;
    inversion H; subst; cofix_det IHs IHf.
  by apply: IHb; congruence.
- by move=> ρ ci pt sc brs ρc defs i args a aargs _ IHs _ IHf v' H; inversion H; subst;
    cofix_det IHs IHf.
- move=> ρ p c ρc defs i args tag vs v _ IHs _ IHf Ht Hn v' H; inversion H; subst;
    cofix_det IHs IHf.
  by congruence.
- by move=> ρ p c ρc defs i args a aargs _ IHs _ IHf v' H; inversion H; subst;
    cofix_det IHs IHf.
- move=> ρ s0 ι Hi Hs v' H; inversion H; subst; unify_eqs => //.
  by match goal with E : is_true (L.is_closed_sort _ _) |- _ => move: E; rw /L.is_closed_sort Hi Hs end.
- by move=> ρ ind u u' Hu Hi v' H; inversion H; subst; unify_eqs.
- move=> ρ kn u m b vf u' v Hu Hg _ IHf Hi _ IHp v' H; inversion H; subst => //; unify_eqs => //.
  have E := IHf _ ltac:(eassumption); subst; exact: IHp.
- by move=> ρ kn u u' Hu Hg Hi v' H; inversion H; subst; unify_eqs.
- move=> ρ args def vs vd _ IHa _ IHd v' H; inversion H; subst.
  by rw (IHa _ ltac:(eassumption)) (IHd _ ltac:(eassumption)).
- move=> ρ kn u op p args vs r _ IHa Ht Hr v' H; inversion H; subst;
    have E := IHa _ ltac:(eassumption); subst; first congruence.
  by match goal with H : is_true (existsb _ _) |- _ => rw H in Ht end.
- move=> ρ kn u u' op p args vp vs _ IHp _ IHa Ht Hnf Hu Hg Hi v' H; inversion H; subst;
    have E := IHa _ ltac:(eassumption); subst.
  + by match goal with H : is_true (~~ existsb _ _) |- _ => rw Ht in H end.
  + by rw (IHp _ ltac:(eassumption)); congruence.
- by move=> ρ vs' H; inversion H.
- move=> ρ l ls v vs _ IHl _ IHls vs' H; inversion H; subst.
  by rw (IHl _ ltac:(eassumption)) (IHls _ ltac:(eassumption)).
- move=> ρ n b vs v Hne Hn _ IHb v' H; inversion H; subst; first [exact: IHb|lia|len_contra].
- move=> ρ n b vs Hne Hn v' H; inversion H; subst; first [done|lia|len_contra].
- move=> ρ n b vs1 vs2 v1 v Hne1 Hn Hne2 _ IHb _ IHa v' H; inversion H; subst;
    try solve [lia|len_contra].
  match goal with E : _ ++ _ = _ ++ _ |- _ =>
    have [E1 E2] := app_inj_length_l _ _ _ _ E ltac:(congruence) end; subst.
  have E := IHb _ ltac:(eassumption); subst; exact: IHa.
- by move=> a args vs Hne v' H; inversion H.
- by move=> ρ defs i args vs d Hne Hd Hle v' H; inversion H; subst; unify_eqs; fix_contra.
- by move=> ρ defs i args vs d a aargs Hne Hd Hn v' H; inversion H; subst; unify_eqs; fix_contra.
- move=> ρ defs i args vs d ids b vr v Hne Hd Hb Hn Hc Hl _ IHb v' H; inversion H; subst; unify_eqs;
    first [exact: IHb|fix_contra].
- by move=> ρ defs i args vs d ids b vr Hne Hd Hb Hn Hc Hl v' H; inversion H; subst; unify_eqs;
    fix_contra.
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v Hne Hd Hb Hn Hc E Hl1 Hne2 _ IHb _ IHa v' H;
    inversion H; subst; unify_eqs; try solve [fix_contra].
  split_same; have E1 := IHb _ ltac:(eassumption); subst; exact: IHa.
- by move=> ρ defs i args vs ty bd ids b Hne Hd Hb Hl v' H; inversion H.
- by move=> v Hv w' H; inversion H; subst.
- move=> ρ defs i args ty bd ids b v w Hd Hb Hl _ IHe _ IHf w' H; inversion H; subst => //.
  unify_eqs; have E := IHe _ ltac:(eassumption); subst; exact: IHf.
Qed.

End Det.



(** ** Value and environment relations *)

(** A world: the L1 value each cell of the store denotes (see [vrelW]
    and [store_invW] below). Worlds grow as the store does. *)
Definition world : Type := list L.value.
Definition wle (W W' : world) : Prop := is_prefix W W'.

(** The universe mode [md] of code run in the environment [ρ]: for the
    main program and the code of a monomorphic body ([Global]), an
    environment with no current instance, so that, as in the code
    compiled in [Global] mode, the universe variables of its sorts and
    instances are constants; for the code of the body of a polymorphic
    constant with [nu] universes and of the functions built in it
    ([Bound nu]), an environment whose current instance has [nu] levels,
    at most [2 ^ 62] (an OCaml array). *)
Definition mode_ok (md : uinstance) (ρ : L.env) : Prop :=
  match md with
  | Global => L.cur_inst ρ = None
  | Bound nu => exists ι, L.cur_inst ρ = Some ι /\ #|ι| = nu /\ (Z.of_nat nu <= 2 ^ 62)%Z
  end.

Lemma cur_inst_app_some l ρ ι : L.cur_inst ρ = Some ι -> L.cur_inst (l ++ ρ) = Some ι.
Proof. by move=> Ei; rw L.cur_inst_app // => E; move: Ei; rw E. Qed.

(** No element of [l] is a universe instance. *)
Definition no_uinst (l : L.env) : Prop := forall v, In v l -> forall u, v <> L.Vuinst u.

Lemma cur_inst_no_uinst l ρ : no_uinst l -> L.cur_inst (l ++ ρ) = L.cur_inst ρ.
Proof.
elim: l => [//|v l IH] H /=.
have Hv : forall u, v <> L.Vuinst u by move=> u; apply: H; left.
rw -(IH (fun x Hx => H x (or_intror Hx))).
by case: v Hv H => // u Hv; case: (Hv u).
Qed.

Lemma mode_ok_app md l ρ : no_uinst l -> mode_ok md ρ -> mode_ok md (l ++ ρ).
Proof.
move=> Hl; case: md => /= [|nu]; first by rw cur_inst_no_uinst.
by move=> [ι [Ei H]]; exists ι; split => //; exact: cur_inst_app_some.
Qed.

Lemma mode_ok_appB nu l ρ : mode_ok (Bound nu) ρ -> mode_ok (Bound nu) (l ++ ρ).
Proof. by move=> [ι [Ei H]]; exists ι; split => //; exact: cur_inst_app_some. Qed.

Lemma no_uinst_nil : no_uinst [].
Proof. by []. Qed.

Lemma no_uinst_app l1 l2 : no_uinst l1 -> no_uinst l2 -> no_uinst (l1 ++ l2).
Proof. by move=> H1 H2 v Hv; case: (in_app_or _ _ _ Hv) => Hv'; [exact: H1|exact: H2]. Qed.

Lemma no_uinst_rev l : no_uinst l -> no_uinst (List.rev l).
Proof. by move=> H v Hv; apply: H; apply/List.in_rev. Qed.

Lemma no_uinst_cons v l : (forall u, v <> L.Vuinst u) -> no_uinst l -> no_uinst (v :: l).
Proof. by move=> Hv Hl x [<-|/Hl]. Qed.

Lemma no_uinst_fix_vals ρ defs n : no_uinst (L.fix_vals ρ defs n).
Proof. by elim: n => [|n IH] //=; apply: no_uinst_cons. Qed.

Lemma no_uinst_cofix_vals ρ defs n : no_uinst (L.cofix_vals ρ defs n).
Proof. by elim: n => [|n IH] //=; apply: no_uinst_cons. Qed.

(** ** Continuations *)

(** The leading pops of a continuation. *)
Fixpoint npops (c : bytecodes) : nat :=
  match c with Kpop m :: c => m + npops c | _ => 0 end.

Definition pop_head (c : bytecodes) : bool := if c is Kpop _ :: _ then true else false.

Lemma npops_nopop cont : ~~ pop_head cont -> npops cont = 0.
Proof. by case: cont => [|i cs] //; case: i. Qed.

Lemma drop_skipn n sp : n <= #|sp| -> drop n sp = Some (skipn n sp).
Proof. by move=> H; rw /drop (_ : (n <=? #|sp|) = true) //; apply/Nat.leb_le. Qed.

Lemma npops0 cont n : ~~ pop_head cont -> npops cont <= n.
Proof. by move=> /npops_nopop ->; lia. Qed.

Lemma ret_drop_add_pop n cont :
  ret_drop (add_pop n cont) = option_map (Nat.add n) (ret_drop cont).
Proof.
elim: cont n => [|i cont IH] n /=; first by case: (n =? 0).
case: i => * /=; first
  [ done
  | by rw IH; case: (ret_drop cont) => //= k; congr Some; lia
  | by case: (n =? 0)
  | by case: (Nat.eqb_spec n 0) => [->|_] //=; case: (ret_drop _) ].
Qed.

Lemma npops_add_pop n cont : npops (add_pop n cont) <= n + npops cont.
Proof.
elim: cont n => [|i cont IH] n /=; first by case: (n =? 0) => /=; lia.
case: i => * /=; first
  [ by case: (n =? 0) => /=; lia
  | lia
  | match goal with |- npops (add_pop ?k _) <= _ => have := IH k; lia end ].
Qed.

Lemma add_pop_nopop n cont :
  1 <= n -> ~~ pop_head cont -> ret_drop cont = None -> add_pop n cont = Kpop n :: cont.
Proof.
move=> Hn; have Hn0 : (n =? 0) = false by apply/Nat.eqb_neq; lia.
case: cont => [|i cont]; first by rw /= Hn0.
by case: i => * //=; rw Hn0.
Qed.

(** The slot count of the [Kreturn] a continuation reaches through labels
    and pops: the [Return] path of [make_branch_2] ([ret_drop] without
    [Kjump]). A continuation compiled at stack size [sz] returns with
    [RETURN sz] ([P_eval]): vmbytegen.ml:727 asserts it for the branches of
    a match in tail position ([assert (Int.equal k sz)]), which the port
    drops; the re-entry of a stuck match ([apply_switch], vm.ml:115-122,
    Main/ReentrySwitch.v) needs it, since it pushes exactly [sz] words
    above the STOP frame. *)
Fixpoint tail_ret (c : bytecodes) : option nat :=
  match c with
  | Kreturn n :: _ => Some n
  | Klabel _ :: c => tail_ret c
  | Kpop m :: c => option_map (Nat.add m) (tail_ret c)
  | _ => None
  end.

Lemma tail_ret_drop cont k : tail_ret cont = Some k -> ret_drop cont = Some k.
Proof.
elim: cont k => [|i cont IH] k //=; case: i => //=.
- by move=> l /IH.
- by move=> m; case E: (tail_ret cont) => [k'|] //= [<-]; rw (IH _ E).
Qed.

Lemma tail_ret_none cont sz : ret_drop cont = None -> forall k, tail_ret cont = Some k -> k = sz.
Proof. by move=> H k /tail_ret_drop; rw H. Qed.

Lemma tail_ret_add_pop n cont :
  tail_ret (add_pop n cont) = option_map (Nat.add n) (tail_ret cont).
Proof.
elim: cont n => [|i cont IH] n /=; first by case: (n =? 0).
case: i => * /=; first
  [ done
  | by rw IH; case: (tail_ret cont) => //= k; congr Some; lia
  | by case: (n =? 0)
  | by case: (Nat.eqb_spec n 0) => [->|_] //=; case: (tail_ret _) ].
Qed.

Lemma make_branch_2_tail lbl n cont c st k cont1 st' :
  make_branch_2 lbl n cont c st = ((Return k, cont1), st') ->
  exists k', tail_ret c = Some k' /\ k = n + k'.
Proof.
elim: c n => [|i c IH] n /=; first by case: lbl.
case: i => //=; try by case: (lbl).
- by move=> _ /IH.
- by move=> m /IH [k' [-> ->]]; exists (m + k'); split => //; lia.
- by move=> m [<- _ _]; exists m.
Qed.

Lemma make_branch_tail cont st k cont1 st' :
  make_branch cont st = ((Return k, cont1), st') -> tail_ret cont = Some k.
Proof.
rw /make_branch => H.
have Hgen : forall lbl, make_branch_2 lbl 0 cont cont st = ((Return k, cont1), st') ->
    tail_ret cont = Some k by move=> lbl /make_branch_2_tail [k' [E ->]].
case: cont H Hgen => [|i c] H Hgen; first exact: Hgen H.
destruct i; try exact: Hgen H.
by move: H => [= ->].
Qed.

(** The runs of the simulation meet the dynamic conditions of the C
    handlers ([Dyn.gstar]): in this file, [star] is [gstar] and its
    constructors take the condition [gdyn] of the state a step starts
    from. *)
(** Guarded runs are runs: the files that use the simulation read its
    runs as [Machine.star]. *)
Coercion gstar_star : gstar >-> star.

Local Lemma star_refl {off} c gd s : gstar (off:=off) c gd s s.
Proof. exact: gstar_refl. Qed.

Local Lemma star_trans {off} c gd s1 s2 s3 :
  gstar (off:=off) c gd s1 s2 -> gstar (off:=off) c gd s2 s3 -> gstar (off:=off) c gd s1 s3.
Proof. exact: gstar_trans. Qed.

Local Lemma star_one {off} c gd s s' :
  step_rel c gd s (Continue s') -> gdyn off c s -> gstar (off:=off) c gd s s'.
Proof. exact: gstar_one. Qed.

Local Lemma star_step {off} c gd s1 s2 s3 :
  step_rel c gd s1 (Continue s2) -> gstar (off:=off) c gd s2 s3 -> gdyn off c s1 ->
  gstar (off:=off) c gd s1 s3.
Proof. move=> H1 H2 Hd. exact: gstar_step H1 Hd H2. Qed.

(** The environment of the program is in [Global] mode: [Vconv] compiles
    the terms it compares with [~uinstance:Global] (vmbytegen.ml), so that
    their universe variables, those of the abstract context of the
    comparison, are constants. *)
Class ge_global (ge : glob_env) : Prop := { ge_global_eq : ge_univ ge = Global }.

Section Rel.
(** The number of pending arguments that may be missing from the stack
    ([Dyn.pending]). *)
Context {off : nat}.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z) (ak : nat -> nat).
(** The levels of the function slots of the copies of blocks of fixpoints
    that the values may hold ([vr_slot], [vr_fix_body]); [noslot] for
    the runs of compiled programs. *)
Variable (sl : nat -> Prop).
(** The compiled bodies of the global constants ([eval_ok]). *)
Variable (G : ctable).
(** Their universe-polymorphic constants have at most [2 ^ 62] universe
    variables. *)
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.

#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation eval_ok := (eval_ok G).
#[local] Abbreviation eval_args_ok := (eval_args_ok G).
#[local] Abbreviation apply_ok := (apply_ok G).
#[local] Abbreviation eval_sl := (eval_sl G).
#[local] Abbreviation eval_args_sl := (eval_args_sl G).
#[local] Abbreviation apply_sl := (apply_sl G).
#[local] Abbreviation force_ok := (force_ok G).
#[local] Abbreviation force_sl := (force_sl G).

(** The compilation environment of code in the universe mode [md]. *)
Definition gmode (md : uinstance) : glob_env := if md is Bound _ then set_univ ge md else ge.

Lemma ge_rtbl_gmode md : ge_rtbl (gmode md) = ge_rtbl ge.
Proof. by case: md. Qed.

Lemma gmode_global md : md = Global -> ge_univ (gmode md) = Global.
Proof. by move=> ->; exact: ge_global_eq. Qed.

Definition Placed (seg : bytecodes) : Prop := exists q, placed q (emit_code seg).

(** The function code segments of a compilation state, placed one after
    the other, as the program places them ([Bytegen.compile]: the main
    code, then [cs_funs] in this order). That they do not overlap is what
    makes the bodies of a block of cofixpoints start at distinct positions
    ([cofix_code]). *)
Definition Funs (fs : list bytecodes) : Prop := exists q, placed q (concat (map emit_code fs)).

Lemma Funs_In fs seg : Funs fs -> In seg fs -> Placed seg.
Proof.
move=> [q]; elim: fs q => [|s fs IH] q //= /placed_app [Hs Hr] [<-|Hin].
- by exists q.
- exact: IH Hr Hin.
Qed.

Lemma Funs_app_r fs gs : Funs (fs ++ gs) -> Funs gs.
Proof.
by move=> [q]; rw map_app concat_app => /placed_app [_ H]; eexists; exact: H.
Qed.

Arguments Funs_In {fs seg}.
Arguments Funs_app_r {fs gs}.

(** The compiled code of a function of arity [n] and body [b], at label
    [lbl], with free-variable table [FVT] (indexed by position), in the
    universe mode [md]. *)
Definition fun_code (md : uinstance) (n : nat) (b : lambda) (lbl : label) (FVT : list fv_elem)
    : Prop :=
  exists st body st' mx,
    cs_fv st = empty_fv /\
    compile_lam (gmode md) (comp_env_fun n) b n [Kreturn n] st = (body, st') /\
    FVT = rev (fv_rev (cs_fv st')) /\
    Placed (add_grab n lbl (ensure_stack_capacity mx body)) /\
    Funs (cs_funs st') /\ 0 < n.

(** The code of the closure of the body [b] (without its [m] leading
    parameters) of a polymorphic constant with [nu] universe variables
    ([compile_poly_at]): the instance is its first parameter, below the
    [m] others ([comp_env_fun_univs]); [b] has no free variable (the
    environment of the closure is empty). *)
Definition poly_code (nu m : nat) (b : lambda) (lbl : label) : Prop :=
  exists st body st' mx,
    cs_fv st = empty_fv /\
    compile_lam (gmode (Bound nu)) (comp_env_fun_univs m) b (S m) [Kreturn (S m)] st = (body, st') /\
    fv_rev (cs_fv st') = [] /\
    Placed (add_grab (S m) lbl (ensure_stack_capacity mx body)) /\
    Funs (cs_funs st') /\ wf_lamM (Bound nu) (S m) b.

Lemma poly_wf nu m b lbl : poly_code nu m b lbl -> wf_lamM (Bound nu) (S m) b.
Proof. by move=> [st [body [st' [mx [_ [_ [_ [_ [_ H]]]]]]]]]. Qed.

(** The function that a partial application of arity [n] applies: a
    function ([fun_code]) of environment [ρ], or the closure of the body
    of a polymorphic constant, whose captured arguments start with the
    instance. *)
Definition pfun_code (md : uinstance) (n : nat) (b : lambda) (lbl : label) (FVT : list fv_elem)
    (ρ : L.env) : Prop :=
  (fun_code md n b lbl FVT /\ mode_ok md ρ) \/
  (exists nu m, md = Bound nu /\ n = S m /\ FVT = [] /\ ρ = [] /\ poly_code nu m b lbl).

Lemma pfun_code_placed md n b lbl FVT ρ :
  pfun_code md n b lbl FVT ρ -> (exists q X, placed q (emit_code (add_grab n lbl X))) /\ 0 < n.
Proof using.
case=> [[[st [body [st' [mx [_ [_ [_ [[q Hpl] [_ Hn]]]]]]]]] _]|[nu [m [_ [-> [_ [_ Hp]]]]]]].
- by split => //; exists q, (ensure_stack_capacity mx body).
- have [st [body [st' [mx [_ [_ [_ [[q Hpl] _]]]]]]]] := Hp.
  by split; [exists q, (ensure_stack_capacity mx body)|exact: Nat.lt_0_succ].
Qed.

(** The compilation environment: stack positions are in [1, sz - t], [t]
    temporaries being above the topmost variable. *)
Definition cenv_ok (r : comp_env) (sz t : nat) : Prop :=
  #|in_stack r| = nb_stack r /\
  forall i pos, nth_error (in_stack r) i = Some pos -> 1 <= pos /\ pos + t <= sz.

Lemma cenv_ok_fix_type : cenv_ok comp_env_fix_type 0 0.
Proof. by split => // -[|i] pos. Qed.

Lemma cenv_ok_cofix_type n : cenv_ok (comp_env_cofix_type n) 0 0.
Proof. by split => // -[|i] pos. Qed.

(** The facts about the compiler state after compiling a subterm that
    [P_eval] needs: its free variables are a prefix of the table [FV] of
    the enclosing function, its function codes are placed. *)
Definition glob_ok (st : cstate) (FV : list fv_elem) : Prop :=
  is_prefix (rev (fv_rev (cs_fv st))) FV /\ Funs (cs_funs st).

(** The code of a stuck match ([ar_switch]), as the re-entries of
    [Vm.type_of_switch] and [Vm.apply_switch] (vm.ml:109-122) run it: the
    match [Lcase ci pt sc brs] is well-scoped in an environment of
    [n] variables and compiled in [r] at stack size [sz], with
    free-variable table [FV]; [annot] is (the value of) its annotation
    [an]; the return-type code, compiled with continuation
    [Kpop sz; Kstop] (vmbytegen.ml:718), is placed at [typ], after its
    [ensure_stack_capacity]; [rest] follows the SWITCH of the match, whose
    tables are [lc] and [lb]; each branch is compiled at stack size [szb]
    with continuation [branch :: _]: [RETURN sz] for a match in tail
    position, [Kjump] (RETURN 0, to the frame of PUSH_RETADDR) otherwise
    ([case_spec]). A branch with arguments is entered through [lb] for a
    tag below 245, through the nested switch (entry 245 of [lb], table
    [le]) from 245 on ([block_entry], [nested_entry]). *)
Definition switch_code (md : uinstance) (n : nat) (ci : case_info) (pt : lambda) (brs : lam_branches) (typ : Z)
    (annot : value) (r : comp_env) (sz : nat) (FV : list fv_elem) (lc lb : list label)
    (rest : bytecodes) : Prop :=
  exists sc an branch szb,
    wf_lamM md n (Lcase ci pt sc brs) /\ cenv_ok r sz 0 /\
    (forall q j, nth_error FV q = Some (FVrel j) -> 1 <= j) /\
    annot = value_of_annot an /\
    ((tailcall an = true /\ branch = Kreturn sz /\ szb = sz) \/
     (tailcall an = false /\ branch = Kjump /\ szb = sz + 3)) /\
    (exists st1 tcode st2 mx,
       fv_ok st1 /\ glob_ok st2 FV /\
       compile_lam (gmode md) r pt sz [Kpop sz; Kstop] st1 = (tcode, st2) /\
       placed typ (emit_code (ensure_stack_capacity mx tcode))) /\
    (forall t b, nth_error (constant_branches brs) t = Some b ->
       exists l A ct st1 aux st2 X,
         nth_error lc t = Some l /\ fv_ok st1 /\ glob_ok st2 FV /\
         compile_lam (gmode md) r b szb (branch :: ct) st1 = (aux, st2) /\
         rest = A ++ Klabel l :: X /\ (X = aux \/ Klabel l :: X = aux)) /\
    (exists le,
       #|le| = S #|nonconstant_branches brs| - last_non_constant_constructor_tag /\
       nested_entry lb le rest /\
       forall t ids b, nth_error (nonconstant_branches brs) t = Some (ids, b) ->
         exists ct st1 aux st2,
           fv_ok st1 /\ glob_ok st2 FV /\
           compile_lam (gmode md) (push_param #|ids| szb r) b (szb + #|ids|)
             (add_pop #|ids| (branch :: ct)) st1 = (aux, st2) /\
           block_entry lb le rest (S t) #|ids| aux) /\
    Bytecodes.rtbl an = ge_rtbl ge (ci_ind ci).

(** The code of a block of mutual fixpoints [defs] whose bodies are at
    the labels [lbls] (one per function), with the free-variable table
    [FVT] they share: the body [b] under the abstraction [ids]
    ([decompose_Llam]) of the function [j] is
    compiled as a function of arity [#|ids|] in
    [comp_env_fix #|defs| #|ids|], from a state whose table is a prefix of
    [FVT], and placed with its [add_grabrec] header at the [j]-th label
    ([compile_lam_fix_spec]). The type of the function [j] is compiled in
    [comp_env_fix_type] (free variables only, the table a prefix of
    [FVT]) and placed at the [j]-th code pointer [tcs] of the type vector
    ([Vm.reduce_fix] runs it in the environment of the last function of
    the block, vm.ml:92-96). The number of functions is a word of the
    code (the operand of CLOSUREREC), which bounds GRABREC's info word
    ([dyn_grabrec]). *)
Definition fix_code (md : uinstance) (defs : list lfixdef) (lbls : list label) (tcs : list codeptr)
    (FVT : list fv_elem) : Prop :=
  #|lbls| = #|defs| /\
  ((forall q j, nth_error FVT q = Some (FVrel j) -> 1 <= j) /\
   exists q, fetch c q = Some (Z.of_nat #|defs|)) /\
  (forall j d, nth_error defs j = Some d ->
    exists ids b l st body st' mx,
      decompose_Llam (lf_body d) = (ids, b) /\ nth_error lbls j = Some l /\ fv_ok st /\
      compile_lam (gmode md) (comp_env_fix #|defs| #|ids|) b #|ids| [Kreturn #|ids|] st = (body, st') /\
      is_prefix (rev (fv_rev (cs_fv st'))) FVT /\
      Funs (cs_funs st') /\
      Placed (add_grabrec (lf_rarg d) #|ids| l (ensure_stack_capacity mx body))) /\
  (forall j d, nth_error defs j = Some d ->
    exists tl st1 tcode st2 mx,
      nth_error tcs j = Some (Cpos (lpos tl)) /\ fv_ok st1 /\ glob_ok st2 FVT /\
      compile_lam (gmode md) comp_env_fix_type (lf_type d) 0 [Kstop] st1 = (tcode, st2) /\
      placed (lpos tl) (emit_code (ensure_stack_capacity mx tcode))).

(** The block of mutually recursive closures CLOSUREREC builds, pointed to
    at its function [i]: the code pointers of the bodies, then the free
    variables [fvs] and the type vector [tcs]. *)
Definition fixv (lbls : list label) (fvs : list value) (tcs : list codeptr) (i : nat) : value :=
  Vinfix (map Cpos (map lpos lbls)) (fvs ++ [Vcodes tcs]) i.

(** The function slots of [Vm.reduce_fix]'s copy of a block of [n]
    fixpoints: the code pointer [j] of the copy is a [MAKEACCU (k + j)]
    fragment ([relaccu_code], vmvalues.ml:545-556, [rocq_makeaccu],
    rocq_fix_code.c:68-77), and [k + j] is a slot level, below [2 ^ 31]
    as the operand of MAKEACCU is a 32-bit word of the code. *)
Definition slots_code (k n : nat) (cps : list codeptr) : Prop :=
  #|cps| = n /\ forall j, j < n -> exists p q,
    nth_error cps j = Some (Cpos p) /\ decode c (Cpos p) = Some (Imakeaccu (k + j), q) /\ sl (k + j) /\
    (Z.of_nat (k + j) < 2 ^ 31)%Z.

(** The environment of the bodies in L1 ([Conv.fix_bodies]): the
    functions are the fresh variables [k + n - 1, ..., k], as
    [L.fix_env] has the functions of the block. *)
Definition slot_env (k n : nat) : L.env :=
  List.rev (map (fun j => L.Vaccu (L.Arel (k + j)) []) (seq 0 n)).

Lemma no_uinst_slot_env k n : no_uinst (slot_env k n).
Proof. by apply: no_uinst_rev => v /in_map_iff [j [<- _]]. Qed.

(** Where the compiled code finds the recursive variable [j] of the
    enclosing block ([pos_rec]): in the body of a fixpoint, by
    [Koffsetclosure j] from the environment, the last function of the
    block ([comp_env_fix]); in the body of a cofixpoint, in the field
    [#|pos_rec r| - 1 - j] of the environment, the closure of the body,
    which starts with the accumulators of the block ([comp_env_cofix]). *)
Definition rec_pos (r : comp_env) (envv : value) (j : nat) (w : value) : Prop :=
  (nth_error (pos_rec r) j = Some (Koffsetclosure j) /\
   offset_closure envv (closure_ofs j) = Some w) \/
  (nth_error (pos_rec r) j = Some (Kenvacc (#|pos_rec r| - 1 - j)) /\
   offset r = #|pos_rec r| /\ field envv (2 + (#|pos_rec r| - 1 - j)) = Some w).

(** The code of a block of mutual cofixpoints [defs] whose bodies are at
    the labels [lbls], with the free-variable table [FVT] they share
    (the [Lcofix] case of [compile_lam]): the body [b] under the
    abstraction [ids] of the cofixpoint [j] is compiled in
    [comp_env_cofix #|defs| #|ids|] at depth [#|ids| + 1] (the forced
    accumulator is on top of the arguments) with the continuation
    [cont_cofix #|ids|], and placed with its [add_grab (#|ids| + 1)]
    header at the [j]-th label; the type of the cofixpoint [j] is
    compiled in [comp_env_cofix_type #|defs|] and placed at the [j]-th
    code pointer [tcs] of the type vector ([Vm.reduce_cofix] runs it in
    the environment of the closure of a body). *)
Definition cofix_code (md : uinstance) (defs : list (lambda * lambda)) (lbls : list label) (tcs : list codeptr)
    (FVT : list fv_elem) : Prop :=
  #|lbls| = #|defs| /\
  (forall q j, nth_error FVT q = Some (FVrel j) -> 1 <= j) /\
  (forall j ty bd, nth_error defs j = Some (ty, bd) ->
    exists ids b l st body st' mx,
      decompose_Llam bd = (ids, b) /\ nth_error lbls j = Some l /\ fv_ok st /\
      compile_lam (gmode md) (comp_env_cofix #|defs| #|ids|) b (#|ids| + 1) (cont_cofix #|ids|) st
        = (body, st') /\
      is_prefix (rev (fv_rev (cs_fv st'))) FVT /\
      Funs (cs_funs st') /\
      Placed (add_grab (#|ids| + 1) l (ensure_stack_capacity mx body))) /\
  (forall j ty bd, nth_error defs j = Some (ty, bd) ->
    exists tl st1 tcode st2 mx,
      nth_error tcs j = Some (Cpos (lpos tl)) /\ fv_ok st1 /\ glob_ok st2 FVT /\
      compile_lam (gmode md) (comp_env_cofix_type #|defs|) ty 0 [Kstop] st1 = (tcode, st2) /\
      placed (lpos tl) (emit_code (ensure_stack_capacity mx tcode))).

(** The closure [fcofix] of the body at the label [lb] of a block of
    cofixpoints whose accumulators are the cells [l0 .. l0 + n - 1]
    (CLOSURECOFIX): the accumulators, the free variables [fvs] and the
    type vector [tcs]. *)
Definition cofix_clos (n l0 : nat) (fvs : list value) (tcs : list codeptr) (lb : label) : value :=
  Vclos (Cpos (lpos lb)) closure_info (map Vref (seq l0 n) ++ fvs ++ [Vcodes tcs]).

(** One unfolding of a cofixpoint ([L.force_cofix]): the value of its
    body on its first [#|ids|] arguments, which the VM memoises. It is
    stated with [eval_ok], not [eval_sl sl]: a later forcing ([force_sl
    sl]) computes the same value by determinism of evaluation
    ([cofix_unfold_det]), and the store invariant is then monotone in the
    slots (Main/VrelMono.v). The cell may have more arguments than its
    body abstracts: ACCUMULATE on an evaluated cell copies its atom, memo
    included, into a cell with more arguments (the η-expansion of the
    conversion test, vm.ml:176-179, applies it to a fresh variable). L1
    never forces such a cofixpoint ([L.force_cofix] needs exactly
    [#|ids|] arguments). *)
Definition cofix_unfold (v r : L.value) : Prop :=
  exists ρ defs i args ty bd ids b,
    v = L.Vcofix ρ defs i args /\ nth_error defs i = Some (ty, bd) /\
    decompose_Llam bd = (ids, b) /\ #|ids| <= #|args| /\
    eval_ok (List.rev (firstn #|ids| args) ++ L.cofix_env ρ defs) b r.

(** The world entry of the self accumulator of [Vmvalues.mk_cofix_body]
    (vmvalues.ml:600-605): a fresh accumulator of atom
    [[cofix_tag | Val_unit]] to which the comparison of two cofixpoints
    applies the copy of the closure of a body ([vr_cofix_body]). No L1
    value denotes it ([Conv.cofix_body_val] drops it): only the
    memoisation of [cont_cofix] writes into it, and nothing reads it. Its
    world entry is this value, which is not a cofixpoint, so that no L1
    value is related to a reference to it ([vr_cofix]). *)
Definition self_mark : L.value := L.Vint (L.tag_int 0).

(** The immediate of a constant constructor is its tag, for the tags
    below [2 ^ 62] (signed reading of [Machine/PrimInt.v]). The compiler
    only loads tags that [Emit.is_immed] accepts (below [2 ^ 31],
    [SimCompile.wf_lam] for [Lint], [wf_sconst] for constants); the
    other tags come from the constructors of [Σ] ([Lambda/Denote.v]). *)
Lemma imm_of_int_tag_int t : (Z.of_nat t < 2 ^ 62)%Z -> imm_of_int (L.tag_int t) = Z.of_nat t.
Proof.
move=> h; have hw : (Z.of_nat t < Uint63.wB)%Z.
  by apply: (Z.lt_trans _ _ _ h); vm_compute.
have hm : (Z.of_nat t mod Uint63.wB)%Z = Z.of_nat t by apply: Z.mod_small; lia.
rw /imm_of_int /L.tag_int Uint63.of_Z_spec hm.
by rw (proj2 (Z.ltb_lt _ _) h).
Qed.

(** A match reads the tag of an immediate below [2 ^ 62] as its signed
    reading: the number of constant constructors of a compiled match is
    below [2 ^ 24] ([SimCompile.wf_lam]). *)
Lemma imm_of_int_int_tag i : (Z.of_nat (L.int_tag i) < 2 ^ 62)%Z -> imm_of_int i = Z.of_nat (L.int_tag i).
Proof.
rw /L.int_tag /imm_of_int => h.
have [h0 _] := Uint63.to_Z_bounded i.
rw Z2Nat.id // in h *.
by rw (proj2 (Z.ltb_lt _ _) h).
Qed.

(** The tag of a block whose nested tag [t - 245] is immediate. *)
Lemma is_immed_nest_bound t :
  is_immed (t - last_non_constant_constructor_tag) -> (Z.of_nat t < 2 ^ 62)%Z.
Proof.
rw /is_immed /last_non_constant_constructor_tag => /Z.leb_le h.
apply: (Z.le_lt_trans _ (2147483647 + 245)); first lia.
by vm_compute.
Qed.

(** The value of a universe instance: the OCaml array of the values of
    its levels ([Emit.level_val]). *)
Definition inst_val (ι : list Universes.Level.t) : value := inst_block (map (level_val ge) ι).

(** The universe instance in the free variables [fvs] of a closure
    built in [ρ] whose table is [FVT]: the slot of [FVuniv] holds the
    current instance of [ρ] ([Vmbytegen.compile_fv_elem]). *)
Definition univ_fv (ρ : L.env) (FVT : list fv_elem) (fvs : list value) : Prop :=
  forall q, nth_error FVT q = Some FVuniv ->
    exists ι, L.cur_inst ρ = Some ι /\ nth_error fvs q = Some (inst_val ι).

(** A universe instance: the OCaml array of its levels, as
    [Const_univ_instance] emits it. It is no value of a term: it is only
    the argument 0 of an accumulator of an open sort, of an inductive
    type or of a constant without body, and the first argument of the
    closure of the body of a polymorphic constant. *)
Definition uinst_rel (v : L.value) (w : value) : Prop :=
  exists u, v = L.Vuinst u /\ w = inst_val u.

(** The captured arguments [vs] of a partial application in the
    environment [ρ]: values, except the instance that starts the
    arguments of the closure of the body of a polymorphic constant
    ([pfun_code]). *)
Definition pargs_rel (R : L.value -> value -> Prop) (md : uinstance) (ρ : L.env)
    (vs : list L.value) (ws : list value) : Prop :=
  Forall2 R vs ws \/
  (ρ = [] /\ isB md /\ exists u vs' ws', vs = L.Vuinst u :: vs' /\ ws = inst_val u :: ws' /\
     Forall2 R vs' ws').

Definition pargs_map (R R' : L.value -> value -> Prop) (f : forall v w, R v w -> R' v w)
    md ρ vs ws (H : pargs_rel R md ρ vs ws) : pargs_rel R' md ρ vs ws :=
  match H with
  | or_introl H => or_introl (F2map R R' f _ _ H)
  | or_intror (conj E1 (conj E2 (ex_intro u (ex_intro vs' (ex_intro ws' (conj A (conj B H))))))) =>
      or_intror (conj E1 (conj E2 (ex_intro _ u (ex_intro _ vs' (ex_intro _ ws'
        (conj A (conj B (F2map R R' f _ _ H))))))))
  end.

Lemma pargs_length R md ρ vs ws : pargs_rel R md ρ vs ws -> #|vs| = #|ws|.
Proof.
case=> [/Forall2_length //|[_ [_ [u [vs' [ws' [-> [-> H]]]]]]]] /=.
by rw (Forall2_length H).
Qed.
Arguments pargs_length {R md ρ vs ws}.

Lemma pargs_app R md ρ vs0 ws0 vs ws :
  pargs_rel R md ρ vs0 ws0 -> Forall2 R vs ws -> pargs_rel R md ρ (vs0 ++ vs) (ws0 ++ ws).
Proof.
case=> [H|[E1 [E2 [u [vs' [ws' [-> [-> H]]]]]]]] Hf; first by left; exact: Forall2_app.
by right; split => //; split => //; exists u, (vs' ++ vs), (ws' ++ ws); do 2 (split => //); exact: Forall2_app.
Qed.
Arguments pargs_app {R md ρ vs0 ws0 vs ws}.

Lemma pargs_app_inv R md ρ vs1 vs2 ws :
  pargs_rel R md ρ (vs1 ++ vs2) ws -> vs1 <> [] ->
  exists ws1 ws2, pargs_rel R md ρ vs1 ws1 /\ Forall2 R vs2 ws2 /\ ws = ws1 ++ ws2.
Proof.
case=> [H|[E1 [E2 [u [vs' [ws' [Ev [-> H]]]]]]]] Hne.
- have [ws1 [ws2 [H1 [H2 ->]]]] := Forall2_app_inv_l _ _ H.
  by exists ws1, ws2; split => //; left.
- case: vs1 Ev Hne => [//|v1 vs1] [-> Ev] _; subst vs'.
  have [ws1 [ws2 [H1 [H2 ->]]]] := Forall2_app_inv_l _ _ H.
  exists (inst_val u :: ws1), ws2; split => //; right; split => //; split => //.
  by exists u, vs1, ws1.
Qed.

Lemma pargs_strict R md ρ vs ws : pargs_rel R md ρ vs ws -> mode_ok md ρ -> Forall2 R vs ws.
Proof. by case=> [//|[-> [+ _]]]; case: md => //= nu _ [ι []]. Qed.

(** ** Values

    A world [W] gives, for each location of the store, the L1 value its
    cell denotes (a cofixpoint [L.Vcofix ρ defs i args]). It is ghost
    state: worlds only grow ([wle], as the store only gets new cells),
    and the relations below are monotone in it ([vrelW_mono]). *)
Inductive vrelW (W : world) : L.value -> value -> Prop :=
(** An immediate: the same 63 bits (L1 and L2 immediates are both
    [PrimInt63.int]); for a constant constructor, those of its tag
    ([L.tag_int], the [Val_int] of the tag). Whether it is an integer or
    a constructor is told apart by typing only, as in the VM. *)
| vr_int i : vrelW W (L.Vint i) (Vint i)
(** A block with fields: the block of the same tag below 245, the
    nested block of tag 245 from 245 on ([block_val]). Its tag is below
    [2 ^ 62], so that the integer [t - 245] in field 0 of a nested block
    is the immediate of [L.tag_int (t - 245)] ([imm_of_int_tag_int]): the
    compiler only builds blocks of such tags ([wf_lam], [wf_sconst]:
    [is_immed (t - 245)]), and the comparison builds the blocks of the
    constructors of [Σ] ([Denote.ctors_bounded]). *)
| vr_block t vs ws :
    (Z.of_nat t < 2 ^ 62)%Z -> vs <> [] -> Forall2 (vrelW W) vs ws ->
    vrelW W (L.Vblock t vs) (block_val t ws)
| vr_clos md ρ n b lbl FVT fvs :
    fun_code md n b lbl FVT -> mode_ok md ρ -> wf_lamM md (n + #|ρ|) b ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    vrelW W (L.Vclos ρ n b) (Vclos (Cpos (lpos lbl)) closure_info fvs)
| vr_partial md ρ n b vs lbl FVT fvs ws :
    pfun_code md (n + #|vs|) b lbl FVT ρ -> mode_ok md (List.rev vs ++ ρ) ->
    wf_lamM md (n + #|vs| + #|ρ|) b ->
    0 < n -> vs <> [] ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    pargs_rel (vrelW W) md ρ vs ws ->
    vrelW W (L.Vclos (List.rev vs ++ ρ) n b)
         (Vclos (Cpos (lpos lbl - 1)) closure_info
                (Vclos (Cpos (lpos lbl)) closure_info fvs :: ws))
| vr_accu a args wa ws :
    arelW W a wa -> Forall2 (fun v w => vrelW W v w \/ uinst_rel v w) args ws -> vrelW W (L.Vaccu a args) (accu_of wa ws)
(** The function [i] of a block of mutual fixpoints (CLOSUREREC). *)
| vr_fix md ρ defs i lbls FVT fvs tcs :
    fix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    vrelW W (L.Vfix ρ defs i []) (fixv lbls fvs tcs i)
(** Its partial application to fewer arguments than its recursive
    argument needs: the closure GRABREC builds, whose code is the RESTART
    before the label of the function. *)
| vr_fix_partial md ρ defs i args lbls FVT fvs tcs ws d l :
    fix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    nth_error defs i = Some d -> nth_error lbls i = Some l ->
    args <> [] -> #|args| <= lf_rarg d -> Forall2 (vrelW W) args ws ->
    vrelW W (L.Vfix ρ defs i args)
         (Vclos (Cpos (lpos l - 1)) closure_info (fixv lbls fvs tcs i :: ws))
(** The body of the function [i] unfolded on too few arguments: the
    closure GRAB builds after GRABREC, whose code is the RESTART after the
    GRABREC, and whose environment is the last function of the block. *)
| vr_fix_grab md ρ defs i lbls FVT fvs tcs d ids b l n vs ws :
    fix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) -> nth_error lbls i = Some l ->
    n + #|vs| = #|ids| -> 0 < n -> vs <> [] -> Forall2 (vrelW W) vs ws ->
    vrelW W (L.Vclos (List.rev vs ++ L.fix_env ρ defs) n b)
         (Vclos (Cpos (lpos l + 2)) closure_info (fixv lbls fvs tcs (#|defs| - 1) :: ws))
(** A function slot of a copy of a block ([mk_fix_body]): the function
    [j] of the copy, whose code is [MAKEACCU n], is the fresh variable
    [n]. *)
| vr_slot n cps env j p q :
    sl n -> (Z.of_nat n < 2 ^ 31)%Z ->
    nth_error cps j = Some (Cpos p) -> decode c (Cpos p) = Some (Imakeaccu n, q) ->
    vrelW W (L.Vaccu (L.Arel n) []) (Vinfix cps env j)
(** The body of the function [i] of a block of fixpoints in [mk_fix_body]'s
    copy (the closure [[code_i + 2 | 2 | last function of the copy]],
    vmvalues.ml:564-568), possibly applied to [vs] by GRAB: the RESTART
    after the GRABREC, whose environment is the last function of the
    copy; its functions are the slots [k .. k + #|defs| - 1]. *)
| vr_fix_body md ρ defs i lbls FVT fvs tcs d ids b l n vs ws k cps :
    fix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) -> nth_error lbls i = Some l ->
    n + #|vs| = #|ids| -> 0 < n -> Forall2 (vrelW W) vs ws -> slots_code k #|defs| cps ->
    vrelW W (L.Vclos (List.rev vs ++ slot_env k #|defs| ++ ρ) n b)
         (Vclos (Cpos (lpos l + 2)) closure_info (Vinfix cps (fvs ++ [Vcodes tcs]) (#|defs| - 1) :: ws))
(** A cofixpoint accumulator: a reference to a cell of the store, which
    the world says to denote this cofixpoint (what the cell holds is the
    store invariant, [store_invW]: no recursion through the cycle). *)
| vr_cofix l ρ defs i args :
    nth_error W l = Some (L.Vcofix ρ defs i args) ->
    vrelW W (L.Vcofix ρ defs i args) (Vref l)
(** The body of the cofixpoint [i] of a block as [Vmvalues.mk_cofix_body]
    gives it (vmvalues.ml:594-606), possibly applied to [vs]: the copy
    [[lb | rels, fvs, tcs]] of the closure of the body, whose
    accumulators are the values [rels] (the fresh variables of the
    comparison, related to [us]), applied to the self accumulator
    [Vref ls] (a cell the world marks, [self_mark]) and to [ws], is the
    closure GRAB builds, whose code is the RESTART before the label of
    the body. In L1 the body is in the environment [List.rev us ++ ρ]
    ([Conv.cofix_body_val]): the self accumulator has no L1
    counterpart. *)
| vr_cofix_body md ρ defs i lbls FVT fvs tcs ty bd ids b lb n vs ws us rels ls :
    cofix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> nth_error lbls i = Some lb ->
    n + #|vs| = #|ids| -> 0 < n -> Forall2 (vrelW W) vs ws ->
    #|us| = #|defs| -> Forall2 (vrelW W) us rels -> nth_error W ls = Some self_mark ->
    vrelW W (L.Vclos (List.rev vs ++ List.rev us ++ ρ) n b)
         (Vclos (Cpos (lpos lb - 1)) closure_info
            (Vclos (Cpos (lpos lb)) closure_info (rels ++ fvs ++ [Vcodes tcs]) :: Vref ls :: ws))
(** A primitive array: a handle of related elements and default. *)
| vr_array vs d ws w :
    Forall2 (vrelW W) vs ws -> vrelW W d w -> vrelW W (L.Varr vs d) (Varray ws w)
with arelW (W : world) : L.atom -> value -> Prop :=
(** A variable: the atom [Aid (RelKey n)] whose foreign payload is the
    key [k] of level [ak k]. Its key is not the key of a constant (whose
    payload is [ConstKey kn], [ar_const]): in OCaml a key has one payload,
    a [RelKey] or a [ConstKey]. *)
| ar_rel n k : ak k = n -> (forall kn, k <> ge_const_key ge kn) -> arelW W (L.Arel n) (atom_id k)
| ar_sort s : arelW W (L.Asort s) (atom_sort (ge_sort_key ge s))
| ar_ind ind : arelW W (L.Aind ind) (atom_ind (ge_ind_key ge ind))
(** A global constant without compiled body: the atom [Aid (ConstKey kn)]
    of [Vmvalues.val_of_constant kn]. *)
| ar_const kn : arelW W (L.Aconst kn) (atom_id (ge_const_key ge kn))
(** The atom [Aid (RelKey n)] of the atom table, read by MAKEACCU when a
    slot [n] is applied; [n], the operand of MAKEACCU, is below [2 ^ 31],
    so that the immediate [Val_int n] of the atom reads back as [n]. *)
| ar_relkey n : sl n -> (Z.of_nat n < 2 ^ 31)%Z -> arelW W (L.Arel n) (rel_atom n)
(** A stuck match: its scrutinee [acc], and the environment [ρ] of the
    match in the saved stack [saved] (stack variables) and environment
    [envv] (free variables), as MAKESWITCHBLOCK leaves them
    ([sim_case_accu]); the code at [typ] and after the SWITCH at [sw] is
    the code of the match ([switch_code]), which the re-entries
    [Vm.type_of_switch] and [Vm.apply_switch] run (vm.ml:109-122,
    Main/ReentrySwitch.v); [#|saved| = sz] is the number of words they
    push. *)
| ar_switch md acc ci ρ pt brs wacc typ sw annot saved envv r sz FV lc lb rest :
    vrelW W acc wacc ->
    sz <= #|saved| ->
    (forall i, i < nb_stack r -> exists pos v w,
       nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
       nth_error saved (sz - pos) = Some w /\ vrelW W v w) ->
    (forall j, j < #|pos_rec r| -> exists v w,
       nth_error ρ (nb_stack r + j) = Some v /\ vrelW W v w /\ rec_pos r envv j w) ->
    (forall q j, nth_error FV q = Some (FVrel j) -> exists v w,
       nth_error ρ (nb_stack r + #|pos_rec r| + j - 1) = Some v /\
       field envv (2 + offset r + q) = Some w /\ vrelW W v w) ->
    placed sw (emit_code (Kswitch lc lb :: rest)) ->
    #|lc| = #|constant_branches brs| ->
    #|lb| = Nat.min (S #|nonconstant_branches brs|) (S last_non_constant_constructor_tag) ->
    #|saved| = sz -> switch_code md #|ρ| ci pt brs typ annot r sz FV lc lb rest -> mode_ok md ρ ->
    (toplevel_univs r -> arity r < sz /\ exists ι, L.cur_inst ρ = Some ι /\
       nth_error saved (sz - arity r - 1) = Some (inst_val ι)) ->
    (forall q, nth_error FV q = Some FVuniv -> exists ι, L.cur_inst ρ = Some ι /\
       field envv (2 + offset r + q) = Some (inst_val ι)) ->
    arelW W (L.Aswitch acc ci ρ pt brs)
         (Vblock atom_switch_tag
            [wacc; Vblock default_tag [Vcode (Cpos typ); Vcode (Cpos sw); annot;
                                       Vblock default_tag saved; envv]])
(** A fixpoint stuck on its recursive argument [acc], an accumulator: the
    [ATOM_FIX_TAG] block GRABREC builds, whose closure is the function [i]
    applied to the arguments before the recursive one, with the RESTART
    after the GRABREC as code. *)
| ar_fix md acc wacc ρ defs i args lbls FVT fvs tcs d l ws :
    vrelW W acc wacc -> fix_code md defs lbls tcs FVT -> mode_ok md ρ ->
    wf_lamM md #|ρ| (Lfix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) ->
    univ_fv ρ FVT fvs ->
    nth_error defs i = Some d -> nth_error lbls i = Some l ->
    #|args| = lf_rarg d -> Forall2 (vrelW W) args ws ->
    arelW W (L.Afix acc ρ defs i args)
         (Vblock atom_fix_tag
            [wacc; Vclos (Cpos (lpos l + 2)) closure_info (fixv lbls fvs tcs i :: ws)])
(** A projection stuck on an accumulator: the [ATOM_PROJ_TAG] block of
    PROJ ([sim_proj_accu]); its index, the operand of PROJ, is below
    [2 ^ 31] ([wf_lam]), so that its immediate reads back as [n]. *)
| ar_proj n acc wacc :
    (Z.of_nat n < 2 ^ 31)%Z -> vrelW W acc wacc -> arelW W (L.Aproj n acc) (proj_atom n wacc).

Arguments vr_int {W}.
Arguments vr_block {W}.
Arguments vr_clos {W}.
Arguments vr_partial {W}.
Arguments vr_accu {W}.
Arguments vr_fix {W}.
Arguments vr_fix_partial {W}.
Arguments vr_fix_grab {W}.
Arguments vr_slot {W}.
Arguments vr_fix_body {W}.
Arguments vr_cofix {W}.
Arguments vr_cofix_body {W}.
Arguments ar_rel {W}.
Arguments ar_sort {W}.
Arguments ar_ind {W}.
Arguments ar_const {W}.
Arguments ar_relkey {W}.
Arguments ar_switch {W}.
Arguments ar_fix {W}.
Arguments ar_proj {W}.

(** The relation of the arguments of an accumulator and of the captured
    arguments of a partial application: values or instances. *)
Definition vrelU (W : world) (v : L.value) (w : value) : Prop := vrelW W v w \/ uinst_rel v w.

(** No value of [vrelW] is an instance. *)
Lemma vrelW_not_uinst W v w : vrelW W v w -> forall u, v <> L.Vuinst u.
Proof. by move=> H u E; subst v; inversion H. Qed.

Lemma no_uinst_vrelW W vs ws : Forall2 (vrelW W) vs ws -> no_uinst vs.
Proof.
elim=> [|v w vs' ws' Hv _ IH] x //= [<-|/IH //].
exact: vrelW_not_uinst Hv.
Qed.

Lemma mode_ok_rev W md vs ws ρ :
  Forall2 (vrelW W) vs ws -> mode_ok md ρ -> mode_ok md (List.rev vs ++ ρ).
Proof. by move=> /no_uinst_vrelW /no_uinst_rev; exact: mode_ok_app. Qed.

Lemma Forall2_vrelU W vs ws : Forall2 (vrelW W) vs ws -> Forall2 (vrelU W) vs ws.
Proof. by apply: List.Forall2_impl => v w H; left. Qed.

(** The closure of a cofixpoint atom ([[Cfx_t | fcofix]] or
    [[Cfxe_t | fcofix | result]]): its field 0. *)
Definition atom_clos (a : value) : option value :=
  match a with Vblock _ (f :: _) => Some f | _ => None end.

(** The block of cofixpoints whose accumulators are the cells
    [l0 .. l0 + n - 1] of [σ], with free variables [fvs], type vector
    [tcs] (one type per cofixpoint) and bodies at the labels [lbls]: the
    closure of the cell [l0 + j] is the closure of the body [j]
    ([cofix_clos]). CLOSURECOFIX allocates them together, ACCUMULATE
    copies the atom of a cell, and the memoisation keeps the closure: all
    the cells of a block describe it with the same [fvs], [tcs] and
    [lbls]. The bodies start at distinct positions ([Funs]): the position
    of the closure of a cell in its block, which [Vmvalues.current_cofix]
    finds by physical equality, is determined by its code pointer. *)
Definition cofix_block (σ : store) (n l0 : nat) (fvs : list value) (tcs : list codeptr)
    (lbls : list label) : Prop :=
  #|tcs| = n /\ NoDup (map lpos lbls) /\
  forall j lbj, nth_error lbls j = Some lbj ->
    exists clj, nth_error σ (l0 + j) = Some clj /\
      atom_clos (cell_atom clj) = Some (cofix_clos n l0 fvs tcs lbj).

(** ** The store invariant

    The cell of a location that the world [W] says to denote
    [L.Vcofix ρ defs i args]: its arguments are related to [args]; its
    atom is [[Cfx_t | fcofix_i]], with [fcofix_i] the closure of the
    body [i] of the block (the accumulators of the block are cells that
    [W] says to denote its cofixpoints, the free variables are related to
    [ρ]), or, once forced, [[Cfxe_t | fcofix_i | w]] with [w] related to
    the value [r] of the body on the arguments ([cofix_unfold]: by
    determinism of evaluation, the value any later forcing computes in
    L1). *)
Definition cofix_cellW (W : world) (σ : store) (v : L.value) (cl : cell) : Prop :=
  exists md ρ defs i args lbls FVT fvs tcs l0 lb,
    v = L.Vcofix ρ defs i args /\
    Forall2 (vrelW W) args (cell_args cl) /\
    cofix_code md defs lbls tcs FVT /\ mode_ok md ρ /\ wf_lamM md #|ρ| (Lcofix i defs) /\
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w) /\
    univ_fv ρ FVT fvs /\
    (forall j, j < #|defs| -> nth_error W (l0 + j) = Some (L.Vcofix ρ defs j [])) /\
    nth_error lbls i = Some lb /\
    (cell_atom cl = Vblock atom_cofix_tag [cofix_clos #|defs| l0 fvs tcs lb] \/
     exists r w,
       cell_atom cl = Vblock atom_cofixevaluated_tag [cofix_clos #|defs| l0 fvs tcs lb; w] /\
       cofix_unfold (L.Vcofix ρ defs i args) r /\ vrelW W r w) /\
    cofix_block σ #|defs| l0 fvs tcs lbls.

(** The atom of the self accumulator of [Vmvalues.mk_cofix_body]:
    [[cofix_tag | Val_unit]], or, once the code of the body has memoised
    its result in it ([cont_cofix]), [[Cfxe_t | Val_unit | result]]. *)
Definition self_atom (a : value) : Prop :=
  a = Vblock atom_cofix_tag [Vint 0] \/ exists r, a = Vblock atom_cofixevaluated_tag [Vint 0; r].

(** A cell is the cell of a cofixpoint ([cofix_cellW]) or a self
    accumulator, without arguments ([self_mark]). *)
Definition cell_okW (W : world) (σ : store) (v : L.value) (cl : cell) : Prop :=
  cofix_cellW W σ v cl \/ (v = self_mark /\ cell_args cl = [] /\ self_atom (cell_atom cl)).

Definition store_invW (W : world) (σ : store) : Prop := Forall2 (cell_okW W σ) W σ.

(** The linking hypothesis (the loader): the global data slot of a
    constant [kn], [ge_const_val ge kn], holds what
    [Vmsymtable.slot_for_getglobal] puts there. For a defined constant
    ([BCdefined]), the value of its compiled body run in the empty
    environment ([eval_to_patch]); the simulation, run on that code (which
    the linker places outside the code of the term, see SimProgram.v),
    relates it to the L1 value of the body. For a constant without body
    ([BCconstant]), [Vmvalues.val_of_constant kn], the accumulator of the
    atom [Aid (ConstKey kn)]. For a polymorphic one ([BCdefined_poly],
    with universe variables), the closure that [compile_poly_at] builds,
    whose first parameter is the instance, an OCaml array of [nu] levels.
    The value of a defined constant may hold
    cofixpoint accumulators: the hypothesis is stated in a world (the one
    of the store the run starts with), and holds in the larger ones. *)
Definition const_slotsW (W : world) : Prop := forall kn,
  (forall m b, G kn = Some (BCdefined m b) ->
     exists v, eval_ok [] b v /\ vrelW W v (ge_const_val ge kn)) /\
  (G kn = Some BCconstant -> ge_const_val ge kn = accu_of (atom_id (ge_const_key ge kn)) []) /\
  (forall nu m b, G kn = Some (BCdefined_poly nu m b) -> 0 < nu ->
     exists lbl, ge_const_val ge kn = Vclos (Cpos (lpos lbl)) closure_info [] /\
       poly_code nu #|(decompose_Llam b).1| (decompose_Llam b).2 lbl).

(** The recursive variables of the enclosing block of fixpoints or of
    cofixpoints in the body of one of them ([rec_pos]). *)
Definition rec_relW (W : world) (ρ : L.env) (r : comp_env) (envv : value) : Prop :=
  forall j, j < #|pos_rec r| ->
    exists v w, nth_error ρ (nb_stack r + j) = Some v /\ vrelW W v w /\ rec_pos r envv j w.

(** The current universe instance [L.cur_inst ρ] of code run in an
    instance ([Vmbytegen.pos_instance]): in the body of a polymorphic
    constant ([toplevel_univs r]), the stack slot below the [arity r]
    arguments of the constant; elsewhere, the environment field of the
    free variable [FVuniv] of the table [FV]. *)
Definition univ_relW (ρ : L.env) (r : comp_env) (sz : nat) (FV : list fv_elem) (R : regs)
    : Prop :=
  (toplevel_univs r -> arity r < sz /\ exists ι, L.cur_inst ρ = Some ι /\
     nth_val (r_sp R) (sz - arity r - 1) = Some (inst_val ι)) /\
  (forall q, nth_error FV q = Some FVuniv -> exists ι, L.cur_inst ρ = Some ι /\
     field (r_env R) (2 + offset r + q) = Some (inst_val ι)).

(** Environments: the stack holds the [sz] words of the current function
    above the pending arguments ([Dyn.pending]), stack variable [i] is
    [sp[sz - in_stack[i]]], the recursive variables of the enclosing block
    follow ([rec_relW]), free variable at table position [q] is environment
    field [2 + offset r + q] ([offset r] is the number of accumulators at the
    start of the environment of a cofixpoint body, 0 otherwise), and the
    current instance is where [univ_relW] says. *)
Definition env_relW (W : world) (ρ : L.env) (r : comp_env) (sz : nat) (FV : list fv_elem)
    (R : regs) : Prop :=
  (sz <= #|r_sp R| /\ sz + r_extra R <= #|r_sp R| + off) /\
  (forall i, i < nb_stack r -> exists pos v w,
     nth_error (in_stack r) i = Some pos /\ nth_error ρ i = Some v /\
     nth_val (r_sp R) (sz - pos) = Some w /\ vrelW W v w) /\
  rec_relW W ρ r (r_env R) /\
  (forall q j, nth_error FV q = Some (FVrel j) -> 1 <= j /\ exists v w,
     nth_error ρ (nb_stack r + #|pos_rec r| + j - 1) = Some v /\
     field (r_env R) (2 + offset r + q) = Some w /\ vrelW W v w) /\
  univ_relW ρ r sz FV R.

(** The free variables [fvs] of a closure whose table is [FVT]. *)
Definition fv_relW (W : world) (ρ0 : L.env) (fvs : list value) (FVT : list fv_elem) : Prop :=
  forall q j, nth_error FVT q = Some (FVrel j) ->
    exists v w, nth_error ρ0 (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelW W v w.

(** ** Returning and applying *)

(** The entry state of a function application: [w] applied to [args]
    above the stack [stk] (as APPLY, APPTERM and RETURN leave it, with
    [accu = w]), in the store [σ]. The accumulator [a] is left free: it
    is dead at function entry (RESTART and GRAB keep it, ACCUMULATE and a
    partial GRAB overwrite it, function bodies never read it first), and
    leaving it free lets an entry state reached with all arguments at
    once stand for the entry of a partial application (or of an
    accumulator) to the remaining ones. *)
Definition entry (a w : value) (args : list value) (stk : stack) (σ : store) : state :=
  mkState (if code_val w is Some cp then cp else Caccumulate) (map SVal args ++ stk) a w
          (#|args| - 1) σ.

Definition is_fun (v : L.value) : Prop :=
  match v with
  | L.Vclos _ _ _ | L.Vaccu _ _ | L.Vfix _ _ _ _ | L.Vcofix _ _ _ _ => True
  | _ => False
  end.

Definition stack_shape (k : nat) (R : regs) (extras : list value) (ra : codeptr) (e : value)
    (x : nat) (rest : stack) : Prop :=
  exists L, r_sp R = L ++ map SVal extras ++ frame ra e x ++ rest /\ #|L| = k /\
            r_extra R = #|extras|.

(** The state right after RETURN. *)
Definition raw_ret (w : value) (extras : list value) (ra : codeptr) (e : value) (x : nat)
    (rest : stack) (σ : store) : state :=
  match extras with
  | [] => mkState ra rest w e x σ
  | _ => entry w w extras (frame ra e x ++ rest) σ
  end.

#[local] Abbreviation matchk := (matchk (off:=off) ge c gd lpos).
#[local] Abbreviation sexec1 := (sexec1 ge).
#[local] Abbreviation star := (gstar (off:=off) c gd).

(** Normalisation of an entry state: the RESTART of a partial
    application, the ACCUMULATE of an accumulator (which, for a
    cofixpoint accumulator, allocates a cell). *)
Definition norm (s s' : state) : Prop :=
  match decode c (st_pc s) with
  | Some (Irestart, _) | Some (Iaccumulate, _) => step_rel c gd s (Continue s')
  | _ => s' = s
  end.

(** A function value applied to some of the arguments that the machine
    passes at once. The machine does not build the value of a partial
    application of a cofixpoint when more arguments follow: ACCUMULATE
    takes them all and allocates one cell. The L1 semantics applies the
    cofixpoint to the first ones ([L.apply_cofix]), then the result to the
    others; that intermediate result is related ([snapW]) to the immutable
    accumulator that the unevaluated cell it would be denotes: ACCUMULATE
    on it with the other arguments allocates the same cell. This is not
    part of [vrelW]: such a value is never stored. *)
Definition snapW (W : world) (σ : store) (v : L.value) (w : value) : Prop :=
  exists cl f, cofix_cellW W σ v cl /\ cell_atom cl = Vblock atom_cofix_tag [f] /\
    w = Vclos Caccumulate closure_info (cell_atom cl :: cell_args cl).

Definition frelW (W : world) (σ : store) (v : L.value) (w : value) : Prop :=
  vrelW W v w \/ snapW W σ v w.

(** The relation of a result: [vrelW] when it is returned to the caller;
    when it is applied to remaining arguments, [frelW] in the store of the
    application ([done_retW]). *)
Definition retrelW (W : world) (extras : list value) (v : L.value) (w : value) : Prop :=
  match extras with
  | [] => vrelW W v w
  | _ => True
  end.

(** Where a function body ends: after its RETURN, either back in the
    caller, or applying the result to the remaining arguments. The store
    invariant holds in the world [W] for the store of the state reached,
    or, when the result is applied, for the store of the entry state
    (before its normalisation), in which the result is related by
    [frelW]. *)
Definition done_retW (W : world) (v : L.value) (w : value) (extras : list value) (ra : codeptr)
    (e : value) (x : nat) (rest : stack) (s' : state) : Prop :=
  match extras with
  | [] => s' = mkState ra rest w e x (st_store s') /\ store_invW W (st_store s')
  | _ => exists a σ, store_invW W σ /\ frelW W σ v w /\
           norm (entry a w extras (frame ra e x ++ rest) σ) s'
  end.

(** The post-condition, when [cont] does not return, of evaluating a
    subterm whose code is followed by [cont]: the leading pops of [cont]
    are run first (the code of a let merges them with the pop of its
    variable, [add_pop]), then the state matches the rest of [cont], in a
    larger world [W'] and a store that satisfies its invariant. *)
Fixpoint PostNW (W : world) (cont : bytecodes) (v : L.value) (s : state) (R : regs) : Prop :=
  match cont with
  | Kpop m :: cont' => exists sp, drop m (r_sp R) = Some sp /\ PostNW W cont' v s (set_sp R sp)
  | _ => exists W' w s',
           wle W W' /\ star s s' /\ vrelW W' v w /\ store_invW W' (st_store s') /\
           matchk cont s' (set_store (set_accu R w) (st_store s'))
  end.

(** The post-condition of evaluating a subterm whose code is followed by
    [cont]. *)
Definition PostW (W : world) (cont : bytecodes) (v : L.value) (s : state) (R : regs) : Prop :=
  match ret_drop cont with
  | Some k =>
      forall extras ra e x rest,
        (extras <> [] -> is_fun v) -> stack_shape k R extras ra e x rest ->
        exists W' w s', wle W W' /\ star s s' /\ retrelW W' extras v w /\
                        done_retW W' v w extras ra e x rest s'
  | None => PostNW W cont v s R
  end.

(** In a world [W], from registers [R] whose store satisfies the
    invariant of [W]. *)
Definition P_evalW (W : world) (ρ : L.env) (t : lambda) (v : L.value) : Prop :=
  forall md r sz cont code st st' FV tt s R,
    mode_ok md ρ -> wf_lamM md #|ρ| t -> compile_lam (gmode md) r t sz cont st = (code, st') ->
    fv_ok st ->
    is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
    cenv_ok r sz tt -> matchk code s R -> env_relW W ρ r sz FV R -> store_invW W (r_store R) ->
    npops cont <= sz ->
    (forall k, tail_ret cont = Some k -> k = sz) ->
    PostW W cont v s R.

Definition P_argsW (W : world) (ρ : L.env) (ls : list lambda) (vs : list L.value) : Prop :=
  forall md r base i c0 code st st' FV tt s R,
    mode_ok md ρ -> forallb (wf_lamM md #|ρ|) ls -> ls <> [] ->
    args_loop (compile_lam (gmode md) r) base i ls c0 st = (code, st') -> fv_ok st ->
    is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
    i + #|ls| - 1 <= base ->
    cenv_ok r (base - (i + #|ls| - 1)) tt -> matchk code s R ->
    env_relW W ρ r (base - (i + #|ls| - 1)) FV R -> store_invW W (r_store R) ->
    ret_drop (if i =? 0 then c0 else Kpush :: c0) = None -> ~~ pop_head c0 ->
    exists W' w ws s', wle W W' /\ star s s' /\ Forall2 (vrelW W') vs (w :: ws) /\
      store_invW W' (st_store s') /\
      matchk (if i =? 0 then c0 else Kpush :: c0) s'
             (mkRegs (map SVal ws ++ r_sp R) w (r_env R) (r_extra R) (st_store s')).

(** The store invariant is assumed for the store of the entry state,
    before its normalisation. *)
Definition P_applyW (W : world) (f : L.value) (vs : list L.value) (v : L.value) : Prop :=
  forall wf ws extras ra e x rest a σ s,
    frelW W σ f wf -> Forall2 (vrelW W) vs ws -> (extras <> [] -> is_fun v) ->
    store_invW W σ ->
    norm (entry a wf (ws ++ extras) (frame ra e x ++ rest) σ) s ->
    exists W' w s', wle W W' /\ star s s' /\ retrelW W' extras v w /\
                    done_retW W' v w extras ra e x rest s'.

(** A code position where a cofixpoint is forced: from a state at [rp]
    whose [accu] is a cofixpoint accumulator and whose pending arguments
    are on the stack, the machine calls the closure of the body on the
    accumulator and its arguments, with [rp] as return address, or, when the accumulator is evaluated, comes back
    to [rp] with the memoised result in [accu]. Such are the SWITCH of a
    match (through MAKESWITCHBLOCK, which returns to the SWITCH) and a
    PROJ instruction. The body is called on a cell whose arguments fill
    the arity of the body: none, or as many as the operand of its GRAB
    ([Dyn.co_args_code], which the forcing instruction requires). *)
Definition force_point (rp : codeptr) : Prop :=
  forall R l cl, rpend off R -> r_accu R = Vref l -> nth_error (r_store R) l = Some cl ->
    (forall f cp, cell_atom cl = Vblock atom_cofix_tag [f] -> code_val f = Some cp ->
       (cell_args cl = [] \/ exists q, fetch c q = Some (Z.of_nat #|cell_args cl|)) ->
       star (at_pc rp R)
            (mkState cp (SVal (Vref l) :: map SVal (cell_args cl) ++
                         frame rp (r_env R) (r_extra R) ++ r_sp R)
                     (Vref l) f #|cell_args cl| (r_store R))) /\
    (forall f r, cell_atom cl = Vblock atom_cofixevaluated_tag [f; r] ->
       star (at_pc rp R) (at_pc rp (set_accu R r))).

(** Forcing: from a forcing point whose [accu] is related to [v], the
    machine comes back to it with [accu] related to the forced value, the
    other registers unchanged (the store has grown and cells have been
    updated). *)
Definition P_forceW (W : world) (v w : L.value) : Prop :=
  forall rp R wv,
    force_point rp -> rpend off R -> vrelW W v wv -> r_accu R = wv -> store_invW W (r_store R) ->
    exists W' ww s', wle W W' /\ star (at_pc rp R) s' /\ vrelW W' w ww /\
      store_invW W' (st_store s') /\
      s' = at_pc rp (set_store (set_accu R ww) (st_store s')).

(** ** Growing the world *)

Lemma wle_refl W : wle W W.
Proof. by exists []; rw app_nil_r. Qed.

Lemma wle_trans W1 W2 W3 : wle W1 W2 -> wle W2 W3 -> wle W1 W3.
Proof. by move=> [l1 ->] [l2 ->]; exists (l1 ++ l2); rw app_assoc. Qed.

Lemma wle_nth W W' l v : wle W W' -> nth_error W l = Some v -> nth_error W' l = Some v.
Proof.
move=> [l1 ->] H; rw nth_error_app1 //.
by apply/nth_error_Some; rw H.
Qed.

(** The relations are monotone in the world. *)
Section WMono.
Variables (W W' : world) (HWle : wle W W').

Fixpoint vrelW_mono_fix v w (H : vrelW W v w) {struct H} : vrelW W' v w
with arelW_mono_fix a w (H : arelW W a w) {struct H} : arelW W' a w.
Proof.
- case: H.
  + by move=> t; apply: vr_int.
  + move=> t vs ws Ht Hne Hvs; apply: vr_block Ht Hne (F2map _ _ vrelW_mono_fix _ _ Hvs).
  + move=> md ρ n b lbl FVT fvs Hfc Hmd Hwf HFV Hu; apply: vr_clos Hfc Hmd Hwf _ Hu.
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> md ρ n b vs lbl FVT fvs ws Hfc Hmd Hwf Hn Hne HFV Hu Hvs.
    apply: vr_partial Hfc Hmd Hwf Hn Hne _ Hu (pargs_map _ _ vrelW_mono_fix _ _ _ _ Hvs).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> a args wa ws Ha Hargs.
    exact: vr_accu (arelW_mono_fix _ _ Ha) (F2map _ _ (fun v w (H : vrelW W v w \/ uinst_rel v w) => match H with or_introl H => or_introl (vrelW_mono_fix _ _ H) | or_intror H => or_intror H end) _ _ Hargs).
  + move=> md ρ defs i lbls FVT fvs tcs Hfc Hmd Hwf HFV Hu; apply: vr_fix Hfc Hmd Hwf _ Hu.
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> md ρ defs i args lbls FVT fvs tcs ws d l Hfc Hmd Hwf HFV Hu Hd Hl Hne Hle Hws.
    apply: vr_fix_partial Hfc Hmd Hwf _ Hu Hd Hl Hne Hle (F2map _ _ vrelW_mono_fix _ _ Hws).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> md ρ defs i lbls FVT fvs tcs d ids b l n vs ws Hfc Hmd Hwf HFV Hu Hd Hb Hl Hn Hn0 Hne Hws.
    apply: vr_fix_grab Hfc Hmd Hwf _ Hu Hd Hb Hl Hn Hn0 Hne (F2map _ _ vrelW_mono_fix _ _ Hws).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> n cps env j p q Hn Hb Hj Hd; exact: vr_slot Hn Hb Hj Hd.
  + move=> md ρ defs i lbls FVT fvs tcs d ids b l n vs ws k cps Hfc Hmd Hwf HFV Hu Hd Hb Hl Hn Hn0
      Hws Hs.
    apply: vr_fix_body Hfc Hmd Hwf _ Hu Hd Hb Hl Hn Hn0 (F2map _ _ vrelW_mono_fix _ _ Hws)
      Hs.
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + by move=> l ρ defs i args Hl; apply: vr_cofix; exact: wle_nth HWle Hl.
  + move=> md ρ defs i lbls FVT fvs tcs ty bd ids b lb n vs ws us rels ls Hcc Hmd Hwf HFV Hu Hd Hb Hl
      Hn Hn0 Hws Hus Hrels Hls.
    apply: vr_cofix_body Hcc Hmd Hwf _ Hu Hd Hb Hl Hn Hn0 (F2map _ _ vrelW_mono_fix _ _ Hws) Hus
      (F2map _ _ vrelW_mono_fix _ _ Hrels) (wle_nth _ _ _ _ HWle Hls).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> vs d ws w0 Hvs Hd.
    exact: vr_array (F2map _ _ vrelW_mono_fix _ _ Hvs) (vrelW_mono_fix _ _ Hd).
- case: H.
  + by move=> n k Hk Hc; apply: ar_rel.
  + by move=> s; apply: ar_sort.
  + by move=> ind; apply: ar_ind.
  + by move=> kn; apply: ar_const.
  + by move=> n Hn; apply: ar_relkey.
  + move=> md acc ci ρ pt brs wacc typ sw annot saved envv r sz FV lc lb rest Hacc Hsz Hst Hrec Hfv
      Hpl Hlc Hlb Hsz' Hsc Hmd Hu1 Hu2.
    apply: ar_switch (vrelW_mono_fix _ _ Hacc) Hsz _ _ _ Hpl Hlc Hlb Hsz' Hsc Hmd Hu1 Hu2.
    * exact (fun i Hi => match Hst i Hi with
        | ex_intro pos (ex_intro v0 (ex_intro w0 (conj A (conj B (conj C D))))) =>
            ex_intro _ pos (ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (conj C (vrelW_mono_fix _ _ D))))))
        end).
    * exact (fun j Hj => match Hrec j Hj with
        | ex_intro v0 (ex_intro w0 (conj B (conj C D))) =>
            ex_intro _ v0 (ex_intro _ w0 (conj B (conj (vrelW_mono_fix _ _ C) D)))
        end).
    * exact (fun q j E => match Hfv q j E with
        | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
            ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> md acc wacc ρ defs i args lbls FVT fvs tcs d l ws Hacc Hfc Hmd Hwf HFV Hu Hd Hl Hlen Hws.
    apply: ar_fix (vrelW_mono_fix _ _ Hacc) Hfc Hmd Hwf _ Hu Hd Hl Hlen
      (F2map _ _ vrelW_mono_fix _ _ Hws).
    exact (fun q j E => match HFV q j E with
      | ex_intro v0 (ex_intro w0 (conj A (conj B C))) =>
          ex_intro _ v0 (ex_intro _ w0 (conj A (conj B (vrelW_mono_fix _ _ C)))) end).
  + move=> n acc wacc Hb Hacc; exact: ar_proj Hb (vrelW_mono_fix _ _ Hacc).
Qed.

End WMono.

Lemma vrelW_mono_all W W' :
  wle W W' ->
  (forall v w, vrelW W v w -> vrelW W' v w) /\ (forall a w, arelW W a w -> arelW W' a w).
Proof. by move=> Hle; split; [exact: vrelW_mono_fix|exact: arelW_mono_fix]. Qed.

(** The empty block [Atom(0)] is the value of no L1 value, and a block
    with the layout of an instance ([inst_block]) is the value of an
    instance only: a constructor block of tag 0 has fields, and its first
    field would be [Atom(0)]. *)
Lemma vrelW_not_atom0 W v : ~ vrelW W v (Vblock default_tag []).
Proof.
move=> H; inversion H as [|t vs ws _ Hne Hf E| | | | | | | | | | |]; subst.
move: H0; rw /block_val; case: Nat.ltb => // -[_ Ews]; subst ws.
by move: Hne; inversion Hf.
Qed.

Lemma vrelW_inst_layout W v ls :
  vrelU W v (Vblock default_tag [Vblock default_tag []; Vblock default_tag ls]) ->
  exists u, v = L.Vuinst u /\ ls = map (level_val ge) u.
Proof.
case=> [H|[u [-> E]]]; last by exists u; case: E.
inversion H as [|t vs ws _ Hne Hf E| | | | | | | | | | |]; subst.
move: H0; rw /block_val; case: Nat.ltb => -[Et Ews]; last by move: Et; rw /default_tag; lia.
subst ws; inversion Hf as [|v0 w0 vs0 ws0 H1]; subst.
by case: (vrelW_not_atom0 _ _ H1).
Qed.

Lemma vrelW_mono W W' v w : wle W W' -> vrelW W v w -> vrelW W' v w.
Proof. by move=> /vrelW_mono_all [H _]; exact: H. Qed.

Lemma arelW_mono W W' a w : wle W W' -> arelW W a w -> arelW W' a w.
Proof. by move=> /vrelW_mono_all [_ H]; exact: H. Qed.

Lemma Forall2_vrelW_mono W W' vs ws :
  wle W W' -> Forall2 (vrelW W) vs ws -> Forall2 (vrelW W') vs ws.
Proof. by move=> Hle; apply: List.Forall2_impl => v w; exact: vrelW_mono. Qed.

Lemma env_relW_mono W W' ρ r sz FV R :
  wle W W' -> env_relW W ρ r sz FV R -> env_relW W' ρ r sz FV R.
Proof.
move=> Hle [Hsz [Hst [Hrec [Hfv Hu]]]]; split => //; split; [|split; [|split => //]].
- move=> i /Hst [pos [v [w [H1 [H2 [H3 H4]]]]]].
  by exists pos, v, w; do 3 (split => //); exact: vrelW_mono H4.
- move=> j /Hrec [v [w [H1 [H2 H3]]]].
  by exists v, w; split => //; split => //; exact: vrelW_mono H2.
- move=> q j /Hfv [Hj [v [w [H1 [H2 H3]]]]]; split => //.
  by exists v, w; split => //; split => //; exact: vrelW_mono H3.
Qed.

Lemma const_slotsW_mono W W' : wle W W' -> const_slotsW W -> const_slotsW W'.
Proof.
move=> Hle Hcs kn; have [H1 H2] := Hcs kn; split => // m b /H1 [v [Hv Hr]].
by exists v; split => //; exact: vrelW_mono Hr.
Qed.

(** How the store grows: cells are added, and the atom of a cell is
    overwritten by one with the same closure (the memoisation). *)
Definition sto_le (σ σ' : store) : Prop :=
  forall l cl, nth_error σ l = Some cl ->
    exists cl', nth_error σ' l = Some cl' /\ atom_clos (cell_atom cl') = atom_clos (cell_atom cl).

Lemma sto_le_refl σ : sto_le σ σ.
Proof. by move=> l cl H; exists cl. Qed.

Lemma sto_le_trans σ1 σ2 σ3 : sto_le σ1 σ2 -> sto_le σ2 σ3 -> sto_le σ1 σ3.
Proof.
move=> H1 H2 l cl /H1 [cl2 [E2 A2]]; have [cl3 [E3 A3]] := H2 _ _ E2.
by exists cl3; split => //; rw A3.
Qed.

Lemma sto_le_app σ σn : sto_le σ (σ ++ σn).
Proof.
move=> l cl H; exists cl; split => //.
by rw nth_error_app1 //; apply: nth_error_Some_length H.
Qed.

Lemma sto_le_set σ l a cl σ' :
  nth_error σ l = Some cl -> atom_clos a = atom_clos (cell_atom cl) ->
  set_atom σ l a = Some σ' -> sto_le σ σ'.
Proof.
move=> Hcl Ha; rw /set_atom Hcl => -[<-] l' cl' H'.
have Hl : l < #|σ| by apply: nth_error_Some_length Hcl.
rw nth_error_set_nth //.
case: Nat.eqb_spec => [E|_]; last by exists cl'.
subst l'; rw Hcl in H'; case: H' => <-.
by exists (mkCell a (cell_args cl)).
Qed.

Lemma cofix_block_sto σ σ' n l0 fvs tcs lbls :
  sto_le σ σ' -> cofix_block σ n l0 fvs tcs lbls -> cofix_block σ' n l0 fvs tcs lbls.
Proof.
move=> Hs [Ht [Hnd Hb]]; split => //; split => // j lbj /Hb [clj [E A]].
have [cl' [E' A']] := Hs _ _ E.
by exists cl'; split => //; rw A'.
Qed.

(** The invariant of a cell is monotone in the world and the store. *)
Lemma cofix_cellW_mono W W' σ σ' v cl :
  wle W W' -> sto_le σ σ' -> cofix_cellW W σ v cl -> cofix_cellW W' σ' v cl.
Proof.
move=> Hle Hs [md [ρ [defs [i [args [lbls [FVT [fvs [tcs [l0 [lb
  [Ev [Ha [Hcc [Hmd [Hwf [HFV [Huf [Hacc [Hlb [Hat Hbl]]]]]]]]]]]]]]]]]]]]].
exists md, ρ, defs, i, args, lbls, FVT, fvs, tcs, l0, lb; split => //.
split; first exact: Forall2_vrelW_mono Ha.
do 3 (split => //).
split.
  move=> q j /HFV [v0 [w0 [H1 [H2 H3]]]]; exists v0, w0; do 2 (split => //).
  exact: vrelW_mono H3.
split => //.
split; first by move=> j /Hacc; exact: wle_nth.
split => //.
split; last exact: cofix_block_sto Hs Hbl.
case: Hat => [->|[r [w [E [Hu Hr]]]]]; first by left.
by right; exists r, w; split => //; split => //; exact: vrelW_mono Hr.
Qed.

Lemma cell_okW_mono W W' σ σ' v cl :
  wle W W' -> sto_le σ σ' -> cell_okW W σ v cl -> cell_okW W' σ' v cl.
Proof. by move=> Hle Hs [H|H]; [left; exact: cofix_cellW_mono H|right]. Qed.

(** The store invariant is kept by the three ways the store changes:
    the world grows with a new cell (ACCUMULATE on a cofixpoint
    accumulator, and CLOSURECOFIX cell by cell: there the cells of the
    block refer to each other, hence the invariant of the new cells is
    asked in the final world), and the atom of a cell is overwritten
    (SETFIELD). *)
Lemma vrel_ret W extras v w : vrelW W v w -> retrelW W extras v w.
Proof. by case: extras. Qed.

Lemma frel_vrel W σ v w : frelW W σ v w -> L.is_cofix v = false -> vrelW W v w.
Proof.
move=> + Hv => -[//|[cl [f [[md [ρ [defs [i [args [lbls [FVT [fvs [tcs [l0 [lb [E _]]]]]]]]]]]] _]]]].
by move: Hv; rw E.
Qed.

Lemma frelW_mono W W' σ σ' v w : wle W W' -> sto_le σ σ' -> frelW W σ v w -> frelW W' σ' v w.
Proof.
move=> Hle Hs [H|[cl [f [H1 H2]]]]; first by left; exact: vrelW_mono H.
by right; exists cl, f; split => //; exact: cofix_cellW_mono H1.
Qed.

Lemma retrelW_mono W W' extras v w : wle W W' -> retrelW W extras v w -> retrelW W' extras v w.
Proof. by case: extras => [|? ?] Hle //; exact: vrelW_mono. Qed.

#[local] Hint Extern 0 (retrelW _ _ _ _) => solve [apply vrel_ret; assumption] : core.
#[local] Hint Extern 0 (frelW _ _ _ _) => solve [left; assumption] : core.

Lemma store_invW_app W σ Wn σn :
  store_invW W σ -> Forall2 (cell_okW (W ++ Wn) (σ ++ σn)) Wn σn -> store_invW (W ++ Wn) (σ ++ σn).
Proof.
move=> H Hn; apply: Forall2_app => //.
have Hm : forall v cl, cell_okW W σ v cl -> cell_okW (W ++ Wn) (σ ++ σn) v cl.
  by move=> v cl; apply: cell_okW_mono; [exists Wn|exact: sto_le_app].
exact: List.Forall2_impl Hm _ _ H.
Qed.

(** The memoisation: the new atom keeps the closure ([sto_le_set]). *)
Lemma store_invW_set W σ l a v cl σ' :
  store_invW W σ -> nth_error W l = Some v -> nth_error σ l = Some cl ->
  atom_clos a = atom_clos (cell_atom cl) ->
  cell_okW W σ' v (mkCell a (cell_args cl)) -> set_atom σ l a = Some σ' -> store_invW W σ'.
Proof.
move=> H Hv Hcl Ha Hok Hset.
have Hs := sto_le_set _ _ _ _ _ Hcl Ha Hset.
move: Hset Hok; rw /set_atom Hcl => -[Eσ]; rw -Eσ => Hok.
apply: Forall2_set _ Hv Hok.
apply: List.Forall2_impl _ _ _ H => v0 cl0; apply: cell_okW_mono; first exact: wle_refl.
by rw Eσ.
Qed.

Lemma store_invW_length W σ : store_invW W σ -> #|W| = #|σ|.
Proof. exact: Forall2_length. Qed.

Lemma store_invW_nth W σ l v :
  store_invW W σ -> nth_error W l = Some v -> exists cl, nth_error σ l = Some cl /\ cell_okW W σ v cl.
Proof.
exact: Forall2_nth_error_Some. Qed.

(** ** The current world

    The facts that involve one world only are stated in a section of
    their own, for a world [W]: the simulation, which follows it, uses
    them in the worlds the sub-evaluations reach. *)
Local Notation "x <- m ;; k" := (bind m (fun x => k))
  (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (bind m (fun x => let p := x in k))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k))
  (at level 61, right associativity).

(** The leading pops of [cont] pop words of the current function: they
    leave the pending arguments on the stack. *)
Definition pops_ok (cont : bytecodes) (R : regs) : Prop :=
  npops cont <= #|r_sp R| /\ npops cont + r_extra R <= #|r_sp R| + off.

Lemma pops0 cont R : ~~ pop_head cont -> rpend off R -> pops_ok cont R.
Proof. by move=> H HR; rw /pops_ok npops_nopop //; split; [lia|exact: HR]. Qed.

#[local] Abbreviation code_at := (matchk_at (off:=off) ge c gd lpos).

(** [SimEmit.pend_core], with the environments, continuations and stack
    shapes of the context. *)
Ltac pend :=
  pend_subst;
  repeat match goal with
  | H : env_relW _ _ _ _ _ _ |- _ => destruct H as [H _]; regs_in H
  | H : pops_ok _ _ |- _ => destruct H as [_ H]; regs_in H
  | H : stack_shape _ _ _ _ _ _ _ |- _ => destruct H as [? [? [? ?]]]
  end; pend_core.
Ltac gsafe := eapply gdyn_safe; [eassumption|reflexivity|pend].
Ltac at_code := apply: matchk_at; [done|pend].

Section World.
Variable W : world.

#[local] Abbreviation vrel := (vrelW W).
#[local] Abbreviation arel := (arelW W).
#[local] Abbreviation cell_ok := (cell_okW W).
#[local] Abbreviation store_inv := (store_invW W).
#[local] Abbreviation const_slots := (const_slotsW W).
#[local] Abbreviation rec_rel := (rec_relW W).
#[local] Abbreviation env_rel := (env_relW W).
#[local] Abbreviation fv_rel := (fv_relW W).
#[local] Abbreviation done_ret := (done_retW W).
#[local] Abbreviation PostN := (PostNW W).
#[local] Abbreviation Post := (PostW W).
#[local] Abbreviation P_eval := (P_evalW W).
#[local] Abbreviation P_args := (P_argsW W).
#[local] Abbreviation P_apply := (P_applyW W).
#[local] Abbreviation P_force := (P_forceW W).

(** ** Returning *)

Lemma drop_app n L X : n <= #|L| -> drop n (L ++ X) = Some (skipn n L ++ X).
Proof.
move=> H; rw /drop length_app.
have -> : (n <=? #|L| + #|X|) = true by apply/Nat.leb_le; lia.
by rw skipn_app (_ : n - #|L| = 0) //; lia.
Qed.

Lemma pop_frame_frame ra e x rest : pop_frame (frame ra e x ++ rest) = Some (ra, e, x, rest).
Proof. by []. Qed.

Lemma ret_step pc n p sp accu env extras ra e x rest σ :
  decode c pc = Some (Ireturn n, p) ->
  drop n sp = Some (map SVal extras ++ frame ra e x ++ rest) ->
  (extras <> [] -> exists cp, code_val accu = Some cp) ->
  step_rel c gd (mkState pc sp accu env #|extras| σ) (Continue (raw_ret accu extras ra e x rest σ)).
Proof.
move=> Hd Hdr Hf; case: extras Hdr Hf => [|w ws] Hdr Hf.
- by apply: SR_return Hd Hdr (pop_frame_frame _ _ _ _).
- have [cp Hcp] := Hf ltac:(discriminate).
  rw /raw_ret /entry /= Nat.sub_0_r Hcp.
  by apply: SR_return_apply Hd Hdr _.
Qed.

Definition clos_val (v : value) : Prop := exists cp, code_val v = Some cp.

Lemma matchk_store k s R : matchk k s R -> st_store s = r_store R.
Proof.
move=> [pre [q [R0 [_ [_ [_ [_ [Hse [[_ [_ [_ [_ <-]]]] _]]]]]]]]].
by rw (sexec_store _ _ _ _ Hse).
Qed.

Lemma ret_exec cont s R k extras ra e x rest :
  matchk cont s R -> ret_drop cont = Some k -> stack_shape k R extras ra e x rest ->
  (extras <> [] -> clos_val (r_accu R)) ->
  star s (raw_ret (r_accu R) extras ra e x rest (r_store R)).
Proof.
elim: cont s R k => [|i cont IH] s R k //.
case: i => //=.
- (* Klabel *)
  move=> l Hm Hk Hsh Hf; have [q [_ [_ Hm']]] := matchk_label _ _ _ _ _ _ _ _ Hm.
  exact: IH Hm' Hk Hsh Hf.
- (* Kpop *)
  move=> m Hm; case Hk': (ret_drop cont) => [k'|] //= [<-] [L [Esp [HL Hx]]] Hf.
  have Hdr := drop_app m L (map SVal extras ++ frame ra e x ++ rest) ltac:(lia).
  rw -Esp in Hdr.
  have [s' [Hs Hm']] := advance_pend _ _ _ _ _ _ _ _ _ Hm erefl
    (ltac:(by rw /= Hdr) : sexec1 (Kpop m) R = Some (set_sp R _))
    ltac:(rw /rpend /= Hx !length_app length_map; lia).
  apply: star_trans Hs _.
  apply: (IH _ _ _ Hm' Hk') => //.
  exists (skipn m L); split => //; split => //; rw length_skipn; lia.
- (* Kreturn *)
  move=> n Hm [<-] [L [Esp [HL Hx]]] Hf.
  have [q [Es Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm erefl.
  have [Hd _] := decode_instr ge c gd lpos (Kreturn n) _ q _ erefl erefl Hpl.
  apply: star_one; last by rw Es; gsafe.
  rw Es /at_pc Hx; apply: ret_step Hd _ Hf.
  by rw Esp -HL drop_app // skipn_all.
- (* Kjump *)
  move=> Hm [<-] [L [Esp [HL Hx]]] Hf.
  have [q [n [p [Hpc [Hd [Hdr [Ha [He Hx']]]]]]]] := matchk_jump _ _ _ _ _ _ _ Hm.
  apply: star_one; last by rw -[s]at_pc_regs_of Hpc; gsafe.
  rw -[s]at_pc_regs_of Hpc /at_pc /= Ha He Hx' Hx (matchk_store _ _ _ Hm).
  apply: ret_step Hd _ Hf; rw Hdr Esp.
  by case: L HL {Esp} => // _.
Qed.

Lemma norm_star s s' : norm s s' -> Machine.star c gd s s'.
Proof.
rw /norm; case: (decode c (st_pc s)) => [[i p]|]; last by move=> ->; apply: Machine.star_refl.
case: i => *; first [by subst; apply: Machine.star_refl | by apply: Machine.step_star].
Qed.

(** ** Entering functions *)

(** The code at [q] is not RESTART or ACCUMULATE: [norm] does not move. *)
Definition plain (q : Z) : Prop :=
  match decode c (Cpos q) with Some (Irestart, _) | Some (Iaccumulate, _) => False | _ => True end.

Lemma norm_plain s s' q : st_pc s = Cpos q -> plain q -> norm s s' -> s' = s.
Proof.
move=> Hpc; rw /norm /plain Hpc; case: (decode c (Cpos q)) => [[i p]|] //.
by case: i.
Qed.

Lemma norm_plain_refl s q : st_pc s = Cpos q -> plain q -> norm s s.
Proof.
move=> Hpc; rw /norm /plain Hpc; case: (decode c (Cpos q)) => [[i p]|] //.
by case: i.
Qed.

Lemma plain_decode q d p : decode c (Cpos q) = Some (d, p) -> d <> Irestart -> d <> Iaccumulate ->
  plain q.
Proof. by rw /plain => ->; case: d. Qed.

Lemma grab_plain q w p : decode c (Cpos q) = Some (grab_instr w, p) -> plain q.
Proof. by move=> H; apply: plain_decode H _ _; rw /grab_instr; case: (w <? 0)%Z. Qed.

(** The layout of a function's code segment. *)
Lemma add_grab_layout n lbl X q :
  placed q (emit_code (add_grab n lbl X)) ->
  (n = 1 -> placed (lpos lbl) (emit_code X)) /\
  (n <> 1 -> decode c (Cpos (lpos lbl - 1)) = Some (Irestart, lpos lbl) /\
             decode c (Cpos (lpos lbl)) = Some (grab_instr (Z.of_nat n - 1), (lpos lbl + 2)%Z) /\
             placed (lpos lbl + 2) (emit_code X)).
Proof.
rw /add_grab; case: Nat.eqb_spec => [->|Hn]; cbv beta iota => Hpl.
  by split => // _; move: Hpl; rw emit_code_step /= => -[->].
split => // _.
move: Hpl; rw emit_code_step step1_ctrl // => Hpl.
have [Hd1 Hpl1] := decode_instr ge c gd lpos Krestart _ q _ erefl erefl Hpl.
have E1 : step1 (Klabel lbl :: Kgrab (Z.of_nat n - 1) :: X) =
  ([Ldef lbl], Kgrab (Z.of_nat n - 1) :: X) by [].
move: Hpl1; rw emit_code_step E1 => /placed_app [[El _] Hpl2].
have Eq1 : (q + isize (emit_instr Krestart) + isize [Ldef lbl] = lpos lbl)%Z.
  by rw El; cbn [isize item_size]; lia.
rw Eq1 emit_code_step step1_ctrl // in Hpl2.
have [Hd2 Hpl3] := decode_instr ge c gd lpos (Kgrab (Z.of_nat n - 1)) _ (lpos lbl) _ erefl erefl Hpl2.
have Eq : q = (lpos lbl - 1)%Z by rw El; cbn [isize item_size emit_instr Zn]; lia.
split; first by rw -Eq Hd1 El; congr (Some (_, _)); cbn [isize item_size emit_instr Zn]; lia.
have Eq2 : (lpos lbl + isize (emit_instr (Kgrab (Z.of_nat n - 1))) = lpos lbl + 2)%Z.
  by cbn [isize item_size emit_instr Zn]; lia.
by rw Eq2 in Hd2 Hpl3.
Qed.

(** One control instruction, and one label, at the start of placed code. *)
Lemma placed_ctrl i k q d :
  placed q (emit_code (i :: k)) -> ctrl i -> dinstr lpos i = Some d -> instr_ok i ->
  decode c (Cpos q) = Some (d, (q + isize (emit_instr i))%Z) /\
  placed (q + isize (emit_instr i)) (emit_code k).
Proof.
move=> Hpl Hc Hd Hok; move: Hpl; rw emit_code_step step1_ctrl // => Hpl.
exact: decode_instr Hd Hok Hpl.
Qed.

Lemma placed_lbl l k q : placed q (emit_code (Klabel l :: k)) -> lpos l = q /\ placed q (emit_code k).
Proof. by rw emit_code_step. Qed.

(** The layout of the code segment of a function of a block of
    fixpoints ([add_grabrec]): GRABREC at the label, the RESTART after it
    at [lpos lbl + 2], the body proper at [lpos lbl + 3] (after GRAB when
    the arity is not 1); for an arity other than 1, a RESTART before the
    label. *)
Lemma add_grabrec_layout r N lbl X q :
  placed q (emit_code (add_grabrec r N lbl X)) ->
  decode c (Cpos (lpos lbl)) = Some (Igrabrec r, (lpos lbl + 2)%Z) /\
  decode c (Cpos (lpos lbl + 2)) = Some (Irestart, (lpos lbl + 3)%Z) /\
  ((N = 1 /\ r = 0 /\ placed (lpos lbl + 3) (emit_code X)) \/
   (decode c (Cpos (lpos lbl - 1)) = Some (Irestart, lpos lbl) /\
    decode c (Cpos (lpos lbl + 3)) = Some (grab_instr (Z.of_nat N - 1), (lpos lbl + 5)%Z) /\
    placed (lpos lbl + 5) (emit_code X))).
Proof.
rw /add_grabrec => Hpl.
have S1 : isize (emit_instr Krestart) = 1%Z by [].
have S2 : forall n, isize (emit_instr (Kgrabrec n)) = 2%Z by [].
have S3 : forall n, isize (emit_instr (Kgrab n)) = 2%Z by [].
case E: ((N =? 1) && (r <? N)).
- move: E => /andP [/Nat.eqb_eq EN /Nat.ltb_lt Hr]; subst N.
  have Er : r = 0 by lia.
  subst r.
  move: Hpl => /placed_lbl [El Hpl]; subst q.
  have [Hd1 Hpl1] := placed_ctrl _ _ _ _ Hpl erefl erefl erefl.
  rw S2 in Hd1 Hpl1.
  have [Hd2 Hpl2] := placed_ctrl _ _ _ _ Hpl1 erefl erefl erefl.
  rw S1 (_ : (lpos lbl + 2 + 1 = lpos lbl + 3)%Z) in Hd2 Hpl2; first lia.
  by do 2 (split => //); left.
- rw E in Hpl.
  have [Hd0 Hpl0] := placed_ctrl _ _ _ _ Hpl erefl erefl erefl.
  move: Hpl0 => /placed_lbl [El Hpl0].
  rw S1 in El Hd0 Hpl0; rw -El in Hd0 Hpl0.
  have Eq : q = (lpos lbl - 1)%Z by lia.
  have [Hd1 Hpl1] := placed_ctrl _ _ _ _ Hpl0 erefl erefl erefl.
  rw S2 in Hd1 Hpl1.
  have [Hd2 Hpl2] := placed_ctrl _ _ _ _ Hpl1 erefl erefl erefl.
  rw S1 (_ : (lpos lbl + 2 + 1 = lpos lbl + 3)%Z) in Hd2 Hpl2; first lia.
  have [Hd3 Hpl3] := placed_ctrl _ _ _ _ Hpl2 erefl erefl erefl.
  rw S3 (_ : (lpos lbl + 3 + 2 = lpos lbl + 5)%Z) in Hd3 Hpl3; first lia.
  by rw -Eq; do 2 (split => //); right.
Qed.

(** A state at the code of [ensure_stack_capacity mx body] reaches the
    body. *)
Lemma ens_step q mx body R :
  placed q (emit_code (ensure_stack_capacity mx body)) -> rpend off R ->
  exists s', star (at_pc (Cpos q) R) s' /\ matchk body s' R.
Proof.
rw /ensure_stack_capacity; case: Nat.ltb => Hpl Hpd; last by exists (at_pc (Cpos q) R); split;
  [apply: star_refl|apply: matchk_at].
move: Hpl; rw emit_code_step step1_ctrl // => Hpl.
have [Hd Hq] := decode_instr ge c gd lpos (Kensurestackcapacity _) _ q _ erefl erefl Hpl.
eexists; split; last by apply: matchk_at; [exact: Hq|exact: Hpd].
apply: star_one; first by apply: SR_ensurestackcapacity Hd.
by eapply gdyn_safe; [exact: Hd| |exact: Hpd].
Qed.

(** CLOSUREREC decodes to [Iclosurerec] (or not at all). *)
Lemma plain_closurerec q : fetch c q = Some (op CLOSUREREC) -> plain q.
Proof.
move=> Hf; rw /plain /decode Hf opcode_of_word_op /=.
case: (fetch_count c _) => [n1|] //=; case: (fetch_count c _) => [n2|] //=.
case: (fetch_count c _) => [n3|] //=; case: (fetch_labels c _ _ _) => [l1|] //=.
by case: (fetch_labels c _ _ _) => [l2|].
Qed.

(** CLOSURECOFIX decodes to [Iclosurecofix] (or not at all). *)
Lemma plain_closurecofix q : fetch c q = Some (op CLOSURECOFIX) -> plain q.
Proof.
move=> Hf; rw /plain /decode Hf opcode_of_word_op /=.
case: (fetch_count c _) => [n1|] //=; case: (fetch_count c _) => [n2|] //=.
case: (fetch_count c _) => [n3|] //=; case: (fetch_labels c _ _ _) => [l1|] //=.
by case: (fetch_labels c _ _ _) => [l2|].
Qed.

Lemma entry_decode i k q : entry_instr i -> placed q (emit_code (i :: k)) -> plain q.
Proof.
move=> Hi; rw emit_code_step.
case Eg: (if i is Kgetglobal _ then true else false).
  (* a global constant: GETGLOBAL *)
  case: i Hi Eg => // kn _ _ /placed_app [Hpl _].
  have [id [_ Hd]] := decode_getglobal ge c gd lpos _ _ Hpl.
  exact: plain_decode Hd _ _.
have [[cs [Ei Hcs]]|Hnc] : (exists cs, i = Kconst cs /\
      match cs with Const_b0 _ => False | _ => True end) \/
    (forall cs, i = Kconst cs -> exists t, cs = Const_b0 t).
  clear Eg; case: i {Hi} => //; try by (right => ? ?; discriminate).
  case=> [t|s0|ind|v|ui|uu|bs];
    [right => cs [<-]; by exists t|left; by eexists|left; by eexists|left; by eexists
    |left; by eexists|left; by eexists|left; by eexists].
- (* a constant in the global data: GETGLOBAL *)
  subst i; case: cs Hcs {Hi} => // [s0|ind|v|ui|uu|bs] _ /placed_app [Hpl _].
  all: have [id [_ Hd]] := decode_getglobal ge c gd lpos _ _ Hpl.
  all: exact: plain_decode Hd _ _.
- case Ecr: (if i is Kclosurerec _ _ _ _ then true else false).
    case: i Hi Hnc Ecr Eg => // nfv init lt lb _ _ _ _.
    rw step1_ctrl // => /placed_app [Hpl _].
    by apply: plain_closurerec; move: Hpl; cbn [emit_instr app placed] => -[].
  case Ecc: (if i is Kclosurecofix _ _ _ _ then true else false).
    case: i Hi Hnc Ecr Ecc Eg => // nfv init lt lb _ _ _ _ _.
    rw step1_ctrl // => /placed_app [Hpl _].
    by apply: plain_closurecofix; move: Hpl; cbn [emit_instr app placed] => -[].
  have [d Hd] : exists d, dinstr lpos i = Some d /\ instr_ok i /\
      (step1 (i :: k)).1 = emit_instr i /\ d <> Irestart /\ d <> Iaccumulate.
    destruct i; try (by []); try (by discriminate Eg); try (by discriminate Ecc);
      try (eexists; by repeat split).
    case: c0 Hi Hnc => [k'|s0|ind|v|ui|uu|bs] /= Hk Hnc;
      [by eexists; repeat split => //; rw /= ?Hk
      |by case: (Hnc _ erefl) => ?|by case: (Hnc _ erefl) => ?
      |by case: (Hnc _ erefl) => ?|by case: (Hnc _ erefl) => ?|by case: (Hnc _ erefl) => ?
      |by case: (Hnc _ erefl) => ?].
  move: Hd => [Hd [Hok [E [N1 N2]]]]; rw E => Hpl.
  have [Hd' _] := decode_instr ge c gd lpos i d q _ Hd Hok Hpl.
  exact: plain_decode Hd' N1 N2.
Qed.

(** The code at a closure's code pointer is never RESTART or ACCUMULATE. *)
Lemma fun_entry_decode {md} n b lbl FVT m :
  fun_code md n b lbl FVT -> wf_lamM md (n + m) b -> plain (lpos lbl).
Proof.
move=> [st [body [st' [mx [_ [Hc [_ [[q Hpl] _]]]]]]]] Hwf.
have [H1 H2] := add_grab_layout _ _ _ _ Hpl.
case: (Nat.eq_dec n 1) => [En|Hn].
- have {}Hpl := H1 En; move: Hpl; rw /ensure_stack_capacity; case: Nat.ltb => Hpl.
  + move: Hpl; rw emit_code_step step1_ctrl // => Hpl.
    have [Hd _] := decode_instr ge c gd lpos (Kensurestackcapacity _) _ _ _ erefl erefl Hpl.
    exact: plain_decode Hd _ _.
  + have [i [k [Eb Hi]]] := compile_lam_head _ _ (comp_env_fun n) _ _ _ _ _ _ isT Hwf Hc.
    by rw Eb in Hpl; apply: entry_decode Hi Hpl.
- have [_ [Hd _]] := H2 Hn.
  exact: grab_plain Hd.
Qed.

(** ** Blocks of mutually recursive closures *)

(** The number of functions of a block, written as a 32-bit word of the
    code by [vmemitcodes.ml] ([out_int], 322-323, 493), is below [2 ^ 31]
    ([SimCompile.wf_lam]). *)
Lemma wf_fix_size {md} n i defs : wf_lamM md n (Lfix i defs) -> (Z.of_nat #|defs| < 2 ^ 31)%Z.
Proof. by move=> /= /andP [_ /Z.ltb_lt]. Qed.

Lemma wf_fix_init {md} n i defs : wf_lamM md n (Lfix i defs) -> i < #|defs|.
Proof. by move=> /= /andP [/andP [/Nat.ltb_lt]]. Qed.

Lemma wf_fix_other {md} n i j defs : wf_lamM md n (Lfix i defs) -> j < #|defs| -> wf_lamM md n (Lfix j defs).
Proof. by move=> /= /andP [/andP [_ H] H'] /Nat.ltb_lt ->; rw H H'. Qed.

Lemma wf_fix_def {md} n i defs j d :
  wf_lamM md n (Lfix i defs) -> nth_error defs j = Some d ->
  exists ids b, decompose_Llam (lf_body d) = (ids, b) /\
    wf_lamM md (#|ids| + (#|defs| + n)) b.
Proof.
move=> Hwf Hd; move: Hwf => /= /andP [/andP [_ /forallb_forall H] _].
have /andP [_ Hb] := H _ (nth_error_In _ _ Hd).
case Eb: (decompose_Llam (lf_body d)) => [ids b].
by exists ids, b; split => //; apply: wf_lam_decompose Hb Eb.
Qed.

Lemma fixv_code_val lbls fvs tcs i l :
  nth_error lbls i = Some l -> code_val (fixv lbls fvs tcs i) = Some (Cpos (lpos l)).
Proof. by move=> Hl; rw /fixv /code_val !nth_error_map Hl. Qed.

(** Field 1 of a function of the block: the offset from its code pointer
    to the environment of the block. *)
Lemma fixv_info lbls fvs tcs i :
  i < #|lbls| -> field (fixv lbls fvs tcs i) 1 = Some (Vint (int_of_nat ((#|lbls| - i) * 3 - 1))).
Proof.
move=> Hi; rw /fixv /field /rec_field !length_map.
have -> : (3 * i + 1 <? 3 * #|lbls| - 1) = true by apply/Nat.ltb_lt; lia.
have Em : (3 * i + 1) mod 3 = 1.
  by rw (_ : 3 * i + 1 = 1 + i * 3); [lia|rw Nat.Div0.mod_add].
have Ed : (3 * i + 1) / 3 = i.
  by rw (_ : 3 * i + 1 = 1 + i * 3); [lia|rw Nat.div_add].
by rw Em Ed.
Qed.

(** The fields of the environment of the block, from the last function. *)
Lemma fixv_field_env lbls fvs tcs q :
  0 < #|lbls| -> field (fixv lbls fvs tcs (#|lbls| - 1)) (2 + q) = nth_error (fvs ++ [Vcodes tcs]) q.
Proof.
move=> Hn; rw /fixv /field /rec_field !length_map.
have -> : (3 * (#|lbls| - 1) + (2 + q) <? 3 * #|lbls| - 1) = false by apply/Nat.ltb_ge; lia.
by rw (_ : 3 * (#|lbls| - 1) + (2 + q) - (3 * #|lbls| - 1) = q); first lia.
Qed.

(** OFFSETCLOSURE [k] from the function [i] of the block: the function
    [i - k]. *)
Lemma fixv_offset lbls fvs tcs i k :
  i < #|lbls| -> k <= i ->
  offset_closure (fixv lbls fvs tcs i) (closure_ofs k) = Some (fixv lbls fvs tcs (i - k)).
Proof.
move=> Hi Hk; rw /offset_closure /closure_ofs.
case: (Z.eqb_spec (-3 * Z.of_nat k) 0) => Hk0.
  by rw (_ : k = 0); [lia|rw Nat.sub_0_r].
rw /fixv !length_map.
have E3 : (-3 * Z.of_nat k = - Z.of_nat k * 3)%Z by lia.
rw E3 Z_div_mult_full // Z_mod_mult /=.
have -> : (0 <=? Z.of_nat i + - Z.of_nat k)%Z = true by apply/Z.leb_le; lia.
have -> : (Z.of_nat i + - Z.of_nat k <? Z.of_nat #|lbls|)%Z = true by apply/Z.ltb_lt; lia.
by rw /= (_ : Z.to_nat (Z.of_nat i + - Z.of_nat k) = i - k); first lia.
Qed.

(** The same for any block of mutually recursive closures (the copy of
    [mk_fix_body], whose code pointers are MAKEACCU fragments). *)
Lemma vinfix_field_env cps env q :
  0 < #|cps| -> field (Vinfix cps env (#|cps| - 1)) (2 + q) = nth_error env q.
Proof.
move=> Hn; rw /field /rec_field.
have -> : (3 * (#|cps| - 1) + (2 + q) <? 3 * #|cps| - 1) = false by apply/Nat.ltb_ge; lia.
by rw (_ : 3 * (#|cps| - 1) + (2 + q) - (3 * #|cps| - 1) = q); first lia.
Qed.

Lemma vinfix_offset cps env i k :
  i < #|cps| -> k <= i ->
  offset_closure (Vinfix cps env i) (closure_ofs k) = Some (Vinfix cps env (i - k)).
Proof.
move=> Hi Hk; rw /offset_closure /closure_ofs.
case: (Z.eqb_spec (-3 * Z.of_nat k) 0) => Hk0.
  by rw (_ : k = 0); [lia|rw Nat.sub_0_r].
have E3 : (-3 * Z.of_nat k = - Z.of_nat k * 3)%Z by lia.
rw E3 Z_div_mult_full // Z_mod_mult /=.
have -> : (0 <=? Z.of_nat i + - Z.of_nat k)%Z = true by apply/Z.leb_le; lia.
have -> : (Z.of_nat i + - Z.of_nat k <? Z.of_nat #|cps|)%Z = true by apply/Z.ltb_lt; lia.
by rw /= (_ : Z.to_nat (Z.of_nat i + - Z.of_nat k) = i - k); first lia.
Qed.

Lemma slot_env_length k n : #|slot_env k n| = n.
Proof. by rw /slot_env List.length_rev length_map length_seq. Qed.

Lemma slot_env_nth k n j :
  j < n -> nth_error (slot_env k n) j = Some (L.Vaccu (L.Arel (k + (n - 1 - j))) []).
Proof.
move=> Hj; rw /slot_env List.nth_error_rev length_map length_seq.
have -> : (j <? n) = true by apply/Nat.ltb_lt.
rw nth_error_map nth_error_seq; case: Nat.ltb_spec => H /=; last lia.
by do 4 f_equal; lia.
Qed.

(** GRABREC moves the environment to the last function of the block. *)
Lemma fixv_grabrec lbls fvs tcs i :
  i < #|lbls| ->
  offset_closure (fixv lbls fvs tcs i) (Z.of_nat ((#|lbls| - i) * 3 - 1) - 2) =
  Some (fixv lbls fvs tcs (#|lbls| - 1)).
Proof.
move=> Hi; rw /offset_closure.
case: (Z.eqb_spec (Z.of_nat ((#|lbls| - i) * 3 - 1) - 2) 0) => H0.
  by rw (_ : #|lbls| - 1 = i); first lia.
rw /fixv !length_map.
have E3 : (Z.of_nat ((#|lbls| - i) * 3 - 1) - 2 = Z.of_nat (#|lbls| - 1 - i) * 3)%Z by lia.
rw E3 Z_div_mult_full // Z_mod_mult /=.
have -> : (0 <=? Z.of_nat i + Z.of_nat (#|lbls| - 1 - i))%Z = true by apply/Z.leb_le; lia.
have -> : (Z.of_nat i + Z.of_nat (#|lbls| - 1 - i) <? Z.of_nat #|lbls|)%Z = true.
  by apply/Z.ltb_lt; lia.
by rw /= (_ : Z.to_nat (Z.of_nat i + Z.of_nat (#|lbls| - 1 - i)) = #|lbls| - 1); first lia.
Qed.

(** The layout of the code of the function [i] of a block. *)
Lemma fix_layout {md} defs lbls tcs FVT i d :
  fix_code md defs lbls tcs FVT -> nth_error defs i = Some d -> forall ρn, wf_lamM md ρn (Lfix i defs) ->
  exists ids b l, decompose_Llam (lf_body d) = (ids, b) /\ nth_error lbls i = Some l /\
    decode c (Cpos (lpos l)) = Some (Igrabrec (lf_rarg d), (lpos l + 2)%Z) /\
    decode c (Cpos (lpos l + 2)) = Some (Irestart, (lpos l + 3)%Z) /\
    (0 < lf_rarg d -> decode c (Cpos (lpos l - 1)) = Some (Irestart, lpos l)).
Proof.
move=> [_ [_ [Hall _]]] Hd ρn Hwf.
have [ids [b [l [st [body [st' [mx [Eb [Hl [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd.
have [H1 [H2 H3]] := add_grabrec_layout _ _ _ _ _ Hpl.
exists ids, b, l; do 4 (split => //).
by move=> Hr; case: H3 => [[_ [Er _]]|[H4 _]] //; lia.
Qed.

Lemma fix_code_lbl {md} defs lbls tcs FVT i :
  fix_code md defs lbls tcs FVT -> i < #|defs| ->
  exists d l, nth_error defs i = Some d /\ nth_error lbls i = Some l.
Proof.
move=> [Hlen _] Hi.
case Ed: (nth_error defs i) => [d|]; last by move/nth_error_None: Ed; lia.
case El: (nth_error lbls i) => [l|]; last by move/nth_error_None: El; lia.
by exists d, l.
Qed.

Lemma add_grab_word n lbl X q :
  placed q (emit_code (add_grab n lbl X)) -> n <> 1 -> fetch c (lpos lbl + 1) = Some (Z.of_nat n - 1)%Z.
Proof.
move=> Hpl /Nat.eqb_neq Hn; move: Hpl; rw /add_grab Hn.
rw emit_code_step step1_ctrl // => /placed_app [H1 H2].
have E1 : step1 (Klabel lbl :: Kgrab (Z.of_nat n - 1) :: X) =
  ([Ldef lbl], Kgrab (Z.of_nat n - 1) :: X) by [].
move: H2; rw emit_code_step E1 => /placed_app [[El _] H2].
move: H2; rw emit_code_step step1_ctrl // => /placed_app [H2 _].
move: H1 H2 El; cbn [fst emit_instr SimEmit.placed isize item_size].
move=> _ -[_ [H3 _]] El.
by match type of H3 with fetch c ?a = _ => replace (lpos lbl + 1)%Z with a by lia end.
Qed.

(** The code of the body of the cofixpoint [i] of a block with
    parameters: the RESTART before its label, its GRAB [#|ids|], and the
    body compiled in [comp_env_cofix] at depth [#|ids| + 1] (the self
    accumulator is on top of the arguments). *)
Lemma cofix_body_layout {md} defs lbls tcs FVT i ty bd ids b lb :
  cofix_code md defs lbls tcs FVT -> nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  nth_error lbls i = Some lb -> ids <> [] ->
  exists st body st' mx,
    fv_ok st /\
    compile_lam (gmode md) (comp_env_cofix #|defs| #|ids|) b (#|ids| + 1) (cont_cofix #|ids|) st = (body, st') /\
    is_prefix (rev (fv_rev (cs_fv st'))) FVT /\ Funs (cs_funs st') /\
    decode c (Cpos (lpos lb - 1)) = Some (Irestart, lpos lb) /\
    decode c (Cpos (lpos lb)) = Some (Igrab #|ids|, (lpos lb + 2)%Z) /\
    placed (lpos lb + 2) (emit_code (ensure_stack_capacity mx body)) /\
    fetch c (lpos lb + 1) = Some (Z.of_nat #|ids|).
Proof.
move=> [_ [_ [Hbodies _]]] Hd Hb Hl Hne.
have [ids' [b' [lb' [st [body [st' [mx [Hb' [Hl' [Hok [Hcomp [Hpre [Hfuns [q Hpl]]]]]]]]]]]]]] :=
  Hbodies _ _ _ Hd.
rw Hb in Hb'; case: Hb' => ? ?; subst ids' b'.
rw Hl in Hl'; case: Hl' => ?; subst lb'.
have [_ H2] := add_grab_layout _ _ _ _ Hpl.
have Hn : #|ids| + 1 <> 1 by case: (ids) Hne => //= *; lia.
have [Hd1 [Hd2 Hpl2]] := H2 Hn.
exists st, body, st', mx; do 5 (split => //); split.
  by rw (_ : #|ids| + 1 = S #|ids|) ?grab_instr_pos in Hd2; first lia.
split => //; rw (add_grab_word _ _ _ _ Hpl Hn); congr Some; lia.
Qed.

(** The arguments of a cofixpoint forced in L1 fill the arity of its
    body ([L.force_cofix]): there are none, or as many as the operand of
    the GRAB of the compiled body ([Dyn.co_args_code]). *)
Lemma cofix_args_code {md} defs lbls tcs FVT i ty bd ids b lb (args : list value) :
  cofix_code md defs lbls tcs FVT -> nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  nth_error lbls i = Some lb -> #|args| = #|ids| ->
  args = [] \/ exists q, fetch c q = Some (Z.of_nat #|args|).
Proof.
move=> Hcc Hd Hb Hl Hlen.
case: ids Hb Hlen => [|id ids] Hb Hlen; first by left; case: args Hlen.
right.
have [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hf]]]]]]]]]]] :=
  cofix_body_layout _ _ _ _ _ _ _ _ _ _ Hcc Hd Hb Hl ltac:(by []).
by exists (lpos lb + 1)%Z; rw Hlen.
Qed.

Lemma vrel_code_val v w : vrel v w -> is_fun v -> exists cp, code_val w = Some cp.
Proof.
case=> //=; try by eexists.
- move=> md ρ defs i lbls FVT fvs tcs Hfc Hmo Hwf _ Huf _.
  have [d [l [_ Hl]]] := fix_code_lbl _ _ _ _ _ Hfc (wf_fix_init _ _ _ Hwf).
  by exists (Cpos (lpos l)); apply: fixv_code_val.
- by move=> n cps env j p q _ _ Hj _ _; exists (Cpos p).
Qed.

Lemma norm_entry v w a args ra e x rest σ :
  vrel v w -> is_fun v -> args <> [] -> store_inv σ ->
  exists s', norm (entry a w args (frame ra e x ++ rest) σ) s'.
Proof.
move=> Hv Hf Ha Hσ; case: Hv Hf => //.
- move=> md ρ n b lbl FVT fvs Hfc Hmo Hwf _ Huf _.
  exists (entry a (Vclos (Cpos (lpos lbl)) closure_info fvs) args (frame ra e x ++ rest) σ).
  by apply: (norm_plain_refl _ _ _ (fun_entry_decode _ _ _ _ _ Hfc Hwf)).
- move=> md ρ n b vs lbl FVT fvs ws /pfun_code_placed [[q [? Hpl]] Hn]
    Hmo Hwf Hn0 Hvs _ Huf _ _.
  have [_ H2] := add_grab_layout _ _ _ _ Hpl.
  have Hlen : #|vs| <> 0 by case: (vs) Hvs.
  have [Hd _] := H2 ltac:(lia).
  rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos lbl - 1)) // Hd; cbv beta iota.
  eexists; apply: SR_restart Hd.
- move=> a1 args0 wa ws _ _ _.
  rw /norm /= /entry /=.
  case Ea: (alloc_accu σ Caccumulate closure_info ((wa :: ws) ++ args)) => [v' σ'].
  exists (mkState ra rest v' e x σ'); apply: SR_accumulate Ea.
  + done.
  + done.
  + by rw (_ : S (#|args| - 1) = #|args|) ?pop_vals_map //; case: (args) Ha => //= *; lia.
  + exact: pop_frame_frame.
- move=> md ρ defs i lbls FVT fvs tcs Hfc Hmo Hwf _ Huf _.
  have [d [l [Hd Hl]]] := fix_code_lbl _ _ _ _ _ Hfc (wf_fix_init _ _ _ Hwf).
  have [ids [b [l' [_ [Hl' [Hd0 _]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => El; subst l'.
  exists (entry a (fixv lbls fvs tcs i) args (frame ra e x ++ rest) σ).
  apply: (norm_plain_refl _ _ _ (plain_decode _ _ _ Hd0 _ _)) => //.
  by rw /entry (fixv_code_val _ _ _ _ _ Hl).
- move=> md ρ defs i args0 lbls FVT fvs tcs ws d l Hfc Hmo Hwf _ Huf Hd Hl Hne Hr _ _.
  have [ids [b [l' [_ [Hl' [_ [_ H4]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => El; subst l'.
  have [Hd1] : decode c (Cpos (lpos l - 1)) = Some (Irestart, lpos l) /\ True.
    by split => //; apply: H4; case: (args0) Hne Hr => //= *; lia.
  rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos l - 1)) // Hd1; cbv beta iota.
  eexists; apply: SR_restart Hd1.
- move=> md ρ defs i lbls FVT fvs tcs d ids b l n vs ws Hfc Hmo Hwf _ Huf Hd Hb Hl Hn Hn0 Hvs _ _.
  have [ids' [b' [l' [Hb' [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => El; subst l'.
  rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos l + 2)) // Hd2; cbv beta iota.
  eexists; apply: SR_restart Hd2.
- move=> n cps env j p q _ _ Hj Hd _.
  exists (entry a (Vinfix cps env j) args (frame ra e x ++ rest) σ).
  by rw /norm /entry /= Hj Hd.
- move=> md ρ defs i lbls FVT fvs tcs d ids b l n vs ws k cps Hfc Hmo Hwf _ Huf Hd Hb Hl Hn Hn0 _ _ _.
  have [ids' [b' [l' [Hb' [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => El; subst l'.
  rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos l + 2)) // Hd2; cbv beta iota.
  eexists; apply: SR_restart Hd2.
- (* a cofixpoint accumulator: ACCUMULATE reads its cell *)
  move=> l ρ defs i args0 Hl _.
  have [cl [Hcl _]] := store_invW_nth _ _ _ _ Hσ Hl.
  rw /norm /= /entry /=.
  case Ea: (alloc_accu σ Caccumulate closure_info ((cell_atom cl :: cell_args cl) ++ args))
    => [v' σ'].
  exists (mkState ra rest v' e x σ'); apply: SR_accumulate Ea.
  + done.
  + by rw /= Hcl.
  + by rw (_ : S (#|args| - 1) = #|args|) ?pop_vals_map //; case: (args) Ha => //= *; lia.
  + exact: pop_frame_frame.
- (* the body of a cofixpoint ([mk_cofix_body]): RESTART *)
  move=> md ρ defs i lbls FVT fvs tcs ty bd ids b lb n vs ws us rels ls Hcc Hmo _ _ Huf Hd Hb Hl Hn Hn0 _ _ _ _ _.
  have Hne : ids <> [] by move=> E; move: Hn; rw E /=; lia.
  have [? [? [? [? [_ [_ [_ [_ [Hd1 _]]]]]]]]] := cofix_body_layout _ _ _ _ _ _ _ _ _ _ Hcc Hd Hb Hl Hne.
  rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos lb - 1)) // Hd1; cbv beta iota.
  eexists; apply: SR_restart Hd1.
Qed.

(** The operands of GRAB and GRABREC in a function's code segment. *)
Lemma add_grabrec_rarg r N lbl X q :
  placed q (emit_code (add_grabrec r N lbl X)) -> fetch c (lpos lbl + 1) = Some (Z.of_nat r).
Proof.
rw /add_grabrec. case E: ((N =? 1) && (r <? N)) => /=.
- move: E => /andP [/Nat.eqb_eq EN /Nat.ltb_lt Hr]. have -> : r = 0 by lia.
  move=> [El [_ [H2 _]]]. rw El.
  by match type of H2 with fetch c ?a = _ => replace (q + 1)%Z with a by lia end.
- move=> [_ [El [_ [H2 _]]]]. rw El.
  by match type of H2 with fetch c ?a = _ => replace (q + 1 + 1)%Z with a by lia end.
Qed.

Lemma add_grabrec_grab r N lbl X q :
  placed q (emit_code (add_grabrec r N lbl X)) -> N <> 1 ->
  fetch c (lpos lbl + 4) = Some (Z.of_nat N - 1)%Z.
Proof.
move=> Hpl /Nat.eqb_neq Hn; move: Hpl; rw /add_grabrec Hn /=.
move=> [_ [El [_ [_ [_ [_ [H5 _]]]]]]]. rw El.
by match type of H5 with fetch c ?a = _ => replace (q + 1 + 4)%Z with a by lia end.
Qed.

(** Entering a function value whose code is ACCUMULATE: the function is
    an accumulator, whose atom is not a cofixpoint atom, or a cell (the
    other closures start with other instructions). *)
Lemma vrel_accu_env_ok v w a args stk σ p :
  vrel v w -> decode c (st_pc (entry a w args stk σ)) = Some (Iaccumulate, p) ->
  accu_env_ok (st_env (entry a w args stk σ)).
Proof.
case; cbn [entry st_pc st_env code_val].
- by move=> t _ cp info fs.
- by move=> t vs ws _ _ _ cp info fs; rw /block_val; case: Nat.ltb.
- move=> md ρ n b lbl FVT fvs Hfc Hmo Hwf _ Huf Hd.
  by move: (fun_entry_decode _ _ _ _ _ Hfc Hwf); rw /plain Hd.
- move=> md ρ n b vs lbl FVT fvs0 ws /pfun_code_placed [[q [? Hpl]] Hn]
    Hmo Hwf Hn0 Hvs _ Huf Hf Hd.
  have Hlen : #|vs| <> 0 by case: (vs) Hvs.
  have [_ H2] := add_grab_layout _ _ _ _ Hpl.
  have [Hd1 _] := H2 ltac:(lia).
  by rw Hd1 in Hd.
- move=> a0 args0 wa ws Ha _ _ cp info fs [_ _ <-].
  by exists wa, ws; split => //; case: Ha.
- by move=> md ρ defs i lbls FVT fvs0 tcs _ Hmo _ _ Huf _ cp info fs; rw /fixv.
- move=> md ρ defs i args0 lbls FVT fvs0 tcs ws d l Hfc Hmo Hwf _ Huf Hd0 Hl Hne Hr Hf Hd.
  have [ids [b [l' [_ [Hl' [_ [_ H4]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd0 _ Hwf.
  rw Hl in Hl'; case: Hl' => El; subst l'.
  have Hd1 : decode c (Cpos (lpos l - 1)) = Some (Irestart, lpos l).
    by apply: H4; case: (args0) Hne Hr => //= *; lia.
  by rw Hd1 in Hd.
- move=> md ρ defs i lbls FVT fvs0 tcs d ids b l n vs ws Hfc Hmo Hwf _ Huf Hd0 Hb Hl Hn Hn0 Hvs Hf Hd.
  have [ids0 [b0 [l' [_ [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd0 _ Hwf.
  rw Hl in Hl'; case: Hl' => El; subst l'.
  by rw Hd2 in Hd.
- by move=> n0 cps env j p0 q _ _ _ _ cp info fs.
- move=> md ρ defs i lbls FVT fvs0 tcs d ids b l n vs ws k cps Hfc Hmo Hwf _ Huf Hd0 Hb Hl Hn Hn0 Hf _ Hd.
  have [ids0 [b0 [l' [_ [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd0 _ Hwf.
  rw Hl in Hl'; case: Hl' => El; subst l'.
  by rw Hd2 in Hd.
- by move=> l ρ defs i args0 _ cp info fs.
- move=> md ρ defs i lbls FVT fvs0 tcs ty bd ids b lb n vs ws us rels ls Hcc Hmo _ _ Huf Hd0 Hb Hl Hn Hn0
    _ _ _ _ Hd.
  have Hne : ids <> [] by move=> E; move: Hn; rw E /=; lia.
  have [? [? [? [? [_ [_ [_ [_ [Hd1 _]]]]]]]]] :=
    cofix_body_layout _ _ _ _ _ _ _ _ _ _ Hcc Hd0 Hb Hl Hne.
  by rw Hd1 in Hd.
- by move=> vs d ws w0 _ _ cp info fs.
Qed.

(** Entering a function value: the RESTART of a partial application
    meets [dyn], its environment holding fewer arguments than the GRAB or
    GRABREC after it needs. *)
Lemma norm_gstar v w a args stk s σ :
  vrel v w -> norm (entry a w args stk σ) s -> star (entry a w args stk σ) s.
Proof.
move=> Hv. rw /norm. case Hd: decode => [[i p]|]; last by move=> ->; exact: star_refl.
case: i Hd; try by move=> *; subst; exact: star_refl.
- (* RESTART *)
  move=> Hd H. apply: star_one H _. eapply gdyn_at; [exact: Hd| |pend].
  move=> cp info fvs /=.
  case: Hv Hd; cbn [entry st_pc code_val].
  + by move=> *.
  + by move=> t vs ws _ _; rw /block_val; case: Nat.ltb.
  + move=> md ρ n b lbl FVT fvs0 Hfc Hmo Hwf _ Huf Hd.
    by move: (fun_entry_decode _ _ _ _ _ Hfc Hwf); rw /plain Hd.
  + move=> md ρ n b vs lbl FVT fvs0 ws /pfun_code_placed [[q [? Hpl]] Hn]
      Hmo Hwf Hn0 Hvs _ Huf Hf Hd [_ _ <-].
    have Hlen : #|vs| <> 0 by case: (vs) Hvs.
    have [_ H2] := add_grab_layout _ _ _ _ Hpl.
    have [Hd1 _] := H2 ltac:(lia).
    rw Hd1 in Hd; case: Hd => <-.
    right; exists (Z.of_nat (n + #|vs|) - 1)%Z; split; first by apply: add_grab_word Hpl _; lia.
    rw /= -(pargs_length Hf); lia.
  + by move=> a0 args0 wa ws _ _; rw /= /accu_of.
  + by move=> md ρ defs i lbls FVT fvs0 tcs _ Hmo _ _ Huf _; rw /fixv.
  + move=> md ρ defs i args0 lbls FVT fvs0 tcs ws d l Hfc Hmo Hwf _ Huf Hd0 Hl Hne Hr Hf Hd [_ _ <-].
    have [ids [b [l' [_ [Hl' [_ [_ H4]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd0 _ Hwf.
    rw Hl in Hl'; case: Hl' => El; subst l'.
    have Hd1 : decode c (Cpos (lpos l - 1)) = Some (Irestart, lpos l).
      by apply: H4; case: (args0) Hne Hr => //= *; lia.
    rw Hd1 in Hd; case: Hd => <-.
    have [_ [_ [Hall _]]] := Hfc.
    have [ids' [b' [l' [st [body [st' [mx [_ [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd0.
    rw Hl in Hl'; case: Hl' => El; subst l'.
    right; exists (Z.of_nat (lf_rarg d)); split; first exact: add_grabrec_rarg Hpl.
    rw /= -(Forall2_length Hf); lia.
  + move=> md ρ defs i lbls FVT fvs0 tcs d ids b l n vs ws Hfc Hmo Hwf _ Huf Hd0 Hb Hl Hn Hn0 Hvs Hf Hd
      [_ _ <-].
    have [ids0 [b0 [l' [_ [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd0 _ Hwf.
    rw Hl in Hl'; case: Hl' => El; subst l'.
    rw Hd2 in Hd; case: Hd => <-.
    have [_ [_ [Hall _]]] := Hfc.
    have [ids' [b' [l' [st [body [st' [mx [Eb [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd0.
    rw Hl in Hl'; case: Hl' => El; subst l'.
    rw Hb in Eb; case: Eb => E1 E2; subst ids' b'.
    have Hlv : #|vs| <> 0 by case: (vs) Hvs.
    right; exists (Z.of_nat #|ids| - 1)%Z; split.
      by rw (_ : (lpos l + 3 + 1 = lpos l + 4)%Z); [lia|apply: add_grabrec_grab Hpl _; lia].
    rw /= -(Forall2_length Hf); lia.
  + by move=> n0 cps env j p0 q _ _ Hj Hdp; rw /= Hj Hdp.
  + move=> md ρ defs i lbls FVT fvs0 tcs d ids b l n vs ws k cps Hfc Hmo Hwf _ Huf Hd0 Hb Hl Hn Hn0 Hf _ Hd
      [_ _ <-].
    have [ids0 [b0 [l' [_ [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd0 _ Hwf.
    rw Hl in Hl'; case: Hl' => El; subst l'.
    rw Hd2 in Hd; case: Hd => <-.
    case: vs Hn Hf => [|v0 vs] Hn Hf; first by left; inversion Hf.
    have [_ [_ [Hall _]]] := Hfc.
    have [ids' [b' [l' [st [body [st' [mx [Eb [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd0.
    rw Hl in Hl'; case: Hl' => El; subst l'.
    rw Hb in Eb; case: Eb => E1 E2; subst ids' b'.
    right; exists (Z.of_nat #|ids| - 1)%Z; split.
      by rw (_ : (lpos l + 3 + 1 = lpos l + 4)%Z); [lia|apply: add_grabrec_grab Hpl _; move: Hn => /=; lia].
    rw /= -(Forall2_length Hf) /=; move: Hn => /=; lia.
  + by move=> l ρ defs i args0 _.
  + move=> md ρ defs i lbls FVT fvs0 tcs ty bd ids b lb n vs ws us rels ls Hcc Hmo _ _ Huf Hd0 Hb Hl Hn Hn0 Hf
      _ _ _ Hd [_ _ <-].
    have Hne : ids <> [] by move=> E; move: Hn; rw E /=; lia.
    have [? [? [? [? [_ [_ [_ [_ [Hd1 [_ [_ Hw]]]]]]]]]]] :=
      cofix_body_layout _ _ _ _ _ _ _ _ _ _ Hcc Hd0 Hb Hl Hne.
    rw Hd1 in Hd; case: Hd => <-.
    right; exists (Z.of_nat #|ids|); split => //.
    rw /= -(Forall2_length Hf); lia.
  + by move=> *.
- (* ACCUMULATE *)
  move=> Hd H. apply: star_one H _. eapply gdyn_at; [exact: Hd| |pend].
  exact: vrel_accu_env_ok Hv Hd.
Qed.

(** The atoms of accumulators are blocks with fields and small tags. *)
Lemma arel_atom_ok a wa : arel a wa ->
  (forall t, wa <> Vblock t []) /\ (forall cps e j, wa <> Vinfix cps e j) /\
  forall t, tag_of wa = Some t -> (0 <= t < 256)%Z.
Proof.
case=> *; rw ?/atom_id ?/atom_sort ?/atom_ind ?/proj_atom; (split; [by []|split; [by []|]]);
  move=> t /= [<-]; rw ?/atom_id_tag ?/atom_type_tag ?/atom_inductive_tag ?/atom_switch_tag
    ?/atom_fix_tag ?/atom_proj_tag; lia.
Qed.

(** The atom of an immutable accumulator is not a cofixpoint atom. *)
Lemma arel_atom_nocofix a wa : arel a wa -> tag_of wa <> Some atom_cofix_tag.
Proof.
case=> *; rw ?/atom_id ?/atom_sort ?/atom_ind ?/proj_atom /= /atom_cofix_tag
  ?/atom_id_tag ?/atom_type_tag ?/atom_inductive_tag ?/atom_switch_tag
  ?/atom_fix_tag ?/atom_proj_tag => -[]; lia.
Qed.

(** [Dyn.co_args_code] holds vacuously on an immutable accumulator whose
    atom is not a cofixpoint atom, and on a block (no arguments). *)
Lemma co_args_code_accu s wa ws :
  st_accu s = accu_of wa ws -> tag_of wa <> Some atom_cofix_tag -> co_args_code c s.
Proof. by move=> E Ht atom args; rw E /= => -[<-] /Ht. Qed.

Lemma co_args_code_block s t ws : st_accu s = Vblock t ws -> co_args_code c s.
Proof. by move=> E atom args _ _; rw E. Qed.

(** The recursive argument of a fixpoint, a constructor or an
    accumulator, as GRABREC reads it. *)
Lemma vrel_rec_arg v w :
  vrel v w -> L.is_ctor_value v \/ (exists a args, v = L.Vaccu a args /\ ~ slot sl v) ->
  rec_arg_ok w.
Proof.
move=> Hv [Hc|[a0 [args0 [Ev Hns]]]].
- case: Hv Hc => //=.
  + by move=> t _; left; eexists.
  + move=> t vs ws _ Hne Hf _. right; left.
    case: ws Hf => [|w0 ws] Hf; first by inversion Hf; subst.
    rw /block_val /last_non_constant_constructor_tag; case: Nat.ltb_spec => Ht.
    * by exists (Z.of_nat t), w0, ws; split=> //; lia.
    * by eexists _, _, _; split; first reflexivity.
- subst v. inversion Hv as [| | | |? ? ? ? _ _| | | |n0 ? ? ? ? ? Hs _ _| | | |]; subst.
  + right; right. by eexists _, _, _.
  + by case: Hns; exists n0.
Qed.

Lemma set_accu_id R : set_accu R (r_accu R) = R.
Proof. by case: R. Qed.

Lemma PostN_nopop cont v s R :
  ~~ pop_head cont ->
  PostN cont v s R =
  exists W' w s', wle W W' /\ star s s' /\ vrelW W' v w /\ store_invW W' (st_store s') /\
    matchk cont s' (set_store (set_accu R w) (st_store s')).
Proof. by case: cont => [|i cs] //; case: i. Qed.

(** The post-conditions depend on the registers through [sp] and
    [extra] only, and are monotone: a post-condition established in a
    larger world, after more steps, is one. *)
Lemma PostNW_pre W1 W2 cont v s s' R a σ :
  wle W1 W2 -> star s s' -> PostNW W2 cont v s' (set_store (set_accu R a) σ) ->
  PostNW W1 cont v s R.
Proof.
move=> Hle Hs; elim: cont R => [|i cs IH] R.
  move=> [W' [w [s'' [Hle' [Hs' Hw]]]]]; exists W', w, s''.
  by split; [exact: wle_trans Hle Hle'|split; first exact: star_trans Hs Hs'].
case Hpi: (pop_head (i :: cs)).
- case: i Hpi => // m _ /= [sp [Hd H]]; exists sp; split => //.
  exact: (IH (set_sp R sp) H).
- have E : forall W0 s0 R0, PostNW W0 (i :: cs) v s0 R0 =
      exists W' w s', wle W0 W' /\ star s0 s' /\ vrelW W' v w /\ store_invW W' (st_store s') /\
        matchk (i :: cs) s' (set_store (set_accu R0 w) (st_store s')).
    by move=> W0 s0 R0; case: (i) Hpi.
  rw !E => -[W' [w [s'' [Hle' [Hs' Hw]]]]]; exists W', w, s''.
  by split; [exact: wle_trans Hle Hle'|split; first exact: star_trans Hs Hs'].
Qed.

Lemma PostN_pre cont v s s' R a :
  star s s' -> PostN cont v s' (set_accu R a) -> PostN cont v s R.
Proof.
move=> Hs H; apply: (PostNW_pre W W cont v s s' R a (r_store R) (wle_refl _) Hs).
by case: R H.
Qed.

(** Finishing an evaluation whose value is in [accu]. *)
Lemma finish cont s R v :
  matchk cont s R -> vrel v (r_accu R) -> store_inv (r_store R) -> pops_ok cont R ->
  Post cont v s R.
Proof.
move=> Hm Hv Hσ Hnp; rw /Post; case Hk: (ret_drop cont) => [k|].
- move=> extras ra e x rest Hf Hsh.
  have Hcl : extras <> [] -> clos_val (r_accu R).
    by move=> /Hf Hfun; exact: vrel_code_val Hv Hfun.
  have Hs := ret_exec _ _ _ _ _ _ _ _ _ Hm Hk Hsh Hcl.
  exists W; case: extras Hf Hsh Hcl Hs => [|a0 l] Hf Hsh Hcl Hs.
  + exists (r_accu R), (raw_ret (r_accu R) [] ra e x rest (r_store R)).
    by split; first exact: wle_refl.
  + have [s'' Hn] := norm_entry v (r_accu R) (r_accu R) (a0 :: l) ra e x rest (r_store R) Hv
      (Hf ltac:(discriminate)) ltac:(discriminate) Hσ.
    exists (r_accu R), s''; split; first exact: wle_refl.
    split; first by apply: star_trans Hs (norm_gstar _ _ _ _ _ _ _ Hv Hn).
    by split => //; exists (r_accu R), (r_store R).
- have Hfin : forall cont s R, matchk cont s R -> vrel v (r_accu R) -> store_inv (r_store R) ->
      exists W' w s', wle W W' /\ star s s' /\ vrelW W' v w /\ store_invW W' (st_store s') /\
        matchk cont s' (set_store (set_accu R w) (st_store s')).
    move=> cont0 s0 R0 Hm0 Hv0 Hσ0; exists W, (r_accu R0), s0.
    have Es := matchk_store _ _ _ Hm0.
    split; first exact: wle_refl.
    split; first exact: star_refl.
    by rw Es; do 2 (split => //); case: (R0) Hm0.
  elim: cont s R Hm Hv Hσ Hnp Hk => [|i cs IH] s R Hm Hv Hσ Hnp Hk; first exact: Hfin.
  case Hpi: (pop_head (i :: cs)); last by rw PostN_nopop ?Hpi //; exact: Hfin.
  case: i Hpi Hm Hnp Hk => // m _ Hm; rw /pops_ok /= => Hnp Hk.
  have Hk' : ret_drop cs = None by case: (ret_drop cs) Hk.
  have Hd := drop_skipn m (r_sp R) ltac:(lia).
  have [s' [Hs Hm']] := advance_pend ge c gd lpos _ _ _ _ _ Hm erefl
    (ltac:(by rw /= Hd) : sexec1 (Kpop m) R = Some (set_sp R (skipn m (r_sp R))))
    ltac:(rw /rpend /= length_skipn; lia).
  exists (skipn m (r_sp R)); split => //.
  apply: (PostN_pre _ _ _ _ _ (r_accu R) Hs).
  apply: IH Hm' Hv Hσ _ Hk'.
  by rw /pops_ok /= length_skipn; lia.
Qed.

Lemma PostW_pre W1 W2 cont v s s' R a σ :
  wle W1 W2 -> star s s' -> PostW W2 cont v s' (set_store (set_accu R a) σ) ->
  PostW W1 cont v s R.
Proof.
move=> Hle Hs; rw /PostW; case: (ret_drop cont) => [k|]; last exact: PostNW_pre.
move=> H extras ra e x rest Hf [L [E1 [E2 E3]]].
have [W' [w [s'' [Hle' [Hs' Hw]]]]] := H extras ra e x rest Hf ltac:(by exists L).
exists W', w, s''; split; first exact: wle_trans Hle Hle'.
by split => //; apply: star_trans Hs Hs'.
Qed.

Lemma Post_pre cont v s s' R a :
  star s s' -> Post cont v s' (set_accu R a) -> Post cont v s R.
Proof.
move=> Hs H; apply: (PostW_pre W W cont v s s' R a (r_store R) (wle_refl _) Hs).
by case: R H.
Qed.

(** A post-condition on a continuation that neither returns nor pops. *)
Lemma Post_none cont v s R :
  ret_drop cont = None -> ~~ pop_head cont -> Post cont v s R ->
  exists W' w s', wle W W' /\ star s s' /\ vrelW W' v w /\ store_invW W' (st_store s') /\
    matchk cont s' (set_store (set_accu R w) (st_store s')).
Proof. by move=> Hrd Hp; rw /Post Hrd PostN_nopop. Qed.

(** ** Variables *)

Lemma find_rev_nth fv l p : find_rev fv l = Some p -> nth_error (List.rev l) p = Some fv.
Proof.
elim: l => [|d l IH] //=.
case E: (eqb_fv_elem fv d).
- case=> <-; have -> : #|l| = #|List.rev l| by rw List.length_rev.
  rw nth_error_app2 // Nat.sub_diag /=.
  by clear IH; case: fv d E => [i|] [j|] //= /Nat.eqb_eq ->.
- move=> /IH H; rw nth_error_app1 //.
  exact: nth_error_Some_length H.
Qed.

(** ** Environments under pushes *)

Lemma npops_sp ρ r sz FV R cont :
  env_rel ρ r sz FV R -> npops cont <= sz -> pops_ok cont R.
Proof. by move=> [H _] Hn; rw /pops_ok; lia. Qed.

Lemma env_rel_regs ρ r sz FV R R' :
  r_sp R' = r_sp R -> r_env R' = r_env R -> r_extra R' = r_extra R ->
  env_rel ρ r sz FV R -> env_rel ρ r sz FV R'.
Proof. by move=> E1 E2 E3; rw /env_rel /univ_relW E1 E2 E3. Qed.

Lemma cenv_ok_le r sz t t' : t' <= t -> cenv_ok r sz t -> cenv_ok r sz t'.
Proof.
move=> Ht [H2 H3]; split => // i pos /H3; lia.
Qed.

Lemma cenv_ok_push r sz t m : cenv_ok r sz t -> cenv_ok r (sz + m) (t + m).
Proof.
move=> [H2 H3]; split => // i pos /H3; lia.
Qed.

Lemma univ_relW_push ρ l r r' sz FV R R' L :
  univ_relW ρ r sz FV R -> r_sp R' = L ++ r_sp R -> r_env R' = r_env R ->
  arity r' = arity r -> toplevel_univs r' = toplevel_univs r -> offset r' = offset r ->
  univ_relW (l ++ ρ) r' (sz + #|L|) FV R'.
Proof.
move=> [Hu1 Hu2] E1 E2 Ea Et Eo; split.
- rw Et Ea => /Hu1 [Ha [ι [Ei Hi]]]; split; first lia.
  exists ι; split; first exact: cur_inst_app_some.
  rw E1 nth_val_app_r; first lia.
  by rw (_ : sz + #|L| - arity r - 1 - #|L| = sz - arity r - 1); first lia.
- move=> q /Hu2 [ι [Ei Hi]]; exists ι; split; first exact: cur_inst_app_some.
  by rw E2 Eo.
Qed.

Lemma env_rel_push ρ r sz FV R R' L tt :
  cenv_ok r sz tt -> r_sp R' = L ++ r_sp R -> r_env R' = r_env R -> r_extra R' <= r_extra R ->
  env_rel ρ r sz FV R -> env_rel ρ r (sz + #|L|) FV R'.
Proof.
move=> [_ Hc] E1 E2 E3 [H1 [H2 [H3 [H4 Hu]]]].
have Hu' := univ_relW_push _ [] r r _ _ R R' L Hu E1 E2 erefl erefl erefl.
rw /env_relW E1 E2; split.
  by rw length_app; lia.
split; last first.
  by split => //; split => //; split.
move=> i Hi.
have [pos [v [w [Hp [Hv [Hw Hvw]]]]]] := H2 i Hi.
exists pos, v, w; do 2 (split => //); split => //.
have Hpos := Hc _ _ Hp.
by rw nth_val_app_r; [lia|rw (_ : sz + #|L| - pos - #|L| = sz - pos); [lia|]].
Qed.

(** ** Variable access *)

Lemma var_ok i r sz st k st1 FV tt ρ R :
  pos_rel i r sz st = (k, st1) -> 1 <= i -> fv_ok st ->
  is_prefix (rev (fv_rev (cs_fv st1))) FV -> cenv_ok r sz tt -> env_rel ρ r sz FV R ->
  exists v w, nth_error ρ (i - 1) = Some v /\ vrel v w /\
    sexec1 k R = Some (set_accu R w) /\ grows k.
Proof.
move=> Hk Hi Hok [FV' EFV] [Hl Hc] [Hsz [Hst [Hrec [Hfv _]]]].
move: Hk; rw /pos_rel; case: (Nat.leb_spec i (nb_stack r)) => Hle;
  last case: (Nat.leb_spec (i - nb_stack r) #|pos_rec r|) => Hle2.
- move=> [<- _].
  have [pos [v [w [Hp [Hv [Hw Hvw]]]]]] := Hst (i - 1) ltac:(lia).
  have Hpos := Hc _ _ Hp.
  exists v, w; split => //; split => //.
  by rw (nth_error_nth _ _ _ Hp) /= Hw.
- (* a function of the enclosing block of fixpoints (OFFSETCLOSURE) or of
     cofixpoints (ENVACC) *)
  move=> [<- _].
  have [v [w [Hv [Hvw Hp]]]] := Hrec (i - nb_stack r - 1) ltac:(lia).
  exists v, w; rw (_ : i - 1 = nb_stack r + (i - nb_stack r - 1)); first lia.
  do 2 (split => //).
  by case: Hp => [[Ej Hw]|[Ej [_ Hw]]]; rw (nth_error_nth _ _ _ Ej) /= Hw.
- have Hgen : forall p, nth_error FV p = Some (FVrel (i - nb_stack r - #|pos_rec r|)) ->
    k = Kenvacc (offset r + p) ->
    exists (v : L.value) (w : value), nth_error ρ (i - 1) = Some v /\ vrel v w /\
      sexec1 k R = Some (set_accu R w) /\ grows k.
    move=> p Hp ->; have [_ [v [w [Hv [Hw Hvw]]]]] := Hfv _ _ Hp.
    exists v, w; rw (_ : i - 1 = nb_stack r + #|pos_rec r| + (i - nb_stack r - #|pos_rec r|) - 1);
      first lia.
    have Hw' : field (r_env R) (2 + (offset r + p)) = Some w by rw Nat.add_assoc.
    by rw /= Hw'.
  rw rev_eq in EFV.
  rw /bind /get_fv /=; case Ef: find_at => [p|] /=.
  + move=> [Ek Es]; subst st1; apply: (Hgen p); last by rw -Ek.
    have Hn := find_rev_nth _ _ _ Ef.
    by rw EFV nth_error_app1 //; apply: nth_error_Some_length Hn.
  + move=> [Ek Es]; subst st1; apply: (Hgen (size (cs_fv st))); last by rw -Ek.
    rw EFV /= nth_error_app1; first by rw length_app /=; move: Hok; rw /fv_ok List.length_rev; lia.
    rw nth_error_app2; move: Hok; rw /fv_ok ?List.length_rev => ->; first lia.
    by rw Nat.sub_diag.
Qed.

(** [rec_ok] (SimCompile.v) follows from [env_rel]. *)
Lemma env_rel_rec_ok ρ r sz FV R : env_rel ρ r sz FV R -> rec_ok r.
Proof.
move=> [_ [_ [Hrec _]]]; apply/forallb_forall => k Hk.
have [j Hj] := In_nth_error _ _ Hk.
have [v [w [_ [_ Hp]]]] := Hrec j (nth_error_Some_length Hj).
by case: Hp => [[Ej _]|[Ej _]]; move: Hj; rw Ej => -[<-].
Qed.

(** ** Unfolding the compiler, one construct at a time *)

Lemma compile_lam_rel {md} r n sz cont :
  compile_lam (gmode md) r (Lrel n) sz cont =
  (set_max_stack_size sz ;;; k <- pos_rel (S n) r sz ;; ret (k :: cont)).
Proof. reflexivity. Qed.

Lemma compile_lam_lam {md} r ids b sz cont :
  compile_lam (gmode md) r (Llam ids b) sz cont =
  (set_max_stack_size sz ;;;
   lbl_fun <- new_label ;;
   '(cont_fun, fv, max_fun) <-
     in_new_function (compile_lam (gmode md) (comp_env_fun #|ids|) b #|ids| [Kreturn #|ids|]) ;;
   push_fun (add_grab #|ids| lbl_fun (ensure_stack_capacity max_fun cont_fun)) ;;;
   compile_fv r (fv_rev fv) sz (Kclosure lbl_fun (size fv) :: cont)).
Proof. reflexivity. Qed.

Lemma compile_lam_app {md} r f args sz cont :
  const_head f = None ->
  compile_lam (gmode md) r (Lapp f args) sz cont =
  (set_max_stack_size sz ;;;
   comp_app (compile_lam (gmode md) r) (fun a sz cont => compile_lam (gmode md) r a sz cont) f args sz cont).
Proof. by move=> E; rw /= E. Qed.

Lemma compile_lam_makeblock {md} r tag args sz cont :
  compile_lam (gmode md) r (Lmakeblock tag args) sz cont =
  (set_max_stack_size sz ;;;
   cont <- code_makeblock (sz + #|args| - 1) #|args| tag cont ;;
   if #|args| =? 0 then ret cont
   else comp_args (fun a sz cont => compile_lam (gmode md) r a sz cont) args sz cont).
Proof. reflexivity. Qed.

(** ** Compiler state *)

Lemma prefix_le st1 st2 FV :
  st_le st1 st2 -> is_prefix (rev (fv_rev (cs_fv st2))) FV -> is_prefix (rev (fv_rev (cs_fv st1))) FV.
Proof.
move=> [[new E] _] [l3 E3]; exists (rev new ++ l3).
by move: E3; rw E !rev_eq List.rev_app_distr -app_assoc.
Qed.

Lemma funs_le st1 st2 :
  st_le st1 st2 -> Funs (cs_funs st2) ->
  Funs (cs_funs st1).
Proof.
move=> [_ [[fs E] _]]; rw E; exact: Funs_app_r.
Qed.

Lemma matchk_dec i k s R d :
  matchk (i :: k) s R -> ctrl i -> dinstr lpos i = Some d -> instr_ok i ->
  exists q, s = at_pc (Cpos q) R /\
    decode c (Cpos q) = Some (d, (q + isize (emit_instr i))%Z) /\
    placed (q + isize (emit_instr i)) (emit_code k).
Proof.
move=> H Hc Hd Hok; have [q [-> Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ H Hc.
by exists q; split => //; apply: decode_instr Hd Hok Hpl.
Qed.

Lemma in_new_function_funs {A} (m : M A) st a fv1 mx st' :
  in_new_function m st = ((a, fv1, mx), st') ->
  exists st0 st1, m st0 = (a, st1) /\ cs_fv st0 = empty_fv /\ cs_fv st1 = fv1 /\
    cs_funs st' = cs_funs st1.
Proof.
rw /in_new_function /bind /get_fv /get_max /set_fv /set_max /=.
case Em: (m _) => [a' st2] [<- <- _ <-].
by eexists _, st2; split; first exact: Em.
Qed.

Lemma eval_args_ok_length ρ ls vs : eval_args_ok ρ ls vs -> #|ls| = #|vs|.
Proof. by elim=> //= *; congr S. Qed.

(** ** Closures *)

Lemma inst_levels_val ι : inst_levels (inst_val ι) = Some (map (level_val ge) ι).
Proof. by []. Qed.

(** The instruction of [pos_instance] loads the current instance. *)
Lemma pos_instance_run ρ r sz FV R st k st' :
  univ_relW ρ r sz FV R -> fv_ok st ->
  pos_instance r sz st = (k, st') -> is_prefix (rev (fv_rev (cs_fv st'))) FV ->
  exists ι, L.cur_inst ρ = Some ι /\ sexec1 k R = Some (set_accu R (inst_val ι)).
Proof.
move=> [Ht Hf] Hok Hk [FV' EFV].
move: Hk; rw /pos_instance; case Et: toplevel_univs.
  by move=> [<- _] /=; have [_ [ι [Ei Hι]]] := Ht Et; exists ι; rw Hι.
rw /bind /get_fv /=; case Ef: find_at => [p|] /= [<- Es]; subst st'.
- have Hn := find_rev_nth _ _ _ Ef.
  have Hq : nth_error FV p = Some FVuniv.
    by rw EFV rev_eq nth_error_app1 //; apply: nth_error_Some_length Hn.
  by have [ι [Ei /= ->]] := Hf _ Hq; exists ι.
- have Hq : nth_error FV (size (cs_fv st)) = Some FVuniv.
    rw EFV rev_eq /= nth_error_app1.
      by rw length_app /=; move: Hok; rw /fv_ok List.length_rev; lia.
    rw nth_error_app2; move: Hok; rw /fv_ok ?List.length_rev => ->; first lia.
    by rw Nat.sub_diag.
  by have [ι [Ei /= ->]] := Hf _ Hq; exists ι.
Qed.

Lemma pos_instance_grows r sz st k st' : pos_instance r sz st = (k, st') -> grows k.
Proof.
by rw /pos_instance; case: toplevel_univs; [move=> [<- _]|rw /bind /get_fv /=; case: find_at => [p|] [<- _]].
Qed.

Definition fv_val (ρ : L.env) (d : fv_elem) (w : value) : Prop :=
  match d with
  | FVrel j => exists v, nth_error ρ (j - 1) = Some v /\ vrel v w
  | FVuniv => exists ι, L.cur_inst ρ = Some ι /\ w = inst_val ι
  end.

Lemma compile_fv_run r l sz K st code st1 FV tt ρ s R :
  compile_fv r l sz K st = (code, st1) -> l <> [] ->
  Forall (fun d => match d with FVrel j => 1 <= j | FVuniv => True end) l -> fv_ok st ->
  is_prefix (rev (fv_rev (cs_fv st1))) FV -> cenv_ok r sz tt -> env_rel ρ r sz FV R ->
  matchk code s R ->
  exists ws wl s', star s s' /\ Forall2 (fv_val ρ) l (ws ++ [wl]) /\
    matchk K s' (mkRegs (map SVal (List.rev ws) ++ r_sp R) wl (r_env R) (r_extra R) (r_store R)).
Proof.
elim: l sz K st code st1 tt s R => [//|d0 l IH] sz K st code st1 tt s R Hc _ Hj Hok Hpre Hcenv
  Henv Hm.
move: Hj => /Forall_cons_iff [Hi Hj].
have Hrun : forall stm k st2, fv_ok stm -> compile_fv_elem r d0 sz [] stm = ([k], st2) ->
    is_prefix (rev (fv_rev (cs_fv st2))) FV ->
    exists w, fv_val ρ d0 w /\ sexec1 k R = Some (set_accu R w) /\ grows k.
{ move=> stm k st2 Hokm E2 Hpre2; destruct d0 as [i|].
  - apply bind_inv in E2 as [k' [st3 [E3 E4]]]; case: E4 => Ek Es; subst k' st3.
    have [v [w [Hv [Hvw [Hx Hst]]]]] := var_ok _ _ _ _ _ _ _ _ _ _ E3 Hi Hokm Hpre2 Hcenv Henv.
    by exists w; split => //; exists v.
  - apply bind_inv in E2 as [k' [st3 [E3 E4]]]; case: E4 => Ek Es; subst k' st3.
    have [ι [Ei Hx]] := pos_instance_run _ _ _ _ _ _ _ _ Henv.2.2.2.2 Hokm E3 Hpre2.
    by exists (inst_val ι); split; [exists ι|split => //; exact: pos_instance_grows E3]. }
have Helem : forall cont stm code2 st2, fv_ok stm ->
    compile_fv_elem r d0 sz cont stm = (code2, st2) ->
    exists k, code2 = k :: cont /\ compile_fv_elem r d0 sz [] stm = ([k], st2).
  move=> cont stm code2 st2 _ E2; destruct d0 as [i|];
    apply bind_inv in E2 as [k [st3 [E3 E4]]]; case: E4 => Ek Es; subst code2 st3; exists k;
    by rw /compile_fv_elem /bind E3.
case: l IH Hc Hj => [|d l] IH Hc Hj.
- apply bind_inv in Hc as [[] [stm [E1 Hc]]].
  have [_ Hokm] := mono_set_max_stack_size _ _ _ _ E1 Hok.
  have [k [Ec E2]] := Helem _ _ _ _ Hokm Hc; subst code.
  have [w [Hv [Hx Hst]]] := Hrun _ _ _ Hokm E2 Hpre.
  have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm Hst Hx.
  by exists [], w, s'; split => //; split; first by constructor.
- have {}Hc : bind (compile_fv r (d :: l) (sz + 1) K)
      (fun c => compile_fv_elem r d0 sz (Kpush :: c)) st = (code, st1) by [].
  apply bind_inv in Hc as [c1 [stm [E1 Hc]]].
  have [Hle1 Hokm] := mono_compile_fv _ _ _ _ _ _ _ E1 Hok.
  have [k [Ec E2]] := Helem _ _ _ _ Hokm Hc; subst code.
  have Hle2 : st_le stm st1.
    by destruct d0 as [i|]; apply bind_inv in E2 as [k' [st3 [E3 E4]]]; case: E4 => _ <-;
      [exact: (mono_pos_rel _ _ _ _ _ _ E3 Hokm).1|exact: (mono_pos_instance _ _ _ _ _ E3 Hokm).1].
  have [w [Hv [Hx Hst]]] := Hrun _ _ _ Hokm E2 Hpre.
  have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm Hst Hx.
  have [s'' [Hs' Hm'']] := advance _ _ _ _ _ _ _ _ _ Hm' erefl erefl.
  have [ws [wl [s3 [Hs3 [Hf Hm3]]]]] := IH (sz + 1) K st c1 stm (S tt) s'' _ E1
    ltac:(discriminate) Hj Hok (prefix_le _ _ _ Hle2 Hpre)
    ltac:(by rw (_ : S tt = tt + 1); [lia|apply: cenv_ok_push])
    (env_rel_push _ _ _ _ R (set_sp (set_accu R w) (SVal w :: r_sp R)) [SVal w] _ Hcenv
       erefl erefl (Nat.le_refl _) Henv) Hm''.
  exists (w :: ws), wl, s3; split; first by apply: star_trans Hs (star_trans _ _ _ _ _ Hs' Hs3).
  split; first by constructor.
  by move: Hm3; rw /= map_app -app_assoc /=.
Qed.

Lemma univ_fv_nil ρ fvs : univ_fv ρ (rev []) fvs.
Proof. by move=> q; rw rev_eq nth_error_nil. Qed.

(** The instance among the free variables loaded by [compile_fv_run]. *)
Lemma univ_fv_run ρ l ws wl : Forall2 (fv_val ρ) l (ws ++ [wl]) -> univ_fv ρ (rev l) (wl :: List.rev ws).
Proof.
move=> Hf q; rw rev_eq => Hq.
have Hf' := Forall2_rev _ _ _ _ _ Hf; rw List.rev_app_distr in Hf'.
have [w0 [Hw0 [ι [Ei Ew]]]] := Forall2_nth_error_Some _ _ Hf' Hq.
by exists ι; rw Ei Hw0 Ew.
Qed.

(** ** Function entry *)
Lemma nth_add_param n sz l i :
  nth_error (add_param n sz l) i = if i <? n then Some (S i + sz) else nth_error l (i - n).
Proof.
rw add_param_eq; case: Nat.ltb_spec => Hi.
- rw nth_error_app1; first by rw length_map length_seq.
  by rw nth_error_map nth_error_seq //; case: Nat.ltb_spec => //; lia.
- by rw nth_error_app2 length_map length_seq.
Qed.


(** The compilation environment of a function body of arity [N]:
    [comp_env_fun N] for [pr = []], [comp_env_fix] for the bodies of a
    block of fixpoints. *)
Definition fenv (N : nat) (pr : list instruction) : comp_env :=
  mk_comp_env N N (add_param N 0 []) pr 0 false.

(** The code of a function body [b] of arity [N] compiled in [fenv N pr],
    entered at [p]: either ([N = 1]) the body, or GRAB [N - 1] at [p]
    (GRAB -1 for [N = 0], a fixpoint body without a leading lambda), with
    a RESTART before it, then the body. The free-variable table [FVT]
    extends the final table of the body. *)
Definition body_at (md : uinstance) (N : nat) (pr : list instruction) (b : lambda) (p : Z)
    (FVT : list fv_elem)
    : Prop :=
  exists st body st' mx,
    fv_ok st /\ compile_lam (gmode md) (fenv N pr) b N [Kreturn N] st = (body, st') /\
    is_prefix (rev (fv_rev (cs_fv st'))) FVT /\ Funs (cs_funs st') /\
    ((N = 1 /\ placed p (emit_code (ensure_stack_capacity mx body))) \/
     (decode c (Cpos (p - 1)) = Some (Irestart, p) /\
      decode c (Cpos p) = Some (grab_instr (Z.of_nat N - 1), (p + 2)%Z) /\
      placed (p + 2) (emit_code (ensure_stack_capacity mx body)))).

(** The environment value [envv] of a function body whose environment
    (without the arguments) is [ρ0]: the functions of the block ([pr])
    and the free variables of the table [FVT]. *)
Definition env_at (ρ0 : L.env) (pr : list instruction) (envv : value) (FVT : list fv_elem) : Prop :=
  (forall j, j < #|pr| -> nth_error pr j = Some (Koffsetclosure j) /\ exists v w,
     nth_error ρ0 j = Some v /\ offset_closure envv (closure_ofs j) = Some w /\ vrel v w) /\
  (forall q j, nth_error FVT q = Some (FVrel j) -> 1 <= j /\ exists v w,
     nth_error ρ0 (#|pr| + j - 1) = Some v /\ field envv (2 + q) = Some w /\ vrel v w) /\
  (forall q, nth_error FVT q = Some FVuniv -> exists ι, L.cur_inst ρ0 = Some ι /\
     field envv (2 + q) = Some (inst_val ι)).

(** The state at the entry of a function body (after RESTART for a
    partial application, after GRABREC for a fixpoint) with all the
    arguments. *)
Definition at_fun (p : Z) (envv : value) (args : list value) (stk : stack) (a : value)
    (σ : store) : state :=
  mkState (Cpos p) (map SVal args ++ stk) a envv (#|args| - 1) σ.

Lemma fun_enter {md} N pr b p FVT envv args stk a σ :
  body_at md N pr b p FVT -> N <= #|args| -> args <> [] ->
  exists st body st' s',
    fv_ok st /\ compile_lam (gmode md) (fenv N pr) b N [Kreturn N] st = (body, st') /\
    is_prefix (rev (fv_rev (cs_fv st'))) FVT /\ Funs (cs_funs st') /\
    star (at_fun p envv args stk a σ) s' /\
    matchk body s' (mkRegs (map SVal args ++ stk) a envv (#|args| - N) σ).
Proof.
move=> [st [body [st' [mx [Hok [Eb [Hpre [Hfuns [[EN H1]|[_ [Hd Hpl2]]]]]]]]]]] HN Hne;
  exists st, body, st'; (have Ha : 0 < #|args| by case: (args) Hne => //= *; lia).
- subst N.
  have [s' [Hs Hm]] := ens_step _ _ _
    (mkRegs (map SVal args ++ stk) a envv (#|args| - 1) σ) H1 ltac:(pend).
  by exists s'.
- set R := mkRegs (map SVal args ++ stk) a envv (#|args| - N) σ.
  have [s' [Hs Hm]] := ens_step _ _ _ R Hpl2 ltac:(pend).
  exists s'; do 4 (split => //); split => //.
  apply: (star_step _ _ _ _ _ _ Hs); last first.
    eapply gdyn_safe; [eassumption|by rw /grab_instr; case: Z.ltb|pend].
  rw /R; clear R Hs Hm; destruct N as [|N]; rw /at_fun /at_pc /=.
  + (* GRAB -1: all the arguments are extra arguments *)
    rw (_ : #|args| - 0 = #|args| - 1 + 1); first lia.
    exact: SR_grabneg Hd.
  + rw grab_instr_pos in Hd.
    rw (_ : #|args| - S N = #|args| - 1 - N); first lia.
    by apply: SR_grab Hd _; lia.
Qed.

Lemma cenv_ok_fenv N pr : cenv_ok (fenv N pr) N 0.
Proof.
split; first by rw /= length_add_param /= Nat.add_0_r.
move=> i pos /=; rw nth_add_param; case: Nat.ltb_spec => Hi; last by rw nth_error_nil.
by move=> [<-]; lia.
Qed.

Lemma call_body {md} N pr b p FVT envv ρ0 vsall wsall extras ra e x rest a v σ :
  P_eval (List.rev vsall ++ ρ0) b v ->
  body_at md N pr b p FVT -> mode_ok md ρ0 -> wf_lamM md (N + #|ρ0|) b -> env_at ρ0 pr envv FVT ->
  Forall2 vrel vsall wsall -> #|wsall| = N -> (extras <> [] -> is_fun v) ->
  wsall ++ extras <> [] -> store_inv σ ->
  exists W' w s',
    wle W W' /\ star (at_fun p envv (wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    retrelW W' extras v w /\ done_retW W' v w extras ra e x rest s'.
Proof.
move=> IH Hba Hmd Hwf [Hpr [HFV HU]] Hf HN Hfx Hne Hσ.
have [st [body [st' [s' [Hok [Eb [Hpre [Hfuns [Hs Hm]]]]]]]]] :=
  fun_enter _ _ _ _ _ envv (wsall ++ extras) (frame ra e x ++ rest) a σ Hba
    ltac:(rw length_app; lia) Hne.
have Hlv : #|vsall| = N by rw (Forall2_length Hf).
have Henv : env_rel (List.rev vsall ++ ρ0) (fenv N pr) N FVT
    (mkRegs (map SVal (wsall ++ extras) ++ frame ra e x ++ rest) a envv
            (#|wsall ++ extras| - N) σ).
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
have := IH md (fenv N pr) N [Kreturn N] body st st' FVT 0 s' _ (mode_ok_rev _ _ _ _ _ Hf Hmd)
  ltac:(by rw length_app List.length_rev Hlv) Eb Hok Hpre Hfuns (cenv_ok_fenv N pr) Hm Henv Hσ
  ltac:(exact: npops0) ltac:(by move=> k [<-]).
rw /PostW /= => H.
have [W' [w [s'' [Hle [Hs' [Hvw Hd]]]]]] := H extras ra e x rest Hfx
  ltac:(exists (map SVal wsall); rw /= map_app -app_assoc length_map length_app; split => //; lia).
by exists W', w, s''; do 2 (split => //); apply: star_trans Hs Hs'.
Qed.

(** ** Applying closures and accumulators *)

Lemma norm_det s0 s s' : norm s0 s -> norm s0 s' -> s = s'.
Proof.
have Hdet : forall s1 s2, step_rel c gd s0 (Continue s1) -> step_rel c gd s0 (Continue s2) ->
    s1 = s2 by move=> ? ? H1 H2; case: (step_rel_det _ _ _ _ _ H1 H2).
rw /norm; case: (decode c (st_pc s0)) => [[i p]|]; last by move=> -> ->.
by case: i; intros; first [subst; reflexivity | apply: Hdet; eassumption].
Qed.

Lemma accu_entry a fs args ra e x rest σ :
  args <> [] -> (if fs ++ args is a0 :: _ then is_cofix_atom a0 else false) = false ->
  norm (entry a (Vclos Caccumulate closure_info fs) args (frame ra e x ++ rest) σ)
       (mkState ra rest (Vclos Caccumulate closure_info (fs ++ args)) e x σ).
Proof.
move=> Ha Hc; rw /norm /= /entry /=.
apply: SR_accumulate_clos => //; last exact: pop_frame_frame.
by rw (_ : S (#|args| - 1) = #|args|) ?pop_vals_map //; case: (args) Ha => //= *; lia.
Qed.

(** The code of a closure ([fun_code]) as a function body entered at its
    label. *)
Lemma fun_code_body_at {md} N b lbl FVT m :
  fun_code md N b lbl FVT -> wf_lamM md (N + m) b ->
  body_at md N [] b (lpos lbl) FVT /\ forall q j, nth_error FVT q = Some (FVrel j) -> 1 <= j.
Proof.
move=> [st [body [st' [mx [E0 [Eb [EF [[q Hpl] [Hfuns Hn]]]]]]]]] Hwf.
have [H1 H2] := add_grab_layout _ _ _ _ Hpl.
split.
- exists st, body, st', mx; split; first by rw /fv_ok E0.
  split; first exact: Eb.
  split; first by exists []; rw EF app_nil_r.
  split => //.
  by case: (Nat.eq_dec N 1) => HN; [left; split => //; apply: H1|right; apply: H2].
- move=> q0 j Hq.
  have Hscope := compile_lam_scopeU _ (comp_env_fun N) b N [Kreturn N] st body st' true m (gmode_global md) Hwf
    ltac:(by destruct md) Eb ltac:(by rw E0).
  have Hin : In (FVrel j) (fv_rev (cs_fv st')).
    by apply/in_rev; rw -rev_eq -EF; apply: nth_error_In Hq.
  by move: Hscope => /Forall_forall /(_ _ Hin) /=; lia.
Qed.

(** The body of the function [i] of a block of fixpoints, entered at
    [lpos l + 3] after GRABREC with the last function of the block as
    environment. *)
Lemma fix_body {md} ρ defs i lbls FVT fvs tcs d ids b l :
  fix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) -> fv_rel ρ fvs FVT ->
  univ_fv ρ FVT fvs ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) -> nth_error lbls i = Some l ->
  body_at md #|ids| (map Koffsetclosure (seq 0 #|defs|)) b (lpos l + 3) FVT /\
  wf_lamM md (#|ids| + #|L.fix_env ρ defs|) b /\
  env_at (L.fix_env ρ defs) (map Koffsetclosure (seq 0 #|defs|))
    (fixv lbls fvs tcs (#|defs| - 1)) FVT.
Proof.
move=> Hfc Hmd Hwf HFV Hu Hd Hb Hl.
have Hfc' := Hfc; move: Hfc' => [Hlen [[Hj1 _] [Hall _]]].
have [ids' [b' [l' [st [body [st' [mx [Eb [Hl' [Hok [Ec [Hpre [Hfuns [q Hpl]]]]]]]]]]]]]] :=
  Hall _ _ Hd.
rw Hb in Eb; case: Eb => E1 E2; subst ids' b'.
rw Hl in Hl'; case: Hl' => E3; subst l'.
have [ids' [b' [Eb' Hwb]]] := wf_fix_def _ _ _ _ _ Hwf Hd.
rw Hb in Eb'; case: Eb' => E1 E2; subst ids' b'.
have [Hd0 [Hd2 H3]] := add_grabrec_layout _ _ _ _ _ Hpl.
have Hi := wf_fix_init _ _ _ Hwf.
have Hn : 0 < #|defs| by lia.
split; last split.
- exists st, body, st', mx; do 4 (split => //).
  case: H3 => [[EN [_ Hpl3]]|[_ [Hd3 Hpl3]]]; first by left.
  right; rw (_ : (lpos l + 3 - 1 = lpos l + 2)%Z); first lia.
  by rw (_ : (lpos l + 3 + 2 = lpos l + 5)%Z); first lia.
- by rw L.length_fix_env.
- split; [|split].
  + move=> j; rw length_map length_seq => Hj.
    split; first by rw nth_error_map nth_error_seq; case: Nat.ltb_spec => //; lia.
    exists (L.Vfix ρ defs (#|defs| - 1 - j) []), (fixv lbls fvs tcs (#|defs| - 1 - j)).
    split; first exact: L.fix_env_nth_rec.
    split; first by rw -Hlen; apply: fixv_offset; lia.
    apply: vr_fix Hfc Hmd _ HFV Hu.
    by apply: wf_fix_other Hwf _; lia.
  + move=> q0 j Hq; have Hj := Hj1 _ _ Hq; split => //.
    have [v0 [w0 [Hv0 [Hw0 Hvw]]]] := HFV q0 j Hq.
    exists v0, w0; split.
      rw length_map length_seq (_ : #|defs| + j - 1 = #|defs| + (j - 1)); first lia.
      by rw L.fix_env_nth_fv.
    split => //; rw -Hlen fixv_field_env; first lia.
    by rw nth_error_app1; [exact: nth_error_Some_length Hw0|exact: Hw0].
  + move=> q0 Hq; have [ι [Ei Hw0]] := Hu q0 Hq.
    exists ι; split; first exact: cur_inst_app_some.
    rw -Hlen fixv_field_env; first lia.
    by rw nth_error_app1; [exact: nth_error_Some_length Hw0|exact: Hw0].
Qed.

(** [fix_body] for the copy of [mk_fix_body]: the same code, the slots
    [k ..] as the functions of the block. *)
Lemma fix_body_slots {md} ρ defs i lbls FVT fvs tcs d ids b l k cps :
  fix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) -> fv_rel ρ fvs FVT ->
  univ_fv ρ FVT fvs ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) -> nth_error lbls i = Some l ->
  slots_code k #|defs| cps ->
  body_at md #|ids| (map Koffsetclosure (seq 0 #|defs|)) b (lpos l + 3) FVT /\
  wf_lamM md (#|ids| + #|slot_env k #|defs| ++ ρ|) b /\
  env_at (slot_env k #|defs| ++ ρ) (map Koffsetclosure (seq 0 #|defs|))
    (Vinfix cps (fvs ++ [Vcodes tcs]) (#|defs| - 1)) FVT.
Proof.
move=> Hfc Hmd Hwf HFV Hu Hd Hb Hl [Hcl Hsl].
have [Hba [Hwb _]] := fix_body ρ defs i lbls FVT fvs tcs d ids b l Hfc Hmd Hwf HFV Hu Hd Hb Hl.
have Hfc' := Hfc; move: Hfc' => [Hlen [[Hj1 _] _]].
have Hi := wf_fix_init _ _ _ Hwf.
have Hn : 0 < #|defs| by lia.
split; last split.
- exact: Hba.
- by rw length_app slot_env_length -L.length_fix_env.
- split; [|split].
  + move=> j; rw length_map length_seq => Hj.
    split; first by rw nth_error_map nth_error_seq; case: Nat.ltb_spec => //; lia.
    have [p [q [Hp [Hdp [Hs Hb31]]]]] := Hsl (#|defs| - 1 - j) ltac:(lia).
    exists (L.Vaccu (L.Arel (k + (#|defs| - 1 - j))) []), (Vinfix cps (fvs ++ [Vcodes tcs]) (#|defs| - 1 - j)).
    split; first by rw nth_error_app1 ?slot_env_length // slot_env_nth.
    split; first by apply: vinfix_offset; [rw Hcl|]; lia.
    exact: vr_slot Hs Hb31 Hp Hdp.
  + move=> q0 j Hq; have Hj := Hj1 _ _ Hq; split => //.
    have [v0 [w0 [Hv0 [Hw0 Hvw]]]] := HFV q0 j Hq.
    exists v0, w0; split.
      rw length_map length_seq nth_error_app2 slot_env_length; first lia.
      by rw (_ : #|defs| + j - 1 - #|defs| = j - 1); first lia.
    split => //; rw (_ : #|defs| = #|cps|) // vinfix_field_env; first lia.
    by rw nth_error_app1; [exact: nth_error_Some_length Hw0|exact: Hw0].
  + move=> q0 Hq; have [ι [Ei Hw0]] := Hu q0 Hq.
    exists ι; split; first exact: cur_inst_app_some.
    rw (_ : #|defs| = #|cps|) // vinfix_field_env; first lia.
    by rw nth_error_app1; [exact: nth_error_Some_length Hw0|exact: Hw0].
Qed.

Lemma wf_cofix_def {md} n i defs j ty bd ids b :
  wf_lamM md n (Lcofix i defs) -> nth_error defs j = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  wf_lamM md (#|ids| + (#|defs| + n)) b.
Proof.
move=> /= /andP [_ /forallb_forall H] Hd Eb.
have /andP [_ Hb] := H _ (nth_error_In _ _ Hd).
exact: wf_lam_decompose Hb Eb.
Qed.

(** A window of its own, decoded at its position. *)
Lemma ctrl_dec i k q d :
  ctrl i -> dinstr lpos i = Some d -> instr_ok i -> placed q (emit_code (i :: k)) ->
  decode c (Cpos q) = Some (d, (q + isize (emit_instr i))%Z) /\
  placed (q + isize (emit_instr i)) (emit_code k).
Proof.
move=> Hc Hd Hok; rw emit_code_step step1_ctrl //.
exact: (decode_instr ge c gd lpos _ _ _ _ Hd Hok).
Qed.

(** ** The bodies of [Vmvalues.mk_cofix_body]

    The body [b] (with [N] parameters) of a cofixpoint of a block, as
    [mk_cofix_body] (vmvalues.ml:594-606) runs it: at the label [lb] of
    the body, with the copy [envv] of the closure of the body whose
    accumulators are the values [rels] (related to [us]), and the self
    accumulator [Vref ls]; [ρ0] is the L1 environment of [b] without its
    parameters ([vr_cofix_body]). *)
Definition cofix_body_at (md : uinstance) (ρ0 : L.env) (N : nat) (b : lambda) (lb : label)
    (envv : value) (ls : nat)
    : Prop :=
  exists ρ defs i lbls FVT fvs tcs ty bd ids us rels,
    cofix_code md defs lbls tcs FVT /\ mode_ok md ρ /\ wf_lamM md #|ρ| (Lcofix i defs) /\
    fv_rel ρ fvs FVT /\ univ_fv ρ FVT fvs /\
    nth_error defs i = Some (ty, bd) /\ decompose_Llam bd = (ids, b) /\ nth_error lbls i = Some lb /\
    N = #|ids| /\ #|us| = #|defs| /\ Forall2 vrel us rels /\ ρ0 = List.rev us ++ ρ /\
    envv = Vclos (Cpos (lpos lb)) closure_info (rels ++ fvs ++ [Vcodes tcs]) /\
    nth_error W ls = Some self_mark.

Lemma cofix_body_vrel {md} ρ0 N b lb envv ls vs ws :
  cofix_body_at md ρ0 N b lb envv ls -> Forall2 vrel vs ws -> #|vs| < N ->
  vrel (L.Vclos (List.rev vs ++ ρ0) (N - #|vs|) b)
       (Vclos (Cpos (lpos lb - 1)) closure_info (envv :: Vref ls :: ws)).
Proof.
move=> [ρ [defs [i [lbls [FVT [fvs [tcs [ty [bd [ids [us [rels
  [Hcc [Hmo [Hwf [HFV [Huf [Hd [Hb [Hl [EN [Hus [Hrels [Eρ [Ee Hls]]]]]]]]]]]]]]]]]]]]]]]]] Hf Hlt.
subst ρ0 envv N.
by apply: (vr_cofix_body md ρ defs i lbls FVT fvs tcs ty bd ids b lb _ vs ws us rels ls Hcc Hmo Hwf HFV
  Huf Hd Hb Hl) => //; lia.
Qed.

(** The entry of the body with all its arguments: GRAB (none for a body
    without parameters) leaves the arguments in excess as extra
    arguments. *)
Lemma cofix_enter {md} defs lbls tcs FVT i ty bd ids b lb envv ls wsall extras stk a σ :
  cofix_code md defs lbls tcs FVT -> nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  nth_error lbls i = Some lb -> #|wsall| = #|ids| ->
  exists st body st' s',
    fv_ok st /\
    compile_lam (gmode md) (comp_env_cofix #|defs| #|ids|) b (#|ids| + 1) (cont_cofix #|ids|) st = (body, st') /\
    is_prefix (rev (fv_rev (cs_fv st'))) FVT /\ Funs (cs_funs st') /\
    star (at_fun (lpos lb) envv (Vref ls :: wsall ++ extras) stk a σ) s' /\
    matchk body s' (mkRegs (map SVal (Vref ls :: wsall ++ extras) ++ stk) a envv #|extras| σ).
Proof.
move=> [_ [_ [Hbodies _]]] Hd Hb Hl Hlw.
have [ids' [b' [lb' [st [body [st' [mx [Hb' [Hl' [Hok [Hcomp [Hpre [Hfuns [q Hpl]]]]]]]]]]]]]] :=
  Hbodies _ _ _ Hd.
rw Hb in Hb'; case: Hb' => ? ?; subst ids' b'.
rw Hl in Hl'; case: Hl' => ?; subst lb'.
set R1 := mkRegs (map SVal (Vref ls :: wsall ++ extras) ++ stk) a envv #|extras| σ.
exists st, body, st'.
have [H1 H2] := add_grab_layout _ _ _ _ Hpl.
case: (Nat.eq_dec (#|ids| + 1) 1) => HN.
- have [s2 [Hs2 Hm2]] := ens_step _ _ _ R1 (H1 HN) ltac:(pend).
  exists s2; do 4 (split => //); split => //.
  have E : at_fun (lpos lb) envv (Vref ls :: wsall ++ extras) stk a σ = at_pc (Cpos (lpos lb)) R1.
    rw /at_fun /at_pc /R1 /=; congr mkState; rw length_app; lia.
  by rw E.
- have [_ [Hdg Hpl2]] := H2 HN.
  have [s2 [Hs2 Hm2]] := ens_step _ _ _ R1 Hpl2 ltac:(pend).
  exists s2; do 4 (split => //); split => //.
  rw (_ : #|ids| + 1 = S #|ids|) ?grab_instr_pos in Hdg; first lia.
  apply: (star_step _ _ _ _ _ _ Hs2); last by eapply gdyn_safe; [exact: Hdg| |pend].
  rw /at_fun /at_pc /R1.
  have -> : #|Vref ls :: wsall ++ extras| - 1 = #|wsall ++ extras| by rw /=; lia.
  have -> : #|extras| = #|wsall ++ extras| - #|ids| by rw length_app; lia.
  by apply: SR_grab Hdg _; rw length_app; lia.
Qed.

(** The continuation of the body of a cofixpoint ([cont_cofix]): with
    the value of the body in [accu], above the forced accumulator [Vref l]
    and the arguments [cargs] of the body (and the arguments in excess
    [extras]), it overwrites the atom of the cell [l] with the evaluated
    atom and returns. *)
Lemma cont_cofix_ret ar s3 R3 l cargs extras ra e x rest cl3 t3 f3 fs3 :
  matchk (cont_cofix ar) s3 R3 ->
  r_sp R3 = SVal (Vref l) :: map SVal cargs ++ map SVal extras ++ frame ra e x ++ rest ->
  r_extra R3 = #|extras| -> #|cargs| = ar ->
  nth_error (r_store R3) l = Some cl3 -> cell_atom cl3 = Vblock t3 (f3 :: fs3) ->
  (extras <> [] -> clos_val (r_accu R3)) ->
  exists σ4, set_atom (r_store R3) l (Vblock atom_cofixevaluated_tag [f3; r_accu R3]) = Some σ4 /\
    star s3 (raw_ret (r_accu R3) extras ra e x rest σ4).
Proof.
case: R3 => sp3 wr env3 x3 σ3 /= Hm3 Esp Ex Har Hcl3 Hat3 Hf; subst sp3 x3.
set sp1 := map SVal cargs ++ map SVal extras ++ frame ra e x ++ rest in Hm3.
(* PUSH; PUSH; ACC 2 *)
have [s4 [Hs4 Hm4]] := advance _ _ _ _ _ _ _ _ _ Hm3 erefl erefl.
have [s5 [Hs5 Hm5]] := advance _ _ _ _ _ _ _ _ _ Hm4 erefl erefl.
set R6 := mkRegs (SVal wr :: SVal wr :: SVal (Vref l) :: sp1) (Vref l) env3 #|extras| σ3.
have [s6 [Hs6 Hm6]] := advance _ _ _ _ _ _ _ _ _ Hm5 erefl erefl.
have {}Hm6 : matchk _ s6 R6 := Hm6.
(* GETFIELD 2: the atom of the cell *)
have [q6 [Es6 [Hd6 Hpl6]]] := matchk_dec _ _ _ _ _ Hm6 erefl erefl erefl.
set q7 := (q6 + isize (emit_instr (Kfield 2)))%Z in Hd6 Hpl6.
have Hst6 : star s6 (at_pc (Cpos q7) (set_accu R6 (Vblock t3 (f3 :: fs3)))).
  rw Es6; apply: star_one; last by eapply gdyn_at; [exact: Hd6| |pend].
  by rw /at_pc /=; apply: SR_getfield Hd6 _; rw /= Hcl3 /= Hat3.
(* GETFIELD 0 *)
have [Hd7 Hpl7] := ctrl_dec (Kfield 0) _ q7 _ erefl erefl erefl Hpl6.
set q8 := (q7 + isize (emit_instr (Kfield 0)))%Z in Hd7 Hpl7.
have Hst7 : star (at_pc (Cpos q7) (set_accu R6 (Vblock t3 (f3 :: fs3))))
                 (at_pc (Cpos q8) (set_accu R6 f3)).
  apply: star_one; last by eapply gdyn_at; [exact: Hd7| |pend].
  by rw /at_pc /=; apply: SR_getfield Hd7 _.
(* MAKEBLOCK 2: the evaluated atom *)
have [Hd8 Hpl8] := ctrl_dec (Kmakeblock 2 cofix_evaluated_tag) _ q8 _ erefl erefl erefl Hpl7.
set q9 := (q8 + isize (emit_instr (Kmakeblock 2 cofix_evaluated_tag)))%Z in Hd8 Hpl8.
set blk := Vblock atom_cofixevaluated_tag [f3; wr].
set R9 := mkRegs (SVal wr :: SVal (Vref l) :: sp1) blk env3 #|extras| σ3.
have Hst8 : star (at_pc (Cpos q8) (set_accu R6 f3)) (at_pc (Cpos q9) R9).
  apply: star_one; last by eapply gdyn_safe; [exact: Hd8| |pend].
  by rw /at_pc /=; apply: SR_makeblock Hd8 _ _.
(* PUSH; ACC 2; SETFIELD 2 *)
have Hm9 := code_at _ _ R9 Hpl8 ltac:(pend).
have [s10 [Hs10 Hm10]] := advance _ _ _ _ _ _ _ _ _ Hm9 erefl erefl.
set R11 := mkRegs (SVal blk :: SVal wr :: SVal (Vref l) :: sp1) (Vref l) env3 #|extras| σ3.
have [s11 [Hs11 Hm11]] := advance _ _ _ _ _ _ _ _ _ Hm10 erefl erefl.
have {}Hm11 : matchk _ s11 R11 := Hm11.
have [q11 [Es11 [Hd11 Hpl11]]] := matchk_dec _ _ _ _ _ Hm11 erefl erefl erefl.
set q12 := (q11 + isize (emit_instr (Ksetfield 2)))%Z in Hd11 Hpl11.
set σ4 := firstn l σ3 ++ mkCell blk (cell_args cl3) :: skipn (S l) σ3.
have Hset : set_atom σ3 l blk = Some σ4 by rw /set_atom Hcl3.
set R12 := mkRegs (SVal wr :: SVal (Vref l) :: sp1) (Vref l) env3 #|extras| σ4.
have Hst11 : star s11 (at_pc (Cpos q12) R12).
  rw Es11; apply: star_one; last by eapply gdyn_safe; [exact: Hd11| |pend].
  by rw /at_pc /=; apply: SR_setfield Hd11 Hset.
(* ACC 0; RETURN *)
have Hm12 := code_at _ _ R12 Hpl11 ltac:(pend).
set R13 := mkRegs (SVal wr :: SVal (Vref l) :: sp1) wr env3 #|extras| σ4.
have [s13 [Hs13 Hm13]] := advance _ _ _ _ _ _ _ _ _ Hm12 erefl erefl.
have {}Hm13 : matchk _ s13 R13 := Hm13.
have Hret := ret_exec _ _ _ _ extras ra e x rest Hm13 erefl
  ltac:(by exists (SVal wr :: SVal (Vref l) :: map SVal cargs); split;
          [rw /R13 /sp1|split; [rw /= length_map; lia|]]) Hf.
exists σ4; split => //.
apply: (star_trans _ _ _ _ _ Hs4); apply: (star_trans _ _ _ _ _ Hs5).
apply: (star_trans _ _ _ _ _ Hs6); apply: (star_trans _ _ _ _ _ Hst6).
apply: (star_trans _ _ _ _ _ Hst7); apply: (star_trans _ _ _ _ _ Hst8).
apply: (star_trans _ _ _ _ _ Hs10); apply: (star_trans _ _ _ _ _ Hs11).
apply: (star_trans _ _ _ _ _ Hst11); apply: (star_trans _ _ _ _ _ Hs13).
exact: Hret.
Qed.

(** Entering a closure: its code pointer is the start of the body (a
    closure of [Llam]), or the RESTART of a partial application of a
    closure, or the RESTART after GRABREC (a fixpoint unfolded on too few
    arguments); the state reached is the entry of the body with all the
    arguments. *)
Lemma clos_entry ρ n b wf vs ws extras stk a s σ :
  vrel (L.Vclos ρ n b) wf -> Forall2 vrel vs ws -> ws <> [] ->
  norm (entry a wf (ws ++ extras) stk σ) s ->
  (exists md N pr p FVT envv ρ0 vs0 ws0,
    body_at md N pr b p FVT /\ mode_ok md ρ0 /\ wf_lamM md (N + #|ρ0|) b /\
    env_at ρ0 pr envv FVT /\
    Forall2 vrel vs0 ws0 /\ ρ = List.rev vs0 ++ ρ0 /\ N = n + #|vs0| /\ 0 < n /\
    (forall vs' ws', Forall2 vrel vs' ws' -> vs' <> [] -> #|vs'| < N ->
       vrel (L.Vclos (List.rev vs' ++ ρ0) (N - #|vs'|) b)
            (Vclos (Cpos (p - 1)) closure_info (envv :: ws'))) /\
    s = at_fun p envv ((ws0 ++ ws) ++ extras) stk a σ) \/
  (exists md N lb envv ls ρ0 vs0 ws0,
    cofix_body_at md ρ0 N b lb envv ls /\ Forall2 vrel vs0 ws0 /\ ρ = List.rev vs0 ++ ρ0 /\
    N = n + #|vs0| /\ 0 < n /\
    s = at_fun (lpos lb) envv (Vref ls :: (ws0 ++ ws) ++ extras) stk a σ) \/
  (exists nu m lbl fvs vs0 ws0,
    poly_code nu m b lbl /\ mode_ok (Bound nu) (List.rev vs0) /\ pargs_rel vrel (Bound nu) [] vs0 ws0 /\
    ρ = List.rev vs0 /\ S m = n + #|vs0| /\ 0 < n /\
    (forall vs' ws', pargs_rel vrel (Bound nu) [] vs' ws' -> vs' <> [] -> #|vs'| < S m ->
       mode_ok (Bound nu) (List.rev vs') ->
       vrel (L.Vclos (List.rev vs') (S m - #|vs'|) b)
            (Vclos (Cpos (lpos lbl - 1)) closure_info (Vclos (Cpos (lpos lbl)) closure_info fvs :: ws'))) /\
    s = at_fun (lpos lbl) (Vclos (Cpos (lpos lbl)) closure_info fvs) ((ws0 ++ ws) ++ extras) stk a σ).
Proof.
move=> Hvf Hf Hwne Hnorm.
have Hlw : 1 <= #|ws| by case: (ws) Hwne => //= *; lia.
move: Hvf Hnorm; move E: (L.Vclos ρ n b) => v0 Hvf.
case: Hvf E => [t|t vs' ws' _ _|md ρ' n' b' lbl FVT fvs Hfc Hmo Hwf HFV Huf|
               md ρ0 n' b' vs0 lbl FVT fvs ws0 Hfc Hmo Hwf Hn0 Hvs0 HFV Huf Hf0|a' args wa ws' _ _|
               md ρ' defs i lbls FVT fvs tcs _ Hmo _ _ Huf|md ρ' defs i args lbls FVT fvs tcs ws' d l _ Hmo _ _ Huf _ _ _ _ _|
               md ρf defs i lbls FVT fvs tcs d ids b' l n' vs0 ws0 Hfc Hmo Hwf HFV Huf Hd Hb Hl Hlen Hn0 Hvs0
                 Hf0|n0 cps0 env0 j0 p0 q0 _ _ _ _|
               md ρf defs i lbls FVT fvs tcs d ids b' l n' vs0 ws0 k cps Hfc Hmo Hwf HFV Huf Hd Hb Hl Hlen Hn0
                 Hf0 Hsl|lc ρc defsc ic argsc _|
               md ρc defs i lbls FVT fvs tcs ty bd ids b' lb n' vs0 ws0 us rels ls Hcc Hmo Hwf HFV Huf Hd Hb Hl
                 Hlen Hn0 Hf0 Hus Hrels Hls|] //.
- move=> [-> -> ->] Hnorm; left.
  have [Hba Hj] := fun_code_body_at _ _ _ _ _ Hfc Hwf.
  have Hn : 0 < n'.
    by case: Hfc => [? [? [? [? [_ [_ [_ [_ [_ ?]]]]]]]]].
  have Hs : s = entry a (Vclos (Cpos (lpos lbl)) closure_info fvs) (ws ++ extras) stk σ.
    by apply: (norm_plain _ _ (lpos lbl) _ (fun_entry_decode _ _ _ _ _ Hfc Hwf) Hnorm).
  exists md, n', [], (lpos lbl), FVT, (Vclos (Cpos (lpos lbl)) closure_info fvs), ρ', [], [].
  do 3 (split => //).
  split; first by split => [j /= Hj0|]; [lia|split => [q j Hq|q Hq];
    [split; [exact: Hj q j Hq|exact: HFV q j Hq]|exact: Huf q Hq]].
  do 4 (split => //); split.
    move=> vs' ws' Hf' Hne' Hlt'.
    have E : n' - #|vs'| + #|vs'| = n' by lia.
    by apply: (vr_partial md _ _ _ _ _ FVT);
      [rw E; left|exact: mode_ok_rev _ _ _ _ _ Hf' Hmo|rw E|lia|done|exact: HFV|done|left].
  by rw Hs.
- move=> [Eρ -> ->] Hnorm.
  case: Hfc => [[Hfc Hmo0]|[nu [m [Emd [EN [EF [Eρ0 Hpc]]]]]]]; last first.
    subst md FVT ρ0; right; right.
    have [st [body [st' [mx [_ [_ [_ [[q Hpl] _]]]]]]]] := Hpc.
    have [_ H2] := add_grab_layout _ _ _ _ Hpl.
    have Hlv : 1 <= #|vs0| by case: (vs0) Hvs0 => //= *; lia.
    have [Hd _] := H2 ltac:(lia).
    move: Hnorm; rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos lbl - 1)) // Hd => Hnorm.
    have Hs := step_rel_det _ _ _ _ _ Hnorm (SR_restart _ _ _ _ _ _ _ _ _ _ _ _ Hd).
    case: Hs => -> {Hnorm}.
    exists nu, m, lbl, fvs, vs0, ws0; split => //; split; first by move: Hmo; rw app_nil_r.
    split => //; split; first by rw Eρ app_nil_r.
    split; first lia.
    split => //; split.
      move=> vs' ws' Hf' Hne' Hlt' Hmo'.
      have E : S m - #|vs'| + #|vs'| = S m by lia.
      rw -(app_nil_r (List.rev vs')).
      apply: (vr_partial (Bound nu) [] (S m - #|vs'|) _ vs' lbl [] fvs ws') => //;
        first [by rw E; right; exists nu, m|by rw app_nil_r|by move: Hwf; rw EN E|lia
              |by move=> [|q] j|by move=> [|q]].
    rw /at_fun /entry /= !map_app -!app_assoc !length_app.
    by congr mkState; lia.
  left; have {}Hf0 := pargs_strict _ _ _ _ _ Hf0 Hmo0.
  have [Hba Hj] := fun_code_body_at _ _ _ _ _ Hfc Hwf.
  have [st [body [st' [mx [_ [_ [_ [[q Hpl] _]]]]]]]] := Hfc.
  have [_ H2] := add_grab_layout _ _ _ _ Hpl.
  have Hlv : 1 <= #|vs0| by case: (vs0) Hvs0 => //= *; lia.
  have [Hd _] := H2 ltac:(lia).
  move: Hnorm; rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos lbl - 1)) // Hd => Hnorm.
  have Hs := step_rel_det _ _ _ _ _ Hnorm (SR_restart _ _ _ _ _ _ _ _ _ _ _ _ Hd).
  case: Hs => -> {Hnorm}.
  exists md, (n' + #|vs0|), [], (lpos lbl), FVT, (Vclos (Cpos (lpos lbl)) closure_info fvs), ρ0, vs0,
    ws0; do 3 (split => //).
  split; first by split => [j /= Hj0|]; [lia|split => [q0 j Hq|q0 Hq];
    [split; [exact: Hj q0 j Hq|exact: HFV q0 j Hq]|exact: Huf q0 Hq]].
  do 4 (split => //); split.
    move=> vs' ws' Hf' Hne' Hlt'.
    have E : n' + #|vs0| - #|vs'| + #|vs'| = n' + #|vs0| by lia.
    by apply: (vr_partial md _ _ _ _ _ FVT);
      [rw E; left|exact: mode_ok_rev _ _ _ _ _ Hf' Hmo0|rw E|lia|done|exact: HFV|done|left].
  rw /at_fun /entry /= !map_app -!app_assoc !length_app.
  by congr mkState; lia.
- move=> [Eρ En Eb] Hnorm; subst b'; left.
  have [Hba [Hwb Henv]] := fix_body ρf defs i lbls FVT fvs tcs d ids b l Hfc Hmo Hwf HFV Huf Hd Hb Hl.
  have [ids' [b'' [l' [Hb' [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => E3; subst l'.
  move: Hnorm; rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos l + 2)) // Hd2 => Hnorm.
  have Hs := step_rel_det _ _ _ _ _ Hnorm (SR_restart _ _ _ _ _ _ _ _ _ _ _ _ Hd2).
  case: Hs => -> {Hnorm}.
  exists md, #|ids|, (map Koffsetclosure (seq 0 #|defs|)), (lpos l + 3)%Z, FVT,
    (fixv lbls fvs tcs (#|defs| - 1)), (L.fix_env ρf defs), vs0, ws0.
  split => //; split; first exact: mode_ok_app (no_uinst_fix_vals _ _ _) Hmo.
  do 3 (split => //); split; first by rw -Eρ.
  split; first lia.
  split; first lia.
  split.
    move=> vs' ws' Hf' Hne' Hlt'.
    rw (_ : (lpos l + 3 - 1 = lpos l + 2)%Z); first lia.
    apply: (vr_fix_grab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc Hmo Hwf HFV Huf Hd Hb Hl) => //; lia.
  rw /at_fun /entry /= !map_app -!app_assoc !length_app.
  by congr mkState; lia.
- move=> [Eρ En Eb] Hnorm; subst b'; left.
  have [Hba [Hwb Henv]] :=
    fix_body_slots ρf defs i lbls FVT fvs tcs d ids b l k cps Hfc Hmo Hwf HFV Huf Hd Hb Hl Hsl.
  have [ids' [b'' [l' [Hb' [Hl' [_ [Hd2 _]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => E3; subst l'.
  move: Hnorm; rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos l + 2)) // Hd2 => Hnorm.
  have Hs := step_rel_det _ _ _ _ _ Hnorm (SR_restart _ _ _ _ _ _ _ _ _ _ _ _ Hd2).
  case: Hs => -> {Hnorm}.
  exists md, #|ids|, (map Koffsetclosure (seq 0 #|defs|)), (lpos l + 3)%Z, FVT,
    (Vinfix cps (fvs ++ [Vcodes tcs]) (#|defs| - 1)), (slot_env k #|defs| ++ ρf), vs0, ws0.
  split => //; split; first exact: mode_ok_app (no_uinst_slot_env _ _) Hmo.
  do 3 (split => //); split; first by rw -Eρ.
  split; first lia.
  split; first lia.
  split.
    move=> vs' ws' Hf' Hne' Hlt'.
    rw (_ : (lpos l + 3 - 1 = lpos l + 2)%Z); first lia.
    apply: (vr_fix_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc Hmo Hwf HFV Huf Hd Hb Hl) => //; lia.
  rw /at_fun /entry /= !map_app -!app_assoc !length_app.
  by congr mkState; lia.
- move=> [Eρ En Eb] Hnorm; subst b'; right; left.
  have Hne : ids <> [] by move=> E; move: Hlen; rw E /=; lia.
  have [? [? [? [? [_ [_ [_ [_ [Hd1 _]]]]]]]]] :=
    cofix_body_layout _ _ _ _ _ _ _ _ _ _ Hcc Hd Hb Hl Hne.
  move: Hnorm; rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos lb - 1)) // Hd1 => Hnorm.
  have Hs := step_rel_det _ _ _ _ _ Hnorm (SR_restart _ _ _ _ _ _ _ _ _ _ _ _ Hd1).
  case: Hs => -> {Hnorm}.
  exists md, #|ids|, lb, (Vclos (Cpos (lpos lb)) closure_info (rels ++ fvs ++ [Vcodes tcs])), ls,
    (List.rev us ++ ρc), vs0, ws0.
  split.
    by exists ρc, defs, i, lbls, FVT, fvs, tcs, ty, bd, ids, us, rels.
  split => //; split; first by rw Eρ.
  split; first lia.
  split; first lia.
  rw /at_fun /entry /= !map_app -!app_assoc !length_app /=.
  by congr mkState; lia.
Qed.

(** A partial application: GRAB builds the closure whose code is the
    RESTART before the GRAB, or, with further arguments, the closure is
    entered at once. *)
Lemma partial_ret_dec N p envv (vsall : list L.value) (wsall : list value) extras ra e x rest a vres σ :
  decode c (Cpos (p - 1)) = Some (Irestart, p) ->
  decode c (Cpos p) = Some (Igrab (N - 1), (p + 2)%Z) ->
  #|vsall| = #|wsall| -> vsall <> [] -> #|vsall| < N ->
  vrel vres (Vclos (Cpos (p - 1)) closure_info (envv :: wsall)) -> store_inv σ ->
  exists w s', star (at_fun p envv (wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    vrel vres w /\ done_ret vres w extras ra e x rest s'.
Proof.
move=> Hd1 Hd2 Hf Hne Hlt Hvw Hσ.
have Hlw : #|wsall| = #|vsall| by rw Hf.
have Hl1 : 1 <= #|vsall| by case: (vsall) Hne => //= *; lia.
set w := Vclos (Cpos (p - 1)) closure_info (envv :: wsall).
case: extras => [|y ys].
- exists w, (mkState ra rest w e x σ); split; last by split.
  apply: star_one; last gsafe.
  rw /at_fun app_nil_r /w.
  rw (_ : (p - 1 = p + 2 - 3)%Z); first lia.
  apply: SR_grab_partial Hd2 _ _ (pop_frame_frame _ _ _ _); first lia.
  rw (_ : S (#|wsall| - 1) = #|wsall|); first lia.
  exact: pop_vals_map.
- exists w, (at_fun p envv (wsall ++ y :: ys) (frame ra e x ++ rest) a σ).
  split; first exact: star_refl.
  split => //; exists a, σ; split => //; split; first by left.
  rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (p - 1)) // Hd1.
  rw /at_fun /entry /w map_app -app_assoc
     (_ : #|wsall ++ y :: ys| - 1 = #|y :: ys| - 1 + #|wsall|); first by rw length_app /=; lia.
  exact: SR_restart Hd1.
Qed.

Lemma partial_ret {md} N pr b p FVT envv vsall wsall extras ra e x rest a vres σ :
  body_at md N pr b p FVT -> Forall2 vrel vsall wsall -> vsall <> [] -> #|vsall| < N ->
  vrel vres (Vclos (Cpos (p - 1)) closure_info (envv :: wsall)) -> store_inv σ ->
  exists w s', star (at_fun p envv (wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    vrel vres w /\ done_ret vres w extras ra e x rest s'.
Proof.
move=> [st [body [st' [mx [_ [_ [_ [_ H2]]]]]]]] Hf Hne Hlt.
have Hl1 : 1 <= #|vsall| by case: (vsall) Hne => //= *; lia.
case: H2 => [[EN _]|[Hd1 [Hd2 _]]]; first lia.
rw (_ : (Z.of_nat N - 1 = Z.of_nat (S (N - 1)) - 1)%Z) ?grab_instr_pos in Hd2; first lia.
exact: partial_ret_dec Hd1 Hd2 (Forall2_length Hf) Hne Hlt.
Qed.

Lemma poly_partial_ret nu m b lbl envv vsall wsall extras ra e x rest a vres σ :
  poly_code nu m b lbl -> pargs_rel vrel (Bound nu) [] vsall wsall -> vsall <> [] -> #|vsall| < S m ->
  vrel vres (Vclos (Cpos (lpos lbl - 1)) closure_info (envv :: wsall)) -> store_inv σ ->
  exists w s', star (at_fun (lpos lbl) envv (wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    vrel vres w /\ done_ret vres w extras ra e x rest s'.
Proof.
move=> [st [body [st' [mx [_ [_ [_ [[q Hpl] _]]]]]]]] Hf Hne Hlt.
have Hl1 : 1 <= #|vsall| by case: (vsall) Hne => //= *; lia.
have [_ H2] := add_grab_layout _ _ _ _ Hpl.
have [Hd1 [Hd2 _]] := H2 ltac:(lia).
rw (_ : (Z.of_nat (S m) - 1 = Z.of_nat (S (S m - 1)) - 1)%Z) ?grab_instr_pos in Hd2; first lia.
exact: partial_ret_dec Hd1 Hd2 (pargs_length Hf) Hne Hlt.
Qed.

(** Entering the code of [add_grab N lbl] with all the arguments. *)
Lemma grab_enter N lbl mx body q envv args stk a σ :
  placed q (emit_code (add_grab N lbl (ensure_stack_capacity mx body))) -> 0 < N -> N <= #|args| ->
  exists s', star (at_fun (lpos lbl) envv args stk a σ) s' /\
    matchk body s' (mkRegs (map SVal args ++ stk) a envv (#|args| - N) σ).
Proof.
move=> Hpl HN Hle.
have Ha : 0 < #|args| by lia.
have [H1 H2] := add_grab_layout _ _ _ _ Hpl.
case: (Nat.eq_dec N 1) => HN1.
- subst N.
  have [s' [Hs Hm]] := ens_step _ _ _
    (mkRegs (map SVal args ++ stk) a envv (#|args| - 1) σ) (H1 erefl) ltac:(pend).
  by exists s'.
- have [_ [Hd Hpl2]] := H2 HN1.
  set R := mkRegs (map SVal args ++ stk) a envv (#|args| - N) σ.
  have [s' [Hs Hm]] := ens_step _ _ _ R Hpl2 ltac:(pend).
  exists s'; split => //.
  apply: (star_step _ _ _ _ _ _ Hs); last first.
    eapply gdyn_safe; [eassumption|by rw /grab_instr; case: Z.ltb|pend].
  rw /R; clear R Hs Hm; destruct N as [|N]; first lia.
  rw grab_instr_pos in Hd; rw /at_fun /at_pc /=.
  rw (_ : #|args| - S N = #|args| - 1 - N); first lia.
  by apply: SR_grab Hd _; lia.
Qed.

Lemma cenv_ok_univs m : cenv_ok (comp_env_fun_univs m) (S m) 0.
Proof.
split; first by rw /= length_add_param /= Nat.add_0_r.
move=> i pos /=; rw nth_add_param; case: Nat.ltb_spec => Hi; last by rw nth_error_nil.
by move=> [<-]; lia.
Qed.

(** The current instance of the environment of the body of a polymorphic
    constant is its first argument. *)
Lemma cur_inst_rev_cons v vs ι : L.cur_inst (List.rev (v :: vs)) = Some ι -> v = L.Vuinst ι.
Proof. by rw /= L.cur_inst_app //; case: v => //= u [->]. Qed.

(** The arguments of the closure of the body of a polymorphic constant:
    the instance, then values. *)
Lemma pargs_poly nu vs ws :
  pargs_rel vrel (Bound nu) [] vs ws -> mode_ok (Bound nu) (List.rev vs) ->
  exists ι vs' ws', vs = L.Vuinst ι :: vs' /\ ws = inst_val ι :: ws' /\ Forall2 vrel vs' ws' /\
    L.cur_inst (List.rev vs) = Some ι.
Proof.
move=> Hp [ι [Ei _]]; case: Hp => [Hf|[_ [_ [u [vs' [ws' [Ev [Ew Hf]]]]]]]].
- case: vs ws Hf Ei => [|v vs] [|w ws] Hf //= Ei; try by inversion Hf.
  have Ev := cur_inst_rev_cons _ _ _ Ei; subst v.
  by inversion Hf; subst; case: (vrelW_not_uinst _ _ _ H2 ι).
- subst vs ws; have Ev := cur_inst_rev_cons _ _ _ Ei; case: Ev => Eu; subst u.
  by exists ι, vs', ws'.
Qed.

(** The environment at the entry of the body of a polymorphic constant. *)
Lemma poly_env_rel nu m vsall wsall stk a envv x σ :
  mode_ok (Bound nu) (List.rev vsall) -> pargs_rel vrel (Bound nu) [] vsall wsall -> #|wsall| = S m ->
  S m + x <= #|map SVal wsall ++ stk| + off ->
  env_rel (List.rev vsall) (comp_env_fun_univs m) (S m) []
    (mkRegs (map SVal wsall ++ stk) a envv x σ).
Proof.
move=> Hmo Hp HN Hx.
have Hlv : #|vsall| = S m by rw (pargs_length Hp).
have [ι [vs' [ws' [Ev [Ew [Hf Ei]]]]]] := pargs_poly _ _ _ Hp Hmo.
split; first by move: Hx; rw /= !length_app !length_map; lia.
split; [|split; [|split]].
- move=> i Hi; rw /= in Hi.
  have [v0 Hv0] : exists v0, nth_error vs' (m - i - 1) = Some v0.
    case E: (nth_error vs' (m - i - 1)) => [v0|]; first by exists v0.
    move/nth_error_None: E; move: Hlv; rw Ev /=; lia.
  have [w0 [Hw0 Hvw]] := Forall2_nth_error_Some _ _ Hf Hv0.
  exists (S i), v0, w0; split.
    by rw /= nth_add_param; case: Nat.ltb_spec => H; [rw Nat.add_0_r|lia].
  split.
    have Hi' : i < #|List.rev vsall| by rw List.length_rev; lia.
    rw List.nth_error_rev Hlv; case: Nat.ltb_spec => H; last lia.
    rw (_ : S m - S i = m - i); first lia.
    by rw Ev (_ : m - i = S (m - i - 1)) /=; first lia.
  split => //.
  rw (_ : S m - S i = m - i); first lia.
  have Hi2 : m - i < #|map SVal wsall| by rw length_map; lia.
  rw /nth_val (nth_error_app1 _ _ Hi2) nth_error_map Ew.
  by rw (_ : m - i = S (m - i - 1)) /= ?Hw0; first lia.
- by move=> j /= Hj; lia.
- by move=> q j; rw nth_error_nil.
- split; last by move=> q; rw nth_error_nil.
  move=> _; split; first by rw /=; lia.
  exists ι; split => //.
  by rw Ew (_ : S m - m - 1 = 0); first lia.
Qed.

(** Calling the closure of the body of a polymorphic constant on its
    instance and its [m] other arguments ([call_body], in
    [comp_env_fun_univs m]). *)
Lemma call_poly_body nu m b lbl envv vsall wsall extras ra e x rest a v σ :
  P_eval (List.rev vsall) b v ->
  poly_code nu m b lbl -> mode_ok (Bound nu) (List.rev vsall) ->
  pargs_rel vrel (Bound nu) [] vsall wsall -> #|wsall| = S m -> (extras <> [] -> is_fun v) -> store_inv σ ->
  exists W' w s',
    wle W W' /\ star (at_fun (lpos lbl) envv (wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    retrelW W' extras v w /\ done_retW W' v w extras ra e x rest s'.
Proof.
move=> IH Hpc Hmd Hf HN Hfx Hσ.
have Hpc' := Hpc.
move: Hpc' => [st [body [st' [mx [E0 [Eb [EF [[q Hpl] [Hfuns Hwf]]]]]]]]].
have [s' [Hs Hm]] := grab_enter _ _ _ _ _ envv (wsall ++ extras) (frame ra e x ++ rest) a σ Hpl
  ltac:(lia) ltac:(rw length_app; lia).
have Hlv : #|vsall| = S m by rw (pargs_length Hf).
have Henv := poly_env_rel nu m vsall wsall (map SVal extras ++ frame ra e x ++ rest) a envv
  (#|wsall ++ extras| - S m) σ Hmd Hf HN ltac:(rw !length_app !length_map; lia).
rw app_assoc -map_app in Henv.
have := IH (Bound nu) (comp_env_fun_univs m) (S m) [Kreturn (S m)] body st st' [] 0 s' _ Hmd
  ltac:(by rw List.length_rev Hlv) Eb ltac:(by rw /fv_ok E0) ltac:(by rw EF; exists [])
  Hfuns (cenv_ok_univs m) Hm Henv Hσ ltac:(exact: npops0) ltac:(by move=> k [<-]).
rw /PostW /= => H.
have [W' [w [s'' [Hle [Hs' [Hvw Hd]]]]]] := H extras ra e x rest Hfx
  ltac:(exists (map SVal wsall); rw /= map_app -app_assoc length_map length_app; split => //; lia).
by exists W', w, s''; do 2 (split => //); apply: star_trans Hs Hs'.
Qed.


(** The environment of the body of a cofixpoint of a block whose
    accumulators are the values [rels] (related to [us]): the arguments
    on the stack above the self accumulator [s0], the accumulators then
    the free variables in the closure of the body. *)
Lemma cofix_body_env_gen {md} ρ defs us rels lbls tcs FVT fvs lb args wargs s0 stk a x σ :
  cofix_code md defs lbls tcs FVT -> fv_rel ρ fvs FVT -> univ_fv ρ FVT fvs -> #|us| = #|defs| ->
  Forall2 vrel us rels -> Forall2 vrel args wargs -> x <= #|stk| + off ->
  env_rel (List.rev args ++ List.rev us ++ ρ) (comp_env_cofix #|defs| #|args|) (#|args| + 1) FVT
    (mkRegs (SVal s0 :: map SVal wargs ++ stk) a
       (Vclos (Cpos (lpos lb)) closure_info (rels ++ fvs ++ [Vcodes tcs])) x σ).
Proof.
move=> [_ [Hsc _]] HFV Huf Hus Hrels Hf Hx.
have Hlw := Forall2_length Hf.
have Hlr := Forall2_length Hrels.
split; first by rw /= length_app length_map; lia.
split; [|split; [|split]].
- move=> k Hk; rw /= in Hk.
  have [v0 Hv0] : exists v0, nth_error args (#|args| - 1 - k) = Some v0.
    case E: (nth_error args (#|args| - 1 - k)) => [v0|]; first by exists v0.
    by move/nth_error_None: E; lia.
  have [w0 [Hw0 Hvw]] := Forall2_nth_error_Some _ _ Hf Hv0.
  exists (S k), v0, w0; split.
    by rw /= nth_add_param; case: Nat.ltb_spec => H; [rw Nat.add_0_r|lia].
  split.
    have Hk' : k < #|List.rev args| by rw List.length_rev.
    rw (nth_error_app1 _ _ Hk') List.nth_error_rev; case: Nat.ltb_spec => H; last lia.
    by rw (_ : #|args| - S k = #|args| - 1 - k); first lia.
  split => //.
  rw (_ : #|args| + 1 - S k = S (#|args| - 1 - k)); first lia.
  have Hk2 : #|args| - 1 - k < #|map SVal wargs| by rw length_map; lia.
  have -> : forall X Y n, nth_val (X :: Y) (S n) = nth_val Y n by [].
  by rw /nth_val (nth_error_app1 _ _ Hk2) nth_error_map Hw0.
- move=> j; rw /= length_map length_seq => Hj.
  have [u Hu] : exists u, nth_error us (#|defs| - 1 - j) = Some u.
    case E: (nth_error us (#|defs| - 1 - j)) => [u|]; first by exists u.
    by move/nth_error_None: E; lia.
  have [r [Hr Hur]] := Forall2_nth_error_Some _ _ Hrels Hu.
  exists u, r; split.
    rw nth_error_app2 List.length_rev; first lia.
    rw (_ : #|args| + j - #|args| = j); first lia.
    rw nth_error_app1 ?List.length_rev; first lia.
    rw List.nth_error_rev; case: Nat.ltb_spec => H; last lia.
    by rw (_ : #|us| - S j = #|defs| - 1 - j); first lia.
  split => //.
  right; rw /= length_map length_seq; split.
    by rw nth_error_map_seq.
  split => //.
  by rw nth_error_app1 //; lia.
- move=> q j Hq; split; first exact: Hsc Hq.
  have Hj := Hsc _ _ Hq.
  have [v0 [w0 [H1 [H2 H3]]]] := HFV q j Hq.
  exists v0, w0; split.
    rw /= length_map length_seq nth_error_app2 List.length_rev; first lia.
    rw nth_error_app2 List.length_rev; first lia.
    by rw -H1; congr (nth_error _ _); lia.
  split => //.
  rw /= nth_error_app2; first lia.
  rw (_ : #|defs| + q - #|rels| = q); first lia.
  by rw nth_error_app1 //; exact: nth_error_Some_length H2.
- split => // q Hq; have [ι [Ei H2]] := Huf q Hq.
  exists ι; split; first exact: cur_inst_app_some (cur_inst_app_some _ _ _ Ei).
  rw /= nth_error_app2; first lia.
  rw (_ : #|defs| + q - #|rels| = q); first lia.
  by rw nth_error_app1 //; exact: nth_error_Some_length H2.
Qed.

(** The entry of the body of a cofixpoint with all its arguments, up to
    the code of the body, in the environment of the body. *)
Lemma cofix_body_pre {md} ρ0 N b lb envv ls vsall wsall extras stk a σ :
  cofix_body_at md ρ0 N b lb envv ls -> Forall2 vrel vsall wsall -> #|wsall| = N ->
  exists r FVT st body st' s2,
    star (at_fun (lpos lb) envv (Vref ls :: wsall ++ extras) stk a σ) s2 /\
    compile_lam (gmode md) r b (N + 1) (cont_cofix N) st = (body, st') /\ fv_ok st /\
    is_prefix (rev (fv_rev (cs_fv st'))) FVT /\ Funs (cs_funs st') /\
    cenv_ok r (N + 1) 1 /\ mode_ok md (List.rev vsall ++ ρ0) /\ wf_lamM md #|List.rev vsall ++ ρ0| b /\
    matchk body s2 (mkRegs (map SVal (Vref ls :: wsall ++ extras) ++ stk) a envv #|extras| σ) /\
    env_rel (List.rev vsall ++ ρ0) r (N + 1) FVT
      (mkRegs (map SVal (Vref ls :: wsall ++ extras) ++ stk) a envv #|extras| σ).
Proof.
move=> [ρ [defs [i [lbls [FVT [fvs [tcs [ty [bd [ids [us [rels
  [Hcc [Hmo [Hwf [HFV [Huf [Hd [Hb [Hl [EN [Hus [Hrels [Eρ [Ee Hls]]]]]]]]]]]]]]]]]]]]]]]]] Hf HN.
subst ρ0 envv N.
have Hlv : #|vsall| = #|ids| by rw (Forall2_length Hf).
have [st [body [st' [s2 [Hok [Hcomp [Hpre [Hfuns [Hs2 Hm2]]]]]]]]] :=
  cofix_enter defs lbls tcs FVT i ty bd ids b lb
    (Vclos (Cpos (lpos lb)) closure_info (rels ++ fvs ++ [Vcodes tcs])) ls wsall extras
    stk a σ Hcc Hd Hb Hl HN.
exists (comp_env_cofix #|defs| #|ids|), FVT, st, body, st', s2.
do 5 (split => //); split.
  split; first by rw /= length_add_param /= Nat.add_0_r.
  move=> k pos /=; rw nth_add_param; case: Nat.ltb_spec => Hk; last by rw nth_error_nil.
  by move=> [<-]; lia.
split; first by apply: (mode_ok_rev _ _ _ _ _ Hf); apply: (mode_ok_rev _ _ _ _ _ Hrels).
split.
  rw !length_app !List.length_rev Hlv Hus.
  exact: wf_cofix_def Hwf Hd Hb.
split => //.
have := cofix_body_env_gen ρ defs us rels lbls tcs FVT fvs lb vsall wsall (Vref ls)
  (map SVal extras ++ stk) a #|extras| σ Hcc HFV Huf Hus Hrels Hf
  ltac:(rw length_app length_map; lia).
by rw Hlv /= map_app -app_assoc.
Qed.

(** A partial application of the body of a cofixpoint: GRAB builds the
    closure whose code is the RESTART before the GRAB, or, with further
    arguments, the closure is entered at once. *)
Lemma partial_cofix_ret {md} ρ0 N b lb envv ls vsall wsall extras ra e x rest a σ :
  cofix_body_at md ρ0 N b lb envv ls -> Forall2 vrel vsall wsall -> #|vsall| < N -> store_inv σ ->
  exists w s',
    star (at_fun (lpos lb) envv (Vref ls :: wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    vrel (L.Vclos (List.rev vsall ++ ρ0) (N - #|vsall|) b) w /\
    done_ret (L.Vclos (List.rev vsall ++ ρ0) (N - #|vsall|) b) w extras ra e x rest s'.
Proof.
move=> Hcb Hf Hlt Hσ.
have Hv := cofix_body_vrel _ _ _ _ _ _ _ _ Hcb Hf Hlt.
move: Hcb => [ρ [defs [i [lbls [FVT [fvs [tcs [ty [bd [ids [us [rels
  [Hcc [_ [_ [_ [_ [Hd [Hb [Hl [EN [_ [_ [_ [_ _]]]]]]]]]]]]]]]]]]]]]]]]].
have Hne : ids <> [] by move=> E; move: EN Hlt; rw E /=; lia.
have [? [? [? [? [_ [_ [_ [_ [Hd1 [Hd2 _]]]]]]]]]] :=
  cofix_body_layout _ _ _ _ _ _ _ _ _ _ Hcc Hd Hb Hl Hne.
have Hlw : #|wsall| = #|vsall| by rw (Forall2_length Hf).
set w := Vclos (Cpos (lpos lb - 1)) closure_info (envv :: Vref ls :: wsall).
case: extras => [|y ys].
- exists w, (mkState ra rest w e x σ); split; last by split.
  apply: star_one; last gsafe.
  rw /at_fun app_nil_r /w.
  rw (_ : (lpos lb - 1 = lpos lb + 2 - 3)%Z); first lia.
  apply: SR_grab_partial Hd2 _ _ (pop_frame_frame _ _ _ _); first by rw /=; lia.
  rw (_ : S (#|Vref ls :: wsall| - 1) = #|Vref ls :: wsall|); first by rw /=; lia.
  exact: pop_vals_map.
- exists w, (at_fun (lpos lb) envv (Vref ls :: wsall ++ y :: ys) (frame ra e x ++ rest) a σ).
  split; first exact: star_refl.
  split => //; exists a, σ; split => //; split; first by left.
  rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos lb - 1)) // Hd1.
  rw /at_fun /entry /w (_ : Vref ls :: wsall ++ y :: ys = (Vref ls :: wsall) ++ y :: ys) //
     map_app -app_assoc
     (_ : #|(Vref ls :: wsall) ++ y :: ys| - 1 = #|y :: ys| - 1 + #|Vref ls :: wsall|);
    first by rw length_app /=; lia.
  exact: SR_restart Hd1.
Qed.

(** ** Applying fixpoints *)

(** Entering the function [i] of a block (or its partial application):
    the state reached is at its GRABREC with all the arguments. *)
Lemma fix_entry ρ defs i args wf vs ws extras stk a s σ :
  vrel (L.Vfix ρ defs i args) wf -> Forall2 vrel vs ws -> ws <> [] ->
  norm (entry a wf (ws ++ extras) stk σ) s ->
  exists md lbls FVT fvs tcs ws0 d l,
    fix_code md defs lbls tcs FVT /\ mode_ok md ρ /\ wf_lamM md #|ρ| (Lfix i defs) /\
    fv_rel ρ fvs FVT /\ univ_fv ρ FVT fvs /\
    Forall2 vrel args ws0 /\ nth_error defs i = Some d /\ nth_error lbls i = Some l /\
    s = at_fun (lpos l) (fixv lbls fvs tcs i) ((ws0 ++ ws) ++ extras) stk a σ.
Proof.
move=> Hvf Hf Hwne Hnorm.
move: Hvf Hnorm; move E: (L.Vfix ρ defs i args) => v0 Hvf.
case: Hvf E => [t|t vs' ws' _ _|md ρ' n' b' lbl FVT fvs _ Hmo _ _ Huf|
               md ρ0 n' b' vs0 lbl FVT fvs ws0 _ Hmo _ _ _ _ Huf _|a' args' wa ws' _ _|
               md ρ' defs' i' lbls FVT fvs tcs Hfc Hmo Hwf HFV Huf|
               md ρ' defs' i' args' lbls FVT fvs tcs ws0 d l Hfc Hmo Hwf HFV Huf Hd Hl Hne Hr Hf0|
               md ρf defs' i' lbls FVT fvs tcs d ids b' l n' vs0 ws0 _ Hmo _ _ Huf _ _ _ _ _ _ _
               |n0 cps0 env0 j0 p0 q0 _ _ _ _
               |md ρs defss iis lblss FVTs fvss tcss ds idss bs ls ns vss wss ks cpss _ Hmo _ _ Huf _ _ _ _ _ _ _
               |lc ρc defsc ic argsc _| |] //.
- move=> [-> -> -> ->] Hnorm.
  have [d [l [Hd Hl]]] := fix_code_lbl _ _ _ _ _ Hfc (wf_fix_init _ _ _ Hwf).
  have [ids [b [l' [_ [Hl' [Hd0 _]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => E3; subst l'.
  have Hs : s = entry a (fixv lbls fvs tcs i') (ws ++ extras) stk σ.
    apply: (norm_plain _ _ (lpos l) _ (plain_decode _ _ _ Hd0 ltac:(done) ltac:(done)) Hnorm).
    by rw /entry (fixv_code_val _ _ _ _ _ Hl).
  exists md, lbls, FVT, fvs, tcs, [], d, l; do 8 (split => //).
  by rw Hs /at_fun /entry (fixv_code_val _ _ _ _ _ Hl).
- move=> [-> -> -> ->] Hnorm.
  have [ids [b [l' [_ [Hl' [_ [_ H4]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
  rw Hl in Hl'; case: Hl' => E3; subst l'.
  have Hd1 : decode c (Cpos (lpos l - 1)) = Some (Irestart, lpos l).
    by apply: H4; case: (args') Hne Hr => //= *; lia.
  move: Hnorm; rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (lpos l - 1)) // Hd1 => Hnorm.
  have Hs := step_rel_det _ _ _ _ _ Hnorm (SR_restart _ _ _ _ _ _ _ _ _ _ _ _ Hd1).
  case: Hs => -> {Hnorm}.
  exists md, lbls, FVT, fvs, tcs, ws0, d, l; do 8 (split => //).
  rw /at_fun /entry /= !map_app -!app_assoc !length_app.
  have Hlw : 1 <= #|ws| by case: (ws) Hwne => //= *; lia.
  by congr mkState; lia.
Qed.

(** GRABREC, the recursive argument being a constructor: the body is
    entered with the last function of the block as environment. *)
Lemma grabrec_unfold lbls fvs tcs i l r allx stk a w σ :
  decode c (Cpos (lpos l)) = Some (Igrabrec r, (lpos l + 2)%Z) -> i < #|lbls| ->
  (Z.of_nat #|lbls| < 2 ^ 31)%Z ->
  nth_error allx r = Some w -> is_accu w = false ->
  step_rel c gd (at_fun (lpos l) (fixv lbls fvs tcs i) allx stk a σ)
    (Continue (at_fun (lpos l + 3) (fixv lbls fvs tcs (#|lbls| - 1)) allx stk a σ)).
Proof.
move=> Hd Hi Hn Hw Hacc.
have Hr := nth_error_Some_length Hw.
rw /at_fun (_ : (lpos l + 3 = lpos l + 2 + 1)%Z); first lia.
have Hinfo : imm_of_int (int_of_nat ((#|lbls| - i) * 3 - 1)) = Z.of_nat ((#|lbls| - i) * 3 - 1).
  by apply: imm_of_int_nat; lia.
apply: SR_grabrec Hd _ _ Hacc (fixv_info _ _ _ _ Hi) _; [lia|by rw nth_val_map|].
by rw Hinfo; exact: fixv_grabrec.
Qed.

(** GRABREC, the recursive argument being an accumulator: the fixpoint
    atom, applied to the arguments after it, is returned. *)
Lemma grabrec_accu env l r allx ra e x rest a w σ :
  decode c (Cpos (lpos l)) = Some (Igrabrec r, (lpos l + 2)%Z) ->
  nth_error allx r = Some w -> is_accu w = true ->
  step_rel c gd (at_fun (lpos l) env allx (frame ra e x ++ rest) a σ)
    (Continue (mkState ra rest
       (accu_of (Vblock atom_fix_tag [w; Vclos (Cpos (lpos l + 2)) closure_info
                                              (env :: firstn r allx)])
                (skipn (S r) allx)) e x σ)).
Proof.
move=> Hd Hw Hacc.
have Hr := nth_error_Some_length Hw.
have Hsplit := esym (firstn_skipn_middle _ _ Hw).
have Hlf : #|firstn r allx| = r by rw firstn_length_le; lia.
have Hls : #|skipn (S r) allx| = #|allx| - 1 - r by rw length_skipn; lia.
set A := firstn r allx in Hsplit Hlf *; set B := skipn (S r) allx in Hsplit Hls *.
rw /at_fun {1}Hsplit.
eapply SR_grabrec_accu.
- exact: Hd.
- lia.
- by rw -Hsplit nth_val_map.
- exact: Hacc.
- by rw -Hlf; exact: pop_vals_app.
- exact: (pop_vals_app [w] B _).
- by rw -Hls; exact: pop_vals_map.
- exact: pop_frame_frame.
Qed.

(** GRABREC with at most as many arguments as the recursive one needs:
    the closure whose code is the RESTART before the label. *)
Lemma grabrec_partial env l r allx ra e x rest a σ :
  decode c (Cpos (lpos l)) = Some (Igrabrec r, (lpos l + 2)%Z) -> allx <> [] -> #|allx| <= r ->
  step_rel c gd (at_fun (lpos l) env allx (frame ra e x ++ rest) a σ)
    (Continue (mkState ra rest (Vclos (Cpos (lpos l - 1)) closure_info (env :: allx)) e x σ)).
Proof.
move=> Hd Hne Hr.
have H1 : 1 <= #|allx| by case: (allx) Hne => //= *; lia.
rw /at_fun (_ : (lpos l - 1 = lpos l + 2 - 3)%Z); first lia.
apply: SR_grabrec_partial Hd _ _ (pop_frame_frame _ _ _ _); first lia.
rw (_ : S (#|allx| - 1) = #|allx|); first lia.
exact: pop_vals_map.
Qed.

Lemma vrel_ctor v w : vrel v w -> L.is_ctor_value v -> is_accu w = false.
Proof.
case=> //= t vs ws _ _ _ _; rw /block_val /last_non_constant_constructor_tag.
case: Nat.ltb_spec => Ht //; rw /is_accu /= /closure_tag; case: Z.eqb_spec => //; lia.
Qed.

Lemma vrel_block_inv t vs w :
  vrel (L.Vblock t vs) w ->
  exists ws, w = block_val t ws /\ vs <> [] /\ Forall2 vrel vs ws.
Proof. by inversion 1; subst; eexists. Qed.

(** The tag of a block of the relation is below [2 ^ 62]. *)
Lemma vrel_block_bound t vs w : vrel (L.Vblock t vs) w -> (Z.of_nat t < 2 ^ 62)%Z.
Proof. by inversion 1. Qed.

Lemma vrel_accu_is_accu a args w :
  vrel (L.Vaccu a args) w -> ~ slot sl (L.Vaccu a args) -> is_accu w = true.
Proof.
move=> H Hns; inversion H as [| | | |? ? ? ? _ _| | | |n0 ? ? ? ? ? Hs _ _| | | |]; subst => //.
by case: Hns; exists n0.
Qed.

(** Unfolding the function [i] of a block on a constructor: GRABREC
    enters the body with the last function of the block as
    environment. *)
Lemma fix_unfold_entry ρ defs i args vs d ids b vr wf ws extras ra e x rest a s σ :
  vrel (L.Vfix ρ defs i args) wf -> Forall2 vrel vs ws -> ws <> [] ->
  norm (entry a wf (ws ++ extras) (frame ra e x ++ rest) σ) s ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
  exists md pr p envv FVT wsall,
    step_rel c gd s (Continue (at_fun p envv (wsall ++ extras) (frame ra e x ++ rest) a σ)) /\
    Forall2 vrel (args ++ vs) wsall /\
    body_at md #|ids| pr b p FVT /\ mode_ok md (L.fix_env ρ defs) /\ wf_lamM md (#|ids| + #|L.fix_env ρ defs|) b /\
    env_at (L.fix_env ρ defs) pr envv FVT /\
    (forall vs' ws', Forall2 vrel vs' ws' -> vs' <> [] -> #|vs'| < #|ids| ->
       vrel (L.Vclos (List.rev vs' ++ L.fix_env ρ defs) (#|ids| - #|vs'|) b)
            (Vclos (Cpos (p - 1)) closure_info (envv :: ws'))).
Proof.
move=> Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor.
have [md [lbls [FVT [fvs [tcs [ws0 [d' [l [Hfc [Hmo [Hwf [HFV [Huf [Hf0 [Hd' [Hl Es]]]]]]]]]]]]]]]] :=
  fix_entry _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm.
rw Hd in Hd'; case: Hd' => E; subst d' s.
have [Hba [Hwb Henv]] := fix_body ρ defs i lbls FVT fvs tcs d ids b l Hfc Hmo Hwf HFV Huf Hd Hb Hl.
have [ids' [b' [l' [Hb' [Hl' [Hd0 _]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
rw Hl in Hl'; case: Hl' => E3; subst l'.
have Hfall := Forall2_app Hf0 Hf.
have [w [Hw Hvw]] := Forall2_nth_error_Some _ _ Hfall Hnth.
have Hacc := vrel_ctor _ _ Hvw Hctor.
have Hw' : nth_error ((ws0 ++ ws) ++ extras) (lf_rarg d) = Some w.
  by rw nth_error_app1; [exact: nth_error_Some_length Hw|exact: Hw].
have [Hlen _] := Hfc.
have Hi : i < #|lbls| by rw Hlen; exact: wf_fix_init Hwf.
exists md, (map Koffsetclosure (seq 0 #|defs|)), (lpos l + 3)%Z, (fixv lbls fvs tcs (#|defs| - 1)),
  FVT, (ws0 ++ ws).
split.
  rw -Hlen.
  exact: grabrec_unfold Hd0 Hi ltac:(rw Hlen; exact: (wf_fix_size _ _ _ Hwf)) Hw' Hacc.
do 2 (split => //); split; first exact: mode_ok_app (no_uinst_fix_vals _ _ _) Hmo.
do 2 (split => //).
move=> vs' ws' Hf' Hne' Hlt'.
rw (_ : (lpos l + 3 - 1 = lpos l + 2)%Z); first lia.
apply: (vr_fix_grab _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc Hmo Hwf HFV Huf Hd Hb Hl) => //; lia.
Qed.

(** GRABREC at the entry of the function [i] of a block meets [dyn]. *)
Lemma dyn_grabrec {md} defs lbls tcs0 FVT fvs tcs i l r allx stk a σ :
  fix_code md defs lbls tcs0 FVT -> nth_error lbls i = Some l ->
  decode c (Cpos (lpos l)) = Some (Igrabrec r, (lpos l + 2)%Z) -> allx <> [] ->
  (forall w, r < #|allx| -> nth_error allx r = Some w -> rec_arg_ok w) ->
  gdyn off c (at_fun (lpos l) (fixv lbls fvs tcs i) allx stk a σ).
Proof.
move=> [Hlen [[_ [q Hq]] _]] Hl Hd Hne Hw.
have Hn : 0 < #|allx| by case: (allx) Hne => //= *; lia.
eapply gdyn_at; [exact: Hd| |pend].
rw /dyn_instr /at_fun /fixv /=. split.
- exists (map Cpos (map lpos lbls)), (fvs ++ [Vcodes tcs]), i, q.
  rw !length_map Hlen. split=> //. split=> //. rw -Hlen. exact: nth_error_Some_length Hl.
- move=> Hr v. rw nth_val_map; first lia.
  move=> Hv. apply: Hw Hv. lia.
Qed.

Lemma fix_unfold_dyn ρ defs i args vs d ids b vr wf ws extras ra e x rest a s σ :
  vrel (L.Vfix ρ defs i args) wf -> Forall2 vrel vs ws -> ws <> [] ->
  norm (entry a wf (ws ++ extras) (frame ra e x ++ rest) σ) s ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
  gdyn off c s.
Proof.
move=> Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor.
have [md [lbls [FVT [fvs [tcs [ws0 [d' [l [Hfc [Hmo [Hwf [HFV [Huf [Hf0 [Hd' [Hl Es]]]]]]]]]]]]]]]] :=
  fix_entry _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm.
rw Hd in Hd'; case: Hd' => E; subst d' s.
have [ids' [b' [l' [_ [Hl' [Hd0 _]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
rw Hl in Hl'; case: Hl' => E3; subst l'.
have Hfall := Forall2_app Hf0 Hf.
apply: (dyn_grabrec _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc Hl Hd0).
  exact: ne_app_l _ _ (ne_app_r _ _ Hwne).
move=> w Hr Hw.
have [w' [Hw' Hvw]] := Forall2_nth_error_Some _ _ Hfall Hnth.
rw nth_error_app1 in Hw; first exact: nth_error_Some_length Hw'.
rw Hw in Hw'; case: Hw' => Ew; subst w'.
apply: vrel_rec_arg Hvw _. by left.
Qed.

End World.

(** ** The world of the simulation

    The rest of the section states the simulation in a world [W], and for
    every larger world ([P_evalA] etc.); the lemmas of the section above
    are used in these worlds (their world is implicit here). *)
Arguments PostN_nopop {W}.
Arguments PostN_pre {W}.
Arguments Post_none {W}.
Arguments Post_pre {W}.
Arguments arel_atom_ok {W}.
Arguments call_body {W md}.
Arguments clos_entry {W}.
Arguments compile_fv_run {W}.
Arguments univ_fv_run {W}.
Arguments env_rel_push {W}.
Arguments env_rel_rec_ok {W}.
Arguments env_rel_regs {W}.
Arguments finish {W}.
Arguments fix_body {W md}.
Arguments fix_body_slots {W md}.
Arguments fix_entry {W}.
Arguments fix_unfold_dyn {W}.
Arguments fix_unfold_entry {W}.
Arguments norm_entry {W}.
Arguments norm_gstar {W}.
Arguments npops_sp {W}.
Arguments partial_ret {W md}.
Arguments poly_partial_ret {W}.
Arguments call_poly_body {W}.
Arguments var_ok {W}.
Arguments vrel_accu_is_accu {W}.
Arguments vrel_block_inv {W}.
Arguments vrel_block_bound {W}.
Arguments vrel_code_val {W}.
Arguments vrel_ctor {W}.
Arguments vrel_rec_arg {W}.

Arguments cofix_body_env_gen {W md}.
Arguments cofix_body_vrel {W md}.
Arguments cofix_body_pre {W md}.
Arguments partial_cofix_ret {W md}.

Variable W : world.

#[local] Abbreviation vrel := (vrelW W).
#[local] Abbreviation arel := (arelW W).
#[local] Abbreviation cell_ok := (cell_okW W).
#[local] Abbreviation store_inv := (store_invW W).
#[local] Abbreviation const_slots := (const_slotsW W).
#[local] Abbreviation rec_rel := (rec_relW W).
#[local] Abbreviation env_rel := (env_relW W).
#[local] Abbreviation fv_rel := (fv_relW W).
#[local] Abbreviation done_ret := (done_retW W).
#[local] Abbreviation PostN := (PostNW W).
#[local] Abbreviation Post := (PostW W).
#[local] Abbreviation P_eval := (P_evalW W).
#[local] Abbreviation P_args := (P_argsW W).
#[local] Abbreviation P_apply := (P_applyW W).
#[local] Abbreviation P_force := (P_forceW W).

(** After RETURN, back in the caller or applying the value to the
    remaining arguments. *)
Lemma raw_ret_done W0 v w extras ra e x rest σ :
  vrelW W0 v w -> store_invW W0 σ -> (extras <> [] -> is_fun v) ->
  exists s', star (raw_ret w extras ra e x rest σ) s' /\ retrelW W0 extras v w /\
    done_retW W0 v w extras ra e x rest s'.
Proof.
move=> Hv Hσ Hf; case: extras Hf => [|y ys] Hf.
  by exists (raw_ret w [] ra e x rest σ); split; first exact: star_refl.
have [s'' Hn] := norm_entry (W:=W0) v w w (y :: ys) ra e x rest σ Hv (Hf ltac:(discriminate))
  ltac:(discriminate) Hσ.
exists s''; split; first exact: (norm_gstar (W:=W0) _ _ _ _ _ _ _ Hv Hn).
by split => //; exists w, σ; split => //; split => //; left.
Qed.

(** The call of the body of a cofixpoint ([mk_cofix_body]) with all
    its arguments: the body runs, its continuation overwrites the atom of
    the self accumulator and returns. *)
Lemma call_cofix_body {md} W0 ρ0 N b lb envv ls vsall wsall extras ra e x rest a v σ :
  P_evalW W0 (List.rev vsall ++ ρ0) b v -> cofix_body_at W0 md ρ0 N b lb envv ls ->
  Forall2 (vrelW W0) vsall wsall -> #|wsall| = N -> (extras <> [] -> is_fun v) ->
  store_invW W0 σ ->
  exists W' w s',
    wle W0 W' /\
    star (at_fun (lpos lb) envv (Vref ls :: wsall ++ extras) (frame ra e x ++ rest) a σ) s' /\
    retrelW W' extras v w /\ done_retW W' v w extras ra e x rest s'.
Proof.
move=> IH Hcb Hf HN Hfx Hσ.
have Hls : nth_error W0 ls = Some self_mark.
  by case: Hcb => [? [? [? [? [? [? [? [? [? [? [? [? [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ ?]]]]]]]]]]]]]]]]]]]]]]]]].
have [r [FVT [st [body [st' [s2 [Hs2 [Hcomp [Hok [Hpre [Hfuns [Hcenv1 [Hmo1 [Hwfb [Hm2 Henv1]]]]]]]]]]]]]]] :=
  cofix_body_pre (W:=W0) ρ0 N b lb envv ls vsall wsall extras (frame ra e x ++ rest) a σ Hcb Hf HN.
set R1 := mkRegs _ _ _ _ _ in Hm2 Henv1.
have := IH md r (N + 1) (cont_cofix N) body st st' FVT 1
  s2 R1 Hmo1 Hwfb Hcomp Hok Hpre Hfuns Hcenv1 Hm2 Henv1 Hσ (Nat.le_0_l _) ltac:(by []).
rw /PostW /= => -[W1 [wr [s3 [HW1 [Hs3 [Hvr [Hinv1 Hm3]]]]]]].
set σ3 := st_store s3 in Hinv1 Hm3.
(* the self cell after the body *)
have Hls1 := wle_nth _ _ _ _ HW1 Hls.
have [cl3 [Hcl3 Hok3]] := store_invW_nth _ _ _ _ Hinv1 Hls1.
case: Hok3 => [[? [? [? [? [? [? [? [? [? [? [? [E _]]]]]]]]]]]]|[_ [Hargs3 Hat3]]].
  by move: E; rw /self_mark.
have [t3 [r3 Hat3']] : exists t r0, cell_atom cl3 = Vblock t (Vint 0 :: r0).
  by case: Hat3 => [->|[r0 ->]]; eexists _, _.
have [σ4 [Hset Hs4]] := cont_cofix_ret N s3 _ ls wsall extras ra e x rest cl3 t3 (Vint 0) r3
  Hm3 ltac:(by rw /R1 /= map_app -app_assoc) erefl HN Hcl3 Hat3'
  ltac:(by move=> /Hfx Hfun; exact: (vrel_code_val (W:=W1) _ _ Hvr Hfun)).
have Hinv4 : store_invW W1 σ4.
  apply: (store_invW_set _ _ _ _ _ _ _ Hinv1 Hls1 Hcl3 _ _ Hset); first by rw Hat3'.
  by right; split => //; split => //; right; eexists.
have [s' [Hs' [Hret Hdone]]] := raw_ret_done W1 v wr extras ra e x rest σ4 Hvr Hinv4 Hfx.
exists W1, wr, s'; split => //; split => //.
by apply: (star_trans _ _ _ _ _ Hs2); apply: (star_trans _ _ _ _ _ Hs3);
  apply: (star_trans _ _ _ _ _ Hs4).
Qed.

(** The statements of the simulation, in every world larger than [W]
    (the induction hypotheses are used in the worlds the sub-evaluations
    reach). *)
Definition P_evalA (ρ : L.env) (t : lambda) (v : L.value) : Prop :=
  forall W', wle W W' -> P_evalW W' ρ t v.
Definition P_argsA (ρ : L.env) (ls : list lambda) (vs : list L.value) : Prop :=
  forall W', wle W W' -> P_argsW W' ρ ls vs.
Definition P_applyA (f : L.value) (vs : list L.value) (v : L.value) : Prop :=
  forall W', wle W W' -> P_applyW W' f vs v.
Definition P_forceA (v w : L.value) : Prop :=
  forall W', wle W W' -> P_forceW W' v w.

(** The value of a polymorphic constant applied to an instance is the
    value of its body in the instance: the simulation of that body. *)
Definition P_headA (ρ : L.env) (t : lambda) (v : L.value) : Prop :=
  forall kn u mask b u', t = Lconst kn u -> u <> [] -> G kn = Some (BCdefined_poly #|u| mask b) ->
    L.inst_eval (L.cur_inst ρ) u = Some u' ->
    eval_ok [L.Vuinst u'] (poly_inst_body b) v /\ P_evalA [L.Vuinst u'] (poly_inst_body b) v.


(** ** Matches *)

(** How the branches of a match end: [Return k] (tail position) or
    [Branch l] (the frame pushed by PUSH_RETADDR returns to [l]). *)
Definition mode (cont : bytecodes) (tt : nat) (R : regs) (sz szb : nat) (branch : instruction)
    (annot : annot_switch) (Rb : regs) : Prop :=
  r_accu Rb = r_accu R /\ r_env Rb = r_env R /\
  ((exists k, ret_drop cont = Some k /\ branch = Kreturn k /\ szb = sz /\ tailcall annot = true /\
              r_sp Rb = r_sp R /\ r_extra Rb = r_extra R) \/
   (exists l, branch = Kjump /\ szb = sz + 3 /\ tailcall annot = false /\
      r_sp Rb = frame (Cpos (lpos l)) (r_env R) (r_extra R) ++ r_sp R /\ r_extra Rb = 0 /\
      forall R2, rpend off R2 -> matchk cont (at_pc (Cpos (lpos l)) R2) R2)).

Lemma dd_dd l : dd (dd l) = dd l.
Proof. by elim: l => [|i l IH] //; case: i. Qed.

Lemma case_spec {md} n r ci pt a brs sz cont st code st' :
  wf_lamM md n (Lcase ci pt a brs) -> compile_lam (gmode md) r (Lcase ci pt a brs) sz cont st = (code, st') ->
  fv_ok st ->
  exists code_sw st_a lsw lc lb lacc typ annot c3 branch szb,
    compile_lam (gmode md) r a sz code_sw st_a = (code, st') /\ fv_ok st_a /\ st_le st st_a /\
    ((exists k, ret_drop cont = Some k /\ branch = Kreturn k /\ szb = sz /\ tailcall annot = true /\
        code_sw = Klabel lsw :: Kswitch lc lb :: Klabel lacc ::
                  Kmakeswitchblock typ lsw annot sz :: branch :: c3) \/
     (exists l A c', branch = Kjump /\ szb = sz + 3 /\ tailcall annot = false /\
        code_sw = Kpush_retaddr l :: Klabel lsw :: Kswitch lc lb :: Klabel lacc ::
                  Kmakeswitchblock typ lsw annot sz :: branch :: c3 /\
        c3 = A ++ Klabel l :: c' /\ (Klabel l :: c' = cont \/ c' = cont))) /\
    #|lc| = #|constant_branches brs| /\
    #|lb| = Nat.min (S #|nonconstant_branches brs|) (S last_non_constant_constructor_tag) /\
    nth_error lb 0 = Some lacc /\
    (forall t b, nth_error (constant_branches brs) t = Some b ->
       exists l A ct st1 aux st2 X,
         nth_error lc t = Some l /\ fv_ok st1 /\ st_le st st1 /\ st_le st2 st_a /\
         compile_lam (gmode md) r b szb (branch :: ct) st1 = (aux, st2) /\
         c3 = A ++ Klabel l :: X /\ (X = aux \/ Klabel l :: X = aux)) /\
    (exists le,
       #|le| = S #|nonconstant_branches brs| - last_non_constant_constructor_tag /\
       nested_entry lb le c3 /\
       forall t ids b, nth_error (nonconstant_branches brs) t = Some (ids, b) ->
         exists ct st1 aux st2,
           fv_ok st1 /\ st_le st st1 /\ st_le st2 st_a /\
           compile_lam (gmode md) (push_param #|ids| szb r) b (szb + #|ids|)
             (add_pop #|ids| (branch :: ct)) st1 = (aux, st2) /\
           block_entry lb le c3 (S t) #|ids| aux) /\
    (exists st1 tcode st2 mx X,
       fv_ok st1 /\ st_le st st1 /\ st_le st2 st_a /\
       compile_lam (gmode md) r pt sz [Kpop sz; Kstop] st1 = (tcode, st2) /\
       In (Klabel typ :: X) (cs_funs st_a) /\
       (X = ensure_stack_capacity mx tcode \/ Klabel typ :: X = ensure_stack_capacity mx tcode)) /\
    (forall k, branch = Kreturn k -> tail_ret cont = Some k) /\
    rtbl annot = ge_rtbl ge (ci_ind ci).
Proof.
move=> Hwf Hc Hok.
rw compile_lam_case in Hc.
apply bind_inv in Hc as [[] [s1 [E1 Hc]]].
apply bind_inv in Hc as [[br cont1] [s2 [E2 Hc]]]; cbv beta iota zeta in Hc.
apply bind_inv in Hc as [max0 [s3 [E3 Hc]]].
apply bind_inv in Hc as [[] [s4 [E4 Hc]]].
apply bind_inv in Hc as [tcode [s5 [E5 Hc]]].
apply bind_inv in Hc as [max_ret [s6 [E6 Hc]]].
apply bind_inv in Hc as [[] [s7 [E7 Hc]]].
apply bind_inv in Hc as [[lbl_typ fcode] [s8 [E8 Hc]]]; cbv beta iota zeta in Hc.
apply bind_inv in Hc as [[] [s9 [E9 Hc]]].
apply bind_inv in Hc as [lsw [s10 [E10 Hc]]].
have [L1 O1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [L2 O2] := mono_make_branch _ _ _ _ E2 O1.
have [L3 O3] := mono_get_max _ _ _ E3 O2.
have [L4 O4] := mono_set_max _ _ _ _ E4 O3.
have [L5 O5] := compile_lam_mono _ _ _ _ _ _ _ _ E5 O4.
have [L6 O6] := mono_get_max _ _ _ E6 O5.
have [L7 O7] := mono_set_max _ _ _ _ E7 O6.
have [L8 O8] := mono_label_code _ _ _ _ E8 O7.
have [L9 O9] := mono_push_fun _ _ _ _ E9 O8.
have [L10 O10] := mono_new_label _ _ _ E10 O9.
have [szb [branch [is_tc Eb]]] : exists szb branch is_tc,
    match br with Return k => (sz, Kreturn k, true) | Branch _ => (sz + 3, Kjump, false) end =
    (szb, branch, is_tc) by case: br {E2 Hc}; eexists _, _, _.
rw Eb in Hc; cbv beta iota zeta in Hc.
have Hbr : branch = Kjump \/ exists k, branch = Kreturn k.
  by case: br Eb {E2 Hc} => [k|l] [_ <- _]; [right; exists k|left].
apply bind_inv in Hc as [leb [s11 [E11 Hc]]].
have Hleb := length_alloc_labels _ _ _ _ E11.
have [L11 O11] := mono_alloc_labels _ _ _ _ E11 O10.
apply bind_inv in Hc as [[lb0 c0] [s12 [E12 Hc]]]; cbv beta iota zeta in Hc.
set nb := #|nonconstant_branches brs| in Hleb Hc E12 *.
have [L12 [O12 [Hlb0 [[A0 HA0] [Hdd0 Hnest0]]]]] : st_le s11 s12 /\ fv_ok s12 /\
    #|lb0| = Nat.min (S nb) (S last_non_constant_constructor_tag) /\
    (exists A0, c0 = A0 ++ dd cont1) /\ dd c0 = c0 /\
    (leb <> [] -> exists l, nth_error lb0 last_non_constant_constructor_tag = Some l /\
       c0 = Klabel l :: Kpush :: Kfield 0 :: Kswitch leb [] :: dd cont1).
{ have Hrl := repeat_length 0 (Nat.min (S nb) (S last_non_constant_constructor_tag)).
  move: E12; case: Nat.eqb_spec => Hne.
  - move=> [<- <- <-]; split; first exact: st_le_refl.
    split; first done.
    split; first exact: Hrl.
    split; first by exists [].
    split; first exact: dd_dd.
    by rw Hne in Hleb; case: (leb) Hleb.
  - move=> E12; apply bind_inv in E12 as [[lbn cn] [s12' [E12 [= <- <- <-]]]].
    have [L12 O12] := mono_label_code _ _ _ _ E12 O11.
    have Ecn : cn = Klabel lbn :: Kpush :: Kfield 0 :: Kswitch leb [] :: dd cont1.
      by case: (label_code_sfx _ _ _ _ _ E12) => [//|[_ [c' Ec']]].
    have Hlt : last_non_constant_constructor_tag <
        #|repeat 0 (Nat.min (S nb) (S last_non_constant_constructor_tag))|.
      by rw Hrl; move: Hne; rw /last_non_constant_constructor_tag; lia.
    split => //; split => //; split.
      by etransitivity; [exact: (length_set_nth (repeat 0 (Nat.min (S nb)
        (S last_non_constant_constructor_tag))) last_non_constant_constructor_tag lbn)|exact: Hrl].
    split; first by exists [Klabel lbn; Kpush; Kfield 0; Kswitch leb []]; rw Ecn.
    split; first by rw Ecn.
    move=> _; exists lbn; split => //.
    exact: (nth_error_set_nth_eq _ _ lbn Hlt). }
apply bind_inv in Hc as [[lc c2] [s13 [E13 Hc]]]; cbv beta iota zeta in Hc.
apply bind_inv in Hc as [[lb' c3] [s14 [E14 Hc]]]; cbv beta iota zeta in Hc.
apply bind_inv in Hc as [m [s15 [E15 Hc]]].
apply bind_inv in Hc as [[] [s16 [E16 Hc]]].
apply bind_inv in Hc as [[lacc code_accu] [s17 [E17 Hc]]]; cbv beta iota zeta in Hc.
have [L13 O13] := mono_const_loop (gmode md) r szb branch c0 (constant_branches brs)
  (fun b _ cenv sz cont => compile_lam_mono _ cenv b sz cont) _ _ _ E13 O12.
have [L14 O14] := mono_block_loop (gmode md) r szb branch leb _ c2 0 _
  (fun ids b _ cenv sz cont => compile_lam_mono _ cenv b sz cont) _ _ _ E14 O13.
have [L15 O15] := mono_get_max _ _ _ E15 O14.
have [L16 O16] := mono_set_max_stack_size _ _ _ _ E16 O15.
have [L17 O17] := mono_label_code _ _ _ _ E17 O16.
have L0_10 : st_le st s10.
  apply: (st_le_trans _ _ _ L1); apply: (st_le_trans _ _ _ L2).
  apply: (st_le_trans _ _ _ L3); apply: (st_le_trans _ _ _ L4).
  apply: (st_le_trans _ _ _ L5); apply: (st_le_trans _ _ _ L6).
  apply: (st_le_trans _ _ _ L7); apply: (st_le_trans _ _ _ L8).
  exact: (st_le_trans _ _ _ L9 L10).
have L10_12 : st_le s10 s12 := st_le_trans _ _ _ L11 L12.
have L14_17 : st_le s14 s17.
  apply: (st_le_trans _ _ _ L15); exact: (st_le_trans _ _ _ L16 L17).
have [Hlc [[A1 HA1] [Hdd2 Hcb]]] := const_loop_spec (gmode md) r szb branch c0 _ s12 lc c2 s13
  E13 O12 Hbr Hdd0.
have [Hlb [[A2 HA2] [Hdd3 [H0 [H245 Hbb]]]]] := block_loop_spec (gmode md) r szb branch leb _ c2 0 _ s13
  lb' c3 s14 E14 O13 Hbr Hdd2 ltac:(rw Hleb -/nb; lia) ltac:(rw Hlb0 -/nb; lia).
have Eca : code_accu = Klabel lacc :: Kmakeswitchblock lbl_typ lsw
    {| rtbl := ge_rtbl (gmode md) (ci_ind ci); tailcall := is_tc; max_stack_size := m - sz |} sz
    :: branch :: c3.
  by case: (label_code_sfx _ _ _ _ _ E17) => [//|[_ [c' Ec']]].
subst code_accu.
pose annot := {| rtbl := ge_rtbl (gmode md) (ci_ind ci); tailcall := is_tc; max_stack_size := m - sz |}.
have Hlen' : #|set_nth lb' 0 lacc| = Nat.min (S nb) (S last_non_constant_constructor_tag).
  by rw length_set_nth Hlb.
exists (match br with
        | Return _ => Klabel lsw :: Kswitch lc (set_nth lb' 0 lacc) :: Klabel lacc ::
                      Kmakeswitchblock lbl_typ lsw annot sz :: branch :: c3
        | Branch lbl => Kpush_retaddr lbl :: Klabel lsw :: Kswitch lc (set_nth lb' 0 lacc) ::
                      Klabel lacc :: Kmakeswitchblock lbl_typ lsw annot sz :: branch :: c3
        end), s17, lsw, lc, (set_nth lb' 0 lacc), lacc, lbl_typ, annot, c3, branch, szb.
split => //; split => //.
split; first by apply: (st_le_trans _ _ _ L0_10); apply: (st_le_trans _ _ _ L10_12);
  apply: (st_le_trans _ _ _ L13); apply: (st_le_trans _ _ _ L14).
split.
{ case: (make_branch_spec _ _ _ _ _ E2) => [[k [Ebr [Ec1 Hrd]]]|[l [c' [Ebr [Ec1 Hc']]]]];
    subst br; move: Eb => [Ez Ebr2 Etc]; subst szb branch is_tc.
  - by left; exists k.
  - right; exists l, (A2 ++ A1 ++ A0), c'; do 4 (split => //).
    split; first by rw HA2 HA1 HA0 Ec1 /= !app_assoc.
    by rw -Ec1. }
split; first done.
split; first done.
split; first by rw nth_error_set_nth_eq //; rw Hlb Hlb0; lia.
split; [|split; [|split]].
- move=> t b Hb.
  have [l [A [ct [st1 [aux [st2 [X [Hl [Ok1 [Le1 [Le2 [Hcomp [HX HXa]]]]]]]]]]]]] := Hcb t b Hb.
  exists l, (A2 ++ A), ct, st1, aux, st2, X; do 2 (split => //).
  split; first exact: st_le_trans _ _ _ L0_10 (st_le_trans _ _ _ L10_12 Le1).
  split; first by apply: (st_le_trans _ _ _ Le2); exact: (st_le_trans _ _ _ L14 L14_17).
  split => //; split => //.
  by rw HA2 HX app_assoc.
- exists leb; split; first exact: Hleb.
  split.
  { move=> /Hnest0 [l [Hl Ec0]]; exists l, (A2 ++ A1), (dd cont1); split.
      by rw nth_error_set_nth_neq // H245.
    by rw HA2 HA1 Ec0 app_assoc. }
  move=> t ids b Hb.
  have [ct [st1 [aux [st2 [Ok1 [Le1 [Le2 [Hcomp [l [A HX]]]]]]]]]] := Hbb t ids b Hb.
  exists ct, st1, aux, st2; split => //.
  split; first by apply: (st_le_trans _ _ _ L0_10); apply: (st_le_trans _ _ _ L10_12);
    exact: (st_le_trans _ _ _ L13 Le1).
  split; first exact: (st_le_trans _ _ _ Le2 L14_17).
  split => //; exists l, A; move: HX; case: Nat.ltb => -[Hl ->]; split => //.
  by rw nth_error_set_nth_neq.
- have L9_17 : st_le s9 s17.
    apply: (st_le_trans _ _ _ L10); apply: (st_le_trans _ _ _ L10_12);
    apply: (st_le_trans _ _ _ L13).
    exact: (st_le_trans _ _ _ L14 L14_17).
  have Hin : In fcode (cs_funs s17).
    have [_ [[fs Efs] _]] := L9_17; rw Efs; apply/in_or_app; right.
    by move: E9; rw /push_fun => -[<-]; left.
  have L0_4 : st_le st s4.
    apply: (st_le_trans _ _ _ L1); apply: (st_le_trans _ _ _ L2).
    exact: (st_le_trans _ _ _ L3 L4).
  have L5_17 : st_le s5 s17.
    apply: (st_le_trans _ _ _ L6); apply: (st_le_trans _ _ _ L7).
    exact: (st_le_trans _ _ _ L8 (st_le_trans _ _ _ L9 L9_17)).
  case: (label_code_sfx _ _ _ _ _ E8) => [Ef|[Ef [c' Ec']]]; rw Ef in Hin.
  + by exists s4, tcode, s5, max_ret, (ensure_stack_capacity max_ret tcode); do 5 (split => //); left.
  + by exists s4, tcode, s5, max_ret, c'; do 5 (split => //); [rw -Ec'|right].
- split; last by rw /= ge_rtbl_gmode.
  move=> k Ek; subst branch.
  destruct br as [k'|l].
  + by move: Eb => [= _ <- _]; exact: make_branch_tail E2.
  + by case: Eb.
Qed.

(** [PostW_pre] for registers given by their fields: a post-condition
    depends on the registers through [sp], [env] and [extra] only. *)
Lemma PostW_pre_regs V V' cont v s s' R R' :
  wle V V' -> star s s' ->
  r_sp R' = r_sp R -> r_env R' = r_env R -> r_extra R' = r_extra R ->
  PostW V' cont v s' R' -> PostW V cont v s R.
Proof.
move=> HV Hs E1 E2 E3 H.
apply: (PostW_pre V V' cont v s s' R (r_accu R') (r_store R') HV Hs).
by case: R R' E1 E2 E3 H => ? ? ? ? ? [? ? ? ? ?] /= -> -> ->.
Qed.

Lemma arelW_not_cofix V a wa : arelW V a wa -> is_cofix_atom wa = false.
Proof. by case. Qed.

Lemma reach_switch cont tt R sz szb lsw lc lb lacc typ annot c3 branch code_sw s1 w :
  ((exists k, ret_drop cont = Some k /\ branch = Kreturn k /\ szb = sz /\ tailcall annot = true /\
      code_sw = Klabel lsw :: Kswitch lc lb :: Klabel lacc ::
                Kmakeswitchblock typ lsw annot sz :: branch :: c3) \/
   (exists l A c', branch = Kjump /\ szb = sz + 3 /\ tailcall annot = false /\
      code_sw = Kpush_retaddr l :: Klabel lsw :: Kswitch lc lb :: Klabel lacc ::
                Kmakeswitchblock typ lsw annot sz :: branch :: c3 /\
      c3 = A ++ Klabel l :: c' /\ (Klabel l :: c' = cont \/ c' = cont))) ->
  matchk code_sw s1 (set_accu R w) ->
  exists Rb, star s1 (at_pc (Cpos (lpos lsw)) Rb) /\
    placed (lpos lsw) (emit_code (Kswitch lc lb :: Klabel lacc ::
                                  Kmakeswitchblock typ lsw annot sz :: branch :: c3)) /\
    mode cont tt (set_accu R w) sz szb branch annot Rb /\ r_store Rb = r_store R.
Proof.
set SW := Kswitch lc lb :: Klabel lacc :: Kmakeswitchblock typ lsw annot sz :: branch :: c3.
have Hsw : forall q R1, matchk SW (at_pc (Cpos q) R1) R1 -> placed q (emit_code SW).
  move=> q R1 Hm; have [q' [Es Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm erefl.
  by move: Es => [->]; rw emit_code_step step1_ctrl.
move=> [[k [Hrd [Eb [Esz [Htc Ec]]]]]|[l [A [c' [Eb [Esz [Htc [Ec [Ec3 Hc']]]]]]]]] Hm; subst code_sw.
- have [q [Hpc [Hl Hm']]] := matchk_label _ _ _ _ _ _ _ _ Hm.
  have Es1 : s1 = at_pc (Cpos q) (set_accu R w).
    have [q' [Es _]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm' erefl.
    by move: Hpc; rw Es /= => -[->].
  subst s1; exists (set_accu R w); rw Hl; split; first exact: star_refl.
  split; first exact: Hsw Hm'.
  split => //; split => //; split => //; left; exists k; do 4 (split => //).
- have [q [Es1 [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm erefl erefl erefl.
  subst s1.
  set p := (q + isize (emit_instr (Kpush_retaddr l)))%Z in Hd Hpl.
  set Rb := mkRegs (frame (Cpos (lpos l)) (r_env R) (r_extra R) ++ r_sp R) w (r_env R) 0
                   (r_store R).
  have Hl : lpos lsw = p by move: Hpl; rw emit_code_step /= => -[].
  have HplSW : placed p (emit_code SW) by move: Hpl; rw emit_code_step /= => -[].
  exists Rb; rw Hl; split; first by apply: star_one; [apply: SR_push_retaddr Hd|gsafe].
  split => //; split => //; split => //; split => //; right; exists l; do 5 (split => //).
  move=> R2 HR2.
  have Hpll : placed (lpos l) (emit_code (Klabel l :: c')).
    apply: (placed_label _ _ _ _ (Kswitch lc lb :: Klabel lacc ::
      Kmakeswitchblock typ lsw annot sz :: branch :: A) _ _ p).
    by move: HplSW; rw /SW Ec3.
  case: Hc' => [<-|<-]; first at_code.
  by move: Hpll; rw emit_code_step /= => -[_ Hpl']; at_code.
Qed.

Lemma branch_post V cont tt R sz szb branch annot Rb s1 sb v L ct Rb' :
  mode cont tt R sz szb branch annot Rb -> star s1 sb ->
  r_sp Rb' = L ++ r_sp Rb -> r_env Rb' = r_env Rb -> r_extra Rb' = r_extra Rb ->
  pops_ok cont R ->
  PostW V (add_pop #|L| (branch :: ct)) v sb Rb' -> PostW V cont v s1 R.
Proof.
move=> [Ea [Ee [[k [Ek [Eb [_ [_ [Esp Ex]]]]]]|[l [Eb [_ [_ [Esp [Ex Hc]]]]]]]]] Hs E1 E2 E3 Hnp;
  subst branch.
- rw /PostW Ek (_ : ret_drop (add_pop #|L| (Kreturn k :: ct)) = Some (#|L| + k)) //.
  move=> H extras ra e x rest Hf [L0 [F1 [F2 F3]]].
  have [W' [w [s' [HW [Hs' Hw]]]]] := H extras ra e x rest Hf
    ltac:(exists (L ++ L0); rw E1 Esp F1 -app_assoc length_app E3 Ex; split => //; lia).
  by exists W', w, s'; split => //; split => //; apply: star_trans Hs Hs'.
- have Er : ret_drop (add_pop #|L| (Kjump :: ct)) = Some #|L|.
    by rw /=; case: Nat.eqb_spec => [->|_] //=; rw Nat.add_0_r.
  rw {1}/PostW Er => H.
  have [W' [w [s' [HW [Hs' [Hw [Hd Hst]]]]]]] := H [] (Cpos (lpos l)) (r_env R) (r_extra R)
    (r_sp R) ltac:(done) ltac:(exists L; rw E1 Esp E3 Ex; split => //).
  have Hm2 := Hc (mkRegs (r_sp R) w (r_env R) (r_extra R) (st_store s'))
    ltac:(by case: Hnp; rw /rpend /=; lia).
  rw /at_pc /= -Hd in Hm2.
  apply: (PostW_pre_regs V W' _ _ _ s' _ _ HW (star_trans _ _ _ _ _ Hs Hs') _ _ _
            (finish (W:=W') _ _ _ _ Hm2 Hw Hst Hnp)) => //.
Qed.

Lemma branch_env V r sz szb tt cont R w branch annot Rb ρ FV :
  mode cont tt (set_accu R w) sz szb branch annot Rb -> cenv_ok r sz tt ->
  env_relW V ρ r sz FV R -> cenv_ok r szb 0 /\ env_relW V ρ r szb FV Rb.
Proof.
move=> [_ [Ee [[k [_ [_ [-> [_ [Esp Ex]]]]]]|[l [_ [-> [_ [Esp [Ex _]]]]]]]]] Hc He.
- split; first exact: (cenv_ok_le _ _ _ _ (Nat.le_0_l _) Hc).
  by move: He; rw /env_relW /univ_relW Esp Ee Ex.
- split; first exact: (cenv_ok_le _ _ _ _ (Nat.le_0_l _) (cenv_ok_push _ _ _ 3 Hc)).
  exact: (env_rel_push (W:=V) _ _ _ _ R Rb (frame (Cpos (lpos l)) (r_env R) (r_extra R)) _ Hc Esp Ee
            ltac:(by rw Ex; lia) He).
Qed.

Lemma mode_rpend cont tt R sz szb branch annot Rb :
  mode cont tt R sz szb branch annot Rb -> rpend off R -> rpend off Rb.
Proof.
rw /rpend => -[_ [_ [[k [_ [_ [_ [_ [-> ->]]]]]]|[l [_ [_ [_ [-> [-> _]]]]]]]]] //; lia.
Qed.

Lemma mode_branch cont tt R sz szb branch annot Rb :
  mode cont tt R sz szb branch annot Rb -> forall ct, add_pop 0 (branch :: ct) = branch :: ct.
Proof. by move=> [_ [_ [[k [_ [-> _]]]|[l [-> _]]]]]. Qed.

Lemma mode_nopop cont tt R sz szb branch annot Rb :
  mode cont tt R sz szb branch annot Rb -> forall ct, ~~ pop_head (branch :: ct).
Proof. by move=> [_ [_ [[k [_ [-> _]]]|[l [-> _]]]]]. Qed.

Lemma mode_npops cont tt R sz szb branch annot Rb :
  mode cont tt R sz szb branch annot Rb -> forall n ct, npops (add_pop n (branch :: ct)) <= n.
Proof.
move=> [_ [_ [[k [_ [-> _]]]|[l [-> _]]]]] n ct /=; first lia.
by case: (n =? 0) => /=; lia.
Qed.

Lemma switch_placed lc lb rest q :
  placed q (emit_code (Kswitch lc lb :: rest)) ->
  placed q (emit_instr (Kswitch lc lb) ++ emit_code rest).
Proof. by rw emit_code_step step1_ctrl. Qed.

(** The code of a branch, at its label. *)
Lemma branch_at A l X aux q R :
  placed q (emit_code (A ++ Klabel l :: X)) -> (X = aux \/ Klabel l :: X = aux) -> rpend off R ->
  matchk aux (at_pc (Cpos (lpos l)) R) R.
Proof.
move=> /placed_label Hpl HX HpR; case: HX => <-; last exact: matchk_at Hpl HpR.
have [? [_ [_ Hm]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ R Hpl HpR).
exact: Hm.
Qed.

(** A function code segment starting with a label, at the label. *)
Lemma label_placed q l X E :
  placed q (emit_code (Klabel l :: X)) -> (X = E \/ Klabel l :: X = E) ->
  placed (lpos l) (emit_code E).
Proof.
move=> Hpl; have := Hpl; rw emit_code_step /= => -[El Hpl'] [<-|<-]; rw El //.
Qed.

Lemma glob_ok_le st1 st2 FV : st_le st1 st2 -> glob_ok st2 FV -> glob_ok st1 FV.
Proof. by move=> H [H1 H2]; split; [exact: prefix_le H H1|exact: funs_le H H2]. Qed.

(** The branches of a match return with [RETURN sz] in tail position. *)
Lemma mode_tail cont tt R sz szb branch annot Rb :
  mode cont tt R sz szb branch annot Rb ->
  (forall k, branch = Kreturn k -> tail_ret cont = Some k) ->
  (forall k, tail_ret cont = Some k -> k = sz) ->
  forall n ct k, tail_ret (add_pop n (branch :: ct)) = Some k -> k = szb + n.
Proof.
move=> [_ [_ [[k0 [_ [-> [-> _]]]]|[l [-> _]]]]] Ht Htr n ct k.
- by rw tail_ret_add_pop /= => -[<-]; rw (Htr _ (Ht _ erefl)); lia.
- by rw tail_ret_add_pop.
Qed.

Lemma mode_tail0 cont tt R sz szb branch annot Rb :
  mode cont tt R sz szb branch annot Rb ->
  (forall k, branch = Kreturn k -> tail_ret cont = Some k) ->
  (forall k, tail_ret cont = Some k -> k = sz) ->
  forall ct k, tail_ret (branch :: ct) = Some k -> k = szb.
Proof.
move=> Hm Ht Htr ct k; have := mode_tail _ _ _ _ _ _ _ _ Hm Ht Htr 0 ct k.
by rw (mode_branch _ _ _ _ _ _ _ _ Hm ct) Nat.add_0_r.
Qed.

Lemma fields_from_block t fs k n :
  k + n <= #|fs| -> fields_from (Vblock t fs) k n = Some (firstn n (skipn k fs)).
Proof.
elim: n k => [|n IH] k Hk //.
have [x Hx] : exists x, nth_error fs k = Some x.
  by case E: (nth_error fs k) => [x|]; [exists x|move/nth_error_None: E; lia].
rw /= Hx IH; first lia.
congr Some; elim: k fs Hx {Hk IH} => [|k IH] [|y fs] //=; first by case=> ->.
exact: IH.
Qed.

Lemma fields_from_all t fs : fields_from (Vblock t fs) 0 #|fs| = Some fs.
Proof. by rw fields_from_block // skipn_0 firstn_all. Qed.

(** SWITCH on a constructor with fields runs to the code of its branch
    with the fields pushed. Below 245 the block entry of the tag is
    PUSHFIELDS; from 245 on the block is nested ([block_val]): entry 245
    pushes it and switches on its field 0 ([nested_entry]), and the
    branch reloads it, pops it, pushes its fields and pops the field 0
    ([block_entry]). In both cases [accu] is the block at the end. *)
Lemma switch_block_run lc lb le rest sw tag ar aux ws R :
  placed sw (emit_code (Kswitch lc lb :: rest)) ->
  (Z.of_nat #|lc| < 2 ^ 24)%Z -> (Z.of_nat #|lb| < 256)%Z -> (Z.of_nat #|le| < 2 ^ 24)%Z ->
  nested_entry lb le rest -> block_entry lb le rest tag ar aux ->
  r_accu R = block_val tag ws -> #|ws| = ar -> ws <> [] -> rpend off R ->
  exists s', star (at_pc (Cpos sw) R) s' /\
    matchk aux s' (set_sp R (map SVal ws ++ r_sp R)).
Proof.
move=> Hplsw Hnc Hnb Hne Hnest [l [A Hent]] Hacc Har Hws HpR.
have [Hd [_ [Htb Hplr]]] := decode_switch ge c gd lpos lc lb _ _ Hnb Hnc
  (switch_placed _ _ _ _ Hplsw).
have Hlab : forall l0 A0 B0, rest = A0 ++ Klabel l0 :: B0 ->
    placed (lpos l0) (emit_code (Klabel l0 :: B0)).
  by move=> l0 A0 B0 E; apply: (placed_label _ _ _ _ A0); rw -E; exact: Hplr.
have Hjump : forall t fs l0, r_accu R = Vblock (Z.of_nat t) fs -> fs <> [] ->
    t <= last_non_constant_constructor_tag -> nth_error lb t = Some l0 ->
    star (at_pc (Cpos sw) R) (at_pc (Cpos (lpos l0)) R).
{ move=> t fs l0 Ea Hfs Ht Hl.
  apply: star_one; last by eapply gdyn_at; [exact: Hd|move=> t' /=; rw Ea => -[_ /Hfs]|pend].
  have -> : R = mkRegs (r_sp R) (Vblock (Z.of_nat t) fs) (r_env R) (r_extra R) (r_store R).
    by case: (R) Ea => ? ? ? ? ? /= ->.
  have Hbi : block_index (Z.of_nat t) = Z.of_nat t.
    rw /block_index /closure_tag; case: Z.eqb_spec => //.
    by move: Ht; rw /last_non_constant_constructor_tag; lia.
  rw /at_pc /= (_ : lpos l0 = sw + 2 + (lpos l0 - (sw + 2)))%Z; first lia.
  apply: SR_switch_block Hd _ _; first by rw Hbi; have := nth_error_Some_length Hl; lia.
  by rw Hbi -(Htb _ _ Hl) Nat2Z.inj_add Z.add_assoc. }
move: Hent Hacc; rw /block_val; case: Nat.ltb_spec => Ht [Hl Er] Hacc.
- have Hj := Hjump _ _ _ Hacc Hws ltac:(lia) Hl.
  have [? [_ [_ Hm2]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ R (Hlab _ _ _ Er) ltac:(pend)).
  have [s3 [Hs3 Hm3]] := matchk_pushfields_g _ _ _ _ _ _ _ _ ws Hm2
    ltac:(by rw Hacc -Har fields_from_all) ltac:(by rw Hacc).
  by exists s3; split => //; apply: star_trans Hj Hs3.
- set k := tag - last_non_constant_constructor_tag in Hl Hacc.
  have Hlene : le <> [] by move=> E; move: Hl; rw E; case: (k).
  have [ln [An [c' [Hln En]]]] := Hnest Hlene.
  have Hj := Hjump _ _ _ Hacc ltac:(by []) ltac:(lia) Hln.
  have [? [_ [_ Hm1]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ R (Hlab _ _ _ En) ltac:(pend)).
  have [s1 [Hs1 Hm1']] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
  have [q [Es1 [Hdf Hplq]]] := matchk_dec _ _ _ _ _ Hm1' erefl erefl erefl.
  set R1 := set_sp R (SVal (r_accu R) :: r_sp R) in Hm1' Es1.
  set q2 := (q + isize (emit_instr (Kfield 0)))%Z in Hdf Hplq.
  set R2 := set_accu R1 (Vint (int_of_nat k)).
  have Hgf : star s1 (at_pc (Cpos q2) R2).
    rw Es1; apply: star_one; last by eapply gdyn_at; [exact: Hdf|move=> ? ? ? /=; rw Hacc|pend].
    by apply: SR_getfield Hdf _; rw /= Hacc.
  have [Hd2 [Htc2 _]] := decode_switch ge c gd lpos le [] _ _ ltac:(by []) Hne
    (switch_placed _ _ _ _ Hplq).
  have Hj2 : star (at_pc (Cpos q2) R2) (at_pc (Cpos (lpos l)) R2).
    apply: star_one; last by eapply gdyn_at; [exact: Hd2|move=> t' /=|pend].
    rw /at_pc /= (_ : lpos l = q2 + 2 + (lpos l - (q2 + 2)))%Z; first lia.
    have Hkl := nth_error_Some_length Hl.
    have Hk : imm_of_int (int_of_nat k) = Z.of_nat k by apply: imm_of_int_nat; lia.
    have Hf := Htc2 _ _ Hl; rw -Hk in Hf.
    by apply: SR_switch_int Hd2 _ Hf; rw Hk; lia.
  have [? [_ [_ Hm2]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ R2 (Hlab _ _ _ Er) ltac:(pend)).
  have [s2 [Hs2 Hm3]] := advance _ _ _ _ _ _ _ _ _ Hm2 erefl erefl.
  have [s3 [Hs3 Hm4]] := advance_pend _ _ _ _ _ _ _ _
    (mkRegs (r_sp R) (r_accu R) (r_env R) (r_extra R) (r_store R)) Hm3 erefl erefl HpR.
  have Hff : fields_from (r_accu R) 0 (ar + 1) = Some (Vint (int_of_nat k) :: ws).
    by rw Hacc -Har Nat.add_1_r; exact: (fields_from_all _ (_ :: ws)).
  have [s4 [Hs4 Hm5]] := matchk_pushfields_g _ _ _ _ _ _ _ _ _ Hm4 Hff ltac:(by rw /= Hacc).
  have [s5 [Hs5 Hm6]] := advance_pend _ _ _ _ _ _ _ _ (set_sp R (map SVal ws ++ r_sp R))
    Hm5 erefl erefl ltac:(pend).
  exists s5; split; last exact: Hm6.
  apply: star_trans Hj _; apply: star_trans Hs1 _; apply: star_trans Hgf _.
  apply: star_trans Hj2 _; apply: star_trans Hs2 _; apply: star_trans Hs3 _.
  exact: star_trans Hs4 Hs5.
Qed.

Lemma cenv_ok_param r szb ar : cenv_ok r szb 0 -> cenv_ok (push_param ar szb r) (szb + ar) 0.
Proof.
move=> [Hl Hc]; split; first by rw /= length_add_param Hl; lia.
move=> i pos /=; rw nth_add_param; case: Nat.ltb_spec => Hi.
- by move=> [<-]; lia.
- by move/Hc; lia.
Qed.

Lemma env_rel_param V ρ r szb FV Rb R' vs ws :
  cenv_ok r szb 0 -> env_relW V ρ r szb FV Rb -> Forall2 (vrelW V) vs ws ->
  r_sp R' = map SVal ws ++ r_sp Rb -> r_env R' = r_env Rb -> r_extra R' = r_extra Rb ->
  env_relW V (List.rev vs ++ ρ) (push_param #|vs| szb r) (szb + #|vs|) FV R'.
Proof.
move=> [_ Hc] [Hsz [Hst [Hrec [Hfv Hu]]]] Hf E1 E2 E3.
have Hlw := Forall2_length Hf.
split; first by rw E1 E3 length_app length_map; lia.
split.
- move=> i /= Hi; rw nth_add_param.
  case: (Nat.ltb_spec i #|vs|) => Hiv.
  + have [v0 Hv0] : exists v0, nth_error vs (#|vs| - 1 - i) = Some v0.
      by case E: (nth_error vs _) => [v0|]; [exists v0|move/nth_error_None: E; lia].
    have [w0 [Hw0 Hvw]] := Forall2_nth_error_Some _ _ Hf Hv0.
    exists (S i + szb), v0, w0; split => //; split.
      have Hi' : i < #|List.rev vs| by rw List.length_rev.
      rw (nth_error_app1 _ _ Hi') List.nth_error_rev; case: Nat.ltb_spec => H; last lia.
      by rw (_ : #|vs| - S i = #|vs| - 1 - i); first lia.
    split => //.
    rw E1 (_ : szb + #|vs| - (S i + szb) = #|vs| - 1 - i); first lia.
    have Hi2 : #|vs| - 1 - i < #|map SVal ws| by rw length_map; lia.
    by rw /nth_val (nth_error_app1 _ _ Hi2) nth_error_map Hw0.
  + have [pos [v0 [w0 [Hp [Hv [Hw Hvw]]]]]] := Hst (i - #|vs|) ltac:(lia).
    have Hpos := Hc _ _ Hp.
    exists pos, v0, w0; split => //; split.
      by rw nth_error_app2 List.length_rev.
    split => //.
    rw E1 nth_val_app_r length_map; first lia.
    by rw -Hlw (_ : szb + #|vs| - pos - #|vs| = szb - pos); first lia.
- split; [|split].
  + rw /rec_relW /= => j Hj; have [v0 [w0 [Hv [Hvw Hw]]]] := Hrec j Hj.
    exists v0, w0; rw E2; split => //.
    rw nth_error_app2 List.length_rev; first lia.
    by rw (_ : nb_stack r + #|vs| + j - #|vs| = nb_stack r + j); first lia.
  + move=> q j Hq; have [Hj [v0 [w0 [Hv [Hw Hvw]]]]] := Hfv q j Hq.
    split => //; exists v0, w0; rw E2; split => //.
    rw /= nth_error_app2 List.length_rev; first lia.
    by rw (_ : nb_stack r + #|vs| + #|pos_rec r| + j - 1 - #|vs| = nb_stack r + #|pos_rec r| + j - 1);
      first lia.
  + have := univ_relW_push _ (List.rev vs) r (push_param #|vs| szb r) _ _ Rb R' (map SVal ws) Hu
      E1 E2 erefl erefl erefl.
    by rw length_map -Hlw.
Qed.

Lemma saved_ok cont tt R w sz szb branch annot Rb :
  mode cont tt (set_accu R w) sz szb branch annot Rb -> sz <= #|r_sp R| ->
  saved_stack (value_of_annot annot) (r_sp Rb) sz =
  Some (Vblock default_tag (map item_value (firstn sz (r_sp R)))).
Proof.
move=> [_ [_ [[k [_ [_ [_ [Htc [Esp _]]]]]]|[l [_ [_ [Htc [Esp _]]]]]]]] Hsz;
  case: sz Hsz => [|sz] Hsz //; rw /saved_stack /is_tailrec_switch /= Htc /= Esp.
- by rw /slice skipn_0 firstn_length_le //; rw Nat.eqb_refl.
- by rw /slice /= firstn_length_le //; rw Nat.eqb_refl.
Qed.

(** ** The simulation, case by case *)

Lemma sim_rel ρ n v : nth_error ρ n = Some v -> P_evalA ρ (Lrel n) v.
Proof.
move=> Hn V HV md r sz cont code st st' FV tt s R Hmd Hwf /= Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
apply bind_inv in Hc as [k [st2 [E2 Hc]]].
move: Hc => [Ec Es]; subst code st'.
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [v0 [w [Hv0 [Hvw [Hx Hst]]]]] :=
  var_ok (W:=V) _ _ _ _ _ _ _ _ _ _ E2 ltac:(lia) Hok1 Hpre Hcenv Henv.
move: Hv0; rw /= Nat.sub_0_r Hn => -[Ev]; subst v0.
have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm Hst Hx.
apply: (PostW_pre_regs V V _ _ _ _ _ (set_accu R w) (wle_refl V) Hs) => //.
exact: (finish (W:=V) _ _ _ _ Hm' Hvw Hsi (npops_sp _ _ _ _ _ _ Henv Hnp)).
Qed.

Lemma sim_lam ρ ids b : P_evalA ρ (Llam ids b) (L.Vclos ρ #|ids| b).
Proof.
move=> V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
move: Hwf => /= /andP [/Nat.ltb_lt Hn Hwfb].
rw compile_lam_lam in Hc.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
apply bind_inv in Hc as [lbl [st2 [E2 Hc]]].
apply bind_inv in Hc as [[[body fv] mx] [st3 [E3 Hc]]]; cbv beta iota zeta in Hc.
apply bind_inv in Hc as [[] [st4 [E4 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [_ Hok2] := mono_new_label _ _ _ E2 Hok1.
have [_ Hok3] := mono_in_new_function _ (compile_lam_mono _ _ _ _ _) _ _ _ E3 Hok2.
have [_ Hok4] := mono_push_fun _ _ _ _ E4 Hok3.
have [Hle5 _] := mono_compile_fv _ _ _ _ _ _ _ Hc Hok4.
have [st0 [st5 [Eb [E0 [E5 Ef]]]]] := in_new_function_funs _ _ _ _ _ _ E3.
have Hok0 : fv_ok st0 by rw /fv_ok E0.
have [_ Hok5] := compile_lam_mono _ _ _ _ _ _ _ _ Eb Hok0.
have Hin4 : In (add_grab #|ids| lbl (ensure_stack_capacity mx body)) (cs_funs st4).
  by move: E4; rw /push_fun => -[<-] /=; left.
have Hfuns4 := funs_le _ _ Hle5 Hfuns.
have Hfun : fun_code md #|ids| b lbl (rev (fv_rev fv)).
  exists st0, body, st5, mx; split => //; split => //; split; first by rw E5.
  split; first exact: Funs_In Hfuns4 Hin4.
  split => //; rw -Ef; move: Hfuns4.
  by move: E4; rw /push_fun => -[<-] /= H; exact: (Funs_app_r (fs:=[_]) H).
have Hscope := compile_lam_scopeU _ (comp_env_fun #|ids|) b #|ids| [Kreturn #|ids|] st0 body st5
  true #|ρ| (gmode_global md) Hwfb ltac:(by destruct md) Eb ltac:(by rw E0).
rw E5 in Hscope.
have Hsize : size fv = #|fv_rev fv| by move: Hok5; rw /fv_ok E5.
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
case Efv: (fv_rev fv) Hc Hscope Hsize Hfun => [|d l] Hc Hscope Hsize Hfun.
- move: Hc => [Ec Es]; subst code st'.
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm erefl erefl erefl.
  subst s; set w := Vclos (Cpos (lpos lbl)) closure_info [].
  apply: (PostW_pre_regs V V _ _ _ (at_pc (Cpos (q + isize (emit_instr (Kclosure lbl (size fv)))))
                              (set_accu R w)) _ (set_accu R w) (wle_refl V)) => //.
    apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hsize => Hd.
    by apply: SR_closure Hd _.
  apply: finish; [at_code| |exact: Hsi|exact: Hnps].
  apply: (vr_clos _ _ _ _ _ _ _ Hfun Hmd Hwfb) => [q0 j|q0].
    by rw rev_eq /= nth_error_nil.
  by rw rev_eq /= nth_error_nil.
- have Hj : Forall (fun d => match d with FVrel j => 1 <= j | FVuniv => True end) (d :: l).
    apply/Forall_forall => -[j|] Hin; move: Hscope => /Forall_forall /(_ _ Hin) //=; lia.
  have [ws [wl [s' [Hs [Hf Hm']]]]] := compile_fv_run (W:=V) _ _ _ _ _ _ _ _ _ _ _ _ Hc
    ltac:(discriminate) Hj Hok4 Hpre Hcenv Henv Hm.
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm' erefl erefl erefl.
  subst s'.
  have Hlen : size fv = #|wl :: List.rev ws|.
    by rw Hsize (Forall2_length Hf) length_app /= List.length_rev; lia.
  set w := Vclos (Cpos (lpos lbl)) closure_info (wl :: List.rev ws).
  apply: (PostW_pre_regs V V _ _ _ (at_pc (Cpos (q + isize (emit_instr (Kclosure lbl (size fv)))))
                              (set_accu R w)) _ (set_accu R w) (wle_refl V)) => //.
    apply: (star_trans _ _ _ _ _ Hs); apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hlen => Hd.
    exact: SR_closure Hd (pop_vals_map (wl :: List.rev ws) _).
  apply: finish; [at_code| |exact: Hsi|exact: Hnps].
  apply: (vr_clos _ _ _ _ _ _ _ Hfun Hmd Hwfb) => [q0 j|q0]; last first.
    by move=> Hq; apply: (univ_fv_run _ _ _ _ Hf q0); move: Hq; rw ?Efv.
  rw rev_eq => Hq.
  have Hf' := Forall2_rev _ _ _ _ _ Hf.
  rw List.rev_app_distr in Hf'.
  have [w0 [Hw0 [v [Hv Hvw]]]] := Forall2_nth_error_Some _ _ Hf' Hq.
  by exists v, w0.
Qed.

Lemma apply_ok_fun f vs v : apply_ok f vs v -> is_fun f.
Proof. by case. Qed.

Lemma vrel_fun v w : vrel v w -> is_fun v -> exists cp, code_val w = Some cp.
Proof. exact: vrel_code_val. Qed.

Lemma is_tailcall_ret cont k : is_tailcall cont = Some k -> ret_drop cont = Some k.
Proof. by elim: cont => [|[] cont IH] //= => [l /IH|n [<-]]. Qed.

(** Evaluating the arguments, then the function, of an application. *)
Lemma app_prefix {md} V ρ f args vf vs r d K cf st1 st2 code st3 FV tt s R :
  P_argsA ρ args vs -> P_evalA ρ f vf -> wle W V -> eval_args_ok ρ args vs ->
  mode_ok md ρ -> wf_lamM md #|ρ| f -> forallb (wf_lamM md #|ρ|) args -> args <> [] ->
  compile_lam (gmode md) r f (d + #|args|) K st1 = (cf, st2) ->
  args_loop (compile_lam (gmode md) r) (d + (#|args| - 1)) 0 args (Kpush :: cf) st2 = (code, st3) ->
  fv_ok st1 -> is_prefix (rev (fv_rev (cs_fv st3))) FV ->
  Funs (cs_funs st3) ->
  cenv_ok r d tt -> matchk code s R -> env_relW V ρ r d FV R -> store_invW V (r_store R) ->
  ret_drop K = None -> ~~ pop_head K ->
  exists V' wf ws s' σ', wle V V' /\ star s s' /\ vrelW V' vf wf /\ Forall2 (vrelW V') vs ws /\
    #|ws| = #|args| /\ store_invW V' σ' /\
    matchk K s' (mkRegs (map SVal ws ++ r_sp R) wf (r_env R) (r_extra R) σ').
Proof.
move=> IHargs IHf HV Hargs Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi Hrd Hpk.
have [Hle2 Hok2] := compile_lam_mono _ _ _ _ _ _ _ _ Ec Hok1.
have [Hle3 _] := mono_args_loop (compile_lam (gmode md) r) _ 0 args _
  (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ Ea Hok2.
have Hlen := eval_args_ok_length _ _ _ Hargs.
have Hn : 1 <= #|args| by case: (args) Hne => //= *; lia.
have Ed : d + (#|args| - 1) - (0 + #|args| - 1) = d by lia.
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf1 [Hsi1 Hm1]]]]]]]] := IHargs V HV md r _ 0 _ code st2 st3 FV tt s R Hmd
  Hwa Hne Ea Hok2 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl isT.
rw /= in Hm1.
have [s2 [Hs2 Hm2]] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
have Hlw : #|args| = #|map SVal (w :: ws)| by rw length_map Hlen (Forall2_length Hf1).
have HW1 : wle W V1 := wle_trans _ _ _ HV HV1.
have Henv1 := env_relW_mono _ _ _ _ _ _ _ HV1 Henv.
have := IHf V1 HW1 md r (d + #|args|) K cf st1 st2 FV (tt + #|args|) s2 _ Hmd Hwf Ec Hok1
  (prefix_le _ _ _ Hle3 Hpre) (funs_le _ _ Hle3 Hfuns)
  ltac:(exact: cenv_ok_push Hcenv) Hm2
  ltac:(by rw Hlw; apply: (env_rel_push (W:=V1) _ _ _ _ R _ (map SVal (w :: ws)) _ Hcenv _ _ _ Henv1))
  Hsi1 (npops0 _ _ Hpk) (tail_ret_none _ _ Hrd).
move/(Post_none _ _ _ _ Hrd Hpk) => -[V2 [wf [s3 [HV2 [Hs3 [Hvf [Hsi3 Hm3]]]]]]].
exists V2, wf, (w :: ws), s3, (st_store s3); split; first exact: wle_trans HV1 HV2.
split; first by apply: star_trans Hs1 (star_trans _ _ _ _ _ Hs2 Hs3).
split => //; split; first exact: Forall2_vrelW_mono HV2 Hf1.
split; first by move: Hlw; rw length_map.
by split => //; exact: Hm3.
Qed.

Lemma sim_app ρ f args vf vs v :
  const_head f = None ->
  eval_args_ok ρ args vs -> P_argsA ρ args vs -> P_evalA ρ f vf -> apply_ok vf vs v ->
  P_applyA vf vs v ->
  P_evalA ρ (Lapp f args) v.
Proof.
move=> Hch Hargs IHargs IHf Happ IHapp V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns
  Hcenv Hm Henv Hsi Hnp _.
move: Hwf => /andP [/andP [/Nat.ltb_lt Hn Hwf] Hwa].
have Hne : args <> [] by move=> E; rw E /= in Hn; lia.
have Hfun := apply_ok_fun _ _ _ Happ.
have Hlen := eval_args_ok_length _ _ _ Hargs.
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
rw compile_lam_app in Hc; first exact: Hch.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /comp_app (_ : (#|args| =? 0) = false); first by apply/Nat.eqb_neq; lia.
case Etc: (is_tailcall cont) => [k|] Hc.
- (* tail call: APPTERM *)
  apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; rw comp_args_loop in Ea.
  have [V1 [wf [ws [s1 [σ1 [HV1 [Hs1 [Hvf [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
    app_prefix V _ _ _ _ _ _ sz _ _ _ _ _ _ _ _ _ _
      IHargs IHf HV Hargs Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi erefl isT.
  have HW1 : wle W V1 := wle_trans _ _ _ HV HV1.
  rw /PostW (is_tailcall_ret _ _ Etc) => extras ra e x rest Hfx [L [E1' [E2' E3']]].
  have [cp Ewf] := vrel_code_val _ _ Hvf Hfun.
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl ltac:(by apply/Nat.leb_le; lia).
  subst s1.
  have [s2 Hn2] := norm_entry (W:=V1) _ _ wf (ws ++ extras) ra e x rest σ1 Hvf Hfun
    ltac:(by case: (ws) Hlw => //= E; rw -E in Hn; lia) Hsi1.
  have [V2 [w [s3 [HV2 [Hs3 [Hvw Hd3]]]]]] :=
    IHapp V1 HW1 wf ws extras ra e x rest wf σ1 s2 (or_introl Hvf) Hf Hfx Hsi1 Hn2.
  exists V2, w, s3; split; first exact: wle_trans HV1 HV2.
  split => //.
  apply: (star_trans _ _ _ _ _ Hs1).
  apply: (star_step _ _ _ _ _ _
            (star_trans _ _ _ _ _ (norm_gstar (W:=V1) _ _ _ _ _ _ _ Hvf Hn2) Hs3));
    last gsafe.
  case: #|args| Hlw Hn Hd => [|n'] Hlw Hn Hd; first lia.
  have -> : entry wf wf (ws ++ extras) (frame ra e x ++ rest) σ1 =
            mkState cp (map SVal ws ++ map SVal extras ++ frame ra e x ++ rest) wf wf
                    (r_extra R + n') σ1.
    by rw /entry Ewf map_app -app_assoc length_app E3' Hlw; congr mkState; lia.
  have Hp : pop_vals (S n') (map SVal ws ++ r_sp R) = Some (ws, r_sp R).
    by rw -Hlw pop_vals_map.
  rw /at_pc /=; apply: SR_appterm Hd _ Hp _ _.
  + lia.
  + rw E1' (_ : k + S n' - S n' = k); first lia.
    rw drop_app; first lia.
    by rw -E2' skipn_all.
  + by rw Ewf.
- case: (Nat.leb_spec #|args| 4) Hc => Hle4 Hc.
  + (* short application: APPLY1..4 *)
    apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; rw comp_args_loop in Ea.
    have [V1 [wf [ws [s1 [σ1 [HV1 [Hs1 [Hvf [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
      app_prefix V _ _ _ _ _ _ sz _ _ _ _ _ _ _ _ _ _
        IHargs IHf HV Hargs Hmd Hwf Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi erefl isT.
    have HW1 : wle W V1 := wle_trans _ _ _ HV HV1.
    have [cp Ewf] := vrel_code_val _ _ Hvf Hfun.
    have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl
      ltac:(by apply/andP; split; apply/Nat.leb_le; lia).
    subst s1.
    set p := (q + isize (emit_instr (Kshort_apply #|args|)))%Z in Hd Hpl.
    have [s2 Hn2] := norm_entry (W:=V1) _ _ wf (ws ++ []) (Cpos p) (r_env R) (r_extra R)
      (r_sp R) σ1 Hvf Hfun
      ltac:(by rw app_nil_r; case: (ws) Hlw => //= E; rw -E in Hn; lia) Hsi1.
    have [V2 [w [s3 [HV2 [Hs3 [Hvw [Es3 Hsi3]]]]]]] :=
      IHapp V1 HW1 wf ws [] (Cpos p) (r_env R) (r_extra R) (r_sp R) wf σ1 s2
        (or_introl Hvf) Hf ltac:(done) Hsi1 Hn2.
    move: (st_store s3) Es3 Hsi3 => σ3 Es3 Hsi3; subst s3.
    apply: (PostW_pre_regs V V2 _ _ _ (at_pc (Cpos p) (mkRegs (r_sp R) w (r_env R) (r_extra R) σ3)) _
              (mkRegs (r_sp R) w (r_env R) (r_extra R) σ3) (wle_trans _ _ _ HV1 HV2)) => //.
      apply: (star_trans _ _ _ _ _ Hs1).
      apply: (star_step _ _ _ _ _ _
                (star_trans _ _ _ _ _ (norm_gstar (W:=V1) _ _ _ _ _ _ _ Hvf Hn2) Hs3));
        last gsafe.
      rw /entry Ewf app_nil_r /at_pc /=; move: Hd; rw -Hlw => Hd.
      by apply: SR_apply_short Hd (pop_vals_map _ _) _.
    by apply: finish; [at_code|exact: Hvw|exact: Hsi3|exact: Hnps].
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
    have Henv' : env_relW V ρ r (sz + 3) FV R'.
      exact: (env_rel_push (W:=V) _ _ _ _ R R' (frame (Cpos (lpos lbl)) (r_env R) (r_extra R)) _ Hcenv
               erefl erefl (Nat.le_0_l _) Henv).
    have [V1 [wf [ws [s1 [σ1 [HV1 [Hs1 [Hvf [Hf [Hlw [Hsi1 Hm1]]]]]]]]]]] :=
      app_prefix V _ _ _ _ _ _ (sz + 3) _ _ _ _ _ _ _ _ _ _ IHargs IHf HV Hargs Hmd Hwf Hwa Hne
        Ec Ea Hok2 Hpre Hfuns Hcenv' (code_at _ _ R' Hpl ltac:(pend)) Henv' Hsi erefl isT.
    have HW1 : wle W V1 := wle_trans _ _ _ HV HV1.
    have [cp Ewf] := vrel_code_val _ _ Hvf Hfun.
    have [q1 [Eq1 [Hd1 Hpl1]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl erefl.
    subst s1.
    have [s2 Hn2] := norm_entry (W:=V1) _ _ wf (ws ++ []) (Cpos (lpos lbl)) (r_env R)
      (r_extra R) (r_sp R) σ1 Hvf Hfun
      ltac:(by rw app_nil_r; case: (ws) Hlw => //= E; rw -E in Hn; lia) Hsi1.
    have [V2 [w [s3 [HV2 [Hs3 [Hvw [Es3 Hsi3]]]]]]] :=
      IHapp V1 HW1 wf ws [] (Cpos (lpos lbl)) (r_env R) (r_extra R) (r_sp R) wf σ1 s2
        (or_introl Hvf) Hf ltac:(done) Hsi1 Hn2.
    move: (st_store s3) Es3 Hsi3 => σ3 Es3 Hsi3; subst s3.
    apply: (PostW_pre_regs V V2 _ _ _
              (at_pc (Cpos (lpos lbl)) (mkRegs (r_sp R) w (r_env R) (r_extra R) σ3)) _
              (mkRegs (r_sp R) w (r_env R) (r_extra R) σ3) (wle_trans _ _ _ HV1 HV2)) => //.
      apply: star_step; [by apply: SR_push_retaddr Hd| |gsafe].
      apply: (star_trans _ _ _ _ _ Hs1).
      apply: (star_step _ _ _ _ _ _
                (star_trans _ _ _ _ _ (norm_gstar (W:=V1) _ _ _ _ _ _ _ Hvf Hn2) Hs3));
        last gsafe.
      case: #|args| Hlw Hn Hd1 => [|n'] Hlw Hn Hd1; first lia.
      rw /entry Ewf app_nil_r /at_pc /= Hlw (_ : S n' - 1 = n'); first lia.
      by apply: SR_apply Hd1 _.
    apply: finish; [|exact: Hvw|exact: Hsi3|exact: Hnps].
    apply: matchk_at.
    move: Hpl1; case: (label_code_sfx _ _ _ _ _ El) => [->|[-> [c' Ec']]].
    * by rw emit_code_step /= => -[<-].
    * move=> Hp; have := Hp; rw {1}Ec' emit_code_step /= => -[El' _].
      by rw El'.
    * by have := (npops_sp _ _ _ _ _ _ Henv Hnp).2; rw /rpend /=; lia.
Qed.



(** The call of the closure of the body of a polymorphic constant on the
    instance and arguments, when the L1 value of the constant applied to
    the instance is then applied to the arguments. *)
Lemma poly_call V nu b lbl u' vf vs ws v :
  wle W V -> poly_code nu #|(decompose_Llam b).1| (decompose_Llam b).2 lbl ->
  mode_ok (Bound nu) [L.Vuinst u'] -> Forall2 (vrelW V) vs ws -> vs <> [] ->
  eval_ok [L.Vuinst u'] (poly_inst_body b) vf -> P_evalA [L.Vuinst u'] (poly_inst_body b) vf ->
  apply_ok vf vs v -> P_applyA vf vs v ->
  forall σ, store_invW V σ ->
  forall extras ra e x rest, (extras <> [] -> is_fun v) ->
    let wa := Vclos (Cpos (lpos lbl)) closure_info [] in
    exists V2 w' s3, wle V V2 /\
      star (entry wa wa ((inst_val u' :: ws) ++ extras) (frame ra e x ++ rest) σ) s3 /\
      retrelW V2 extras v w' /\ done_retW V2 v w' extras ra e x rest s3.
Proof.
move=> HV Hpc Hmd Hf Hne Hev IH Happ IHapp σ Hsi extras ra e x rest Hfx wa.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have Hwu : pargs_rel (vrelW V) (Bound nu) [] [L.Vuinst u'] [inst_val u'].
  by right; split => //; split => //; exists u', [], []; split => //; split => //; constructor.
have -> : entry wa wa ((inst_val u' :: ws) ++ extras) (frame ra e x ++ rest) σ =
          at_fun (lpos lbl) wa ([inst_val u'] ++ (ws ++ extras)) (frame ra e x ++ rest) wa σ by [].
move: IH Hev Hpc; rw /poly_inst_body; case: (decompose_Llam b) => [[|id ids] body] /= IH Hev Hpc.
  case: ws Hf Hwne => [//|w2 ws2] Hf _.
  have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
    call_poly_body (W:=V) nu 0 body lbl wa [L.Vuinst u'] [inst_val u'] ((w2 :: ws2) ++ extras)
      ra e x rest wa vf σ (IH V HV) Hpc Hmd Hwu erefl (fun _ => apply_ok_fun _ _ _ Happ) Hsi.
  have [V2 [w [s2 [HV2 [Hs2 [Hvw Hd]]]]]] := IHapp V1 (wle_trans _ _ _ HV HV1) w1 (w2 :: ws2) extras
    ra e x rest a1 σ1 s1 Hvw1 (Forall2_vrelW_mono _ _ _ _ HV1 Hf) Hfx Hsi1 Hn1.
  exists V2, w, s2; split; first exact: wle_trans HV1 HV2.
  by split => //; apply: star_trans Hs1 Hs2.
inversion Hev; subst.
set wp := Vclos (Cpos (lpos lbl - 1)) closure_info (wa :: [inst_val u']).
have Hvr : vrelW V (L.Vclos [L.Vuinst u'] #|id :: ids| body) wp.
{ apply: (vr_partial (Bound nu) [] (S #|ids|) body [L.Vuinst u'] lbl [] [] [inst_val u']).
  all: first [ by right; exists nu, (S #|ids|); split => //; split => //=; lia
             | match goal with |- is_true (wf_lamM _ ?n _) =>
                 have -> : n = S (S #|ids|) by simpl; lia end; exact: poly_wf Hpc
             | by []
             | by move=> [|q] j
             | exact: (univ_fv_nil [] [])
             | exact: Hmd | exact: Hwu | done | lia ]. }
move: Hpc => [st [bd [st' [mx [_ [_ [_ [[q Hpl] _]]]]]]]].
have [_ H2] := add_grab_layout _ _ _ _ Hpl.
have [Hd1 _] := H2 ltac:(lia).
have Hn : norm (entry wa wp (ws ++ extras) (frame ra e x ++ rest) σ)
               (at_fun (lpos lbl) wa ([inst_val u'] ++ (ws ++ extras)) (frame ra e x ++ rest) wa σ).
{ rw /norm (_ : st_pc (entry wa wp (ws ++ extras) (frame ra e x ++ rest) σ) = Cpos (lpos lbl - 1)) // Hd1.
  have H := SR_restart c gd (Cpos (lpos lbl - 1)) (map SVal (ws ++ extras) ++ frame ra e x ++ rest) wa
    (Cpos (lpos lbl - 1)) closure_info wa [inst_val u'] (#|ws ++ extras| - 1) (lpos lbl) σ Hd1.
  have E : #|[inst_val u'] ++ ws ++ extras| - 1 = #|ws ++ extras| - 1 + #|[inst_val u']|.
    by case: (ws) Hwne => //= *; lia.
  rw /at_fun E; exact: H. }
exact: (IHapp V HV wp ws extras ra e x rest wa σ _ (or_introl Hvr) Hf Hfx Hsi Hn).
Qed.

Lemma sim_int ρ tag : P_evalA ρ (Lint tag) (L.Vint (L.tag_int tag)).
Proof.
move=> V HV md r sz cont code st st' FV tt s R Hmd Hwf /= Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
apply bind_inv in Hc as [[] [st1 [_ Hc]]].
rw /compile_structured_constant in Hc.
apply bind_inv in Hc as [[] [st2 [_ Hc]]].
move: Hc => [Ec _]; subst code.
have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm erefl
  (ltac:(by move: Hwf => /= ->) :
     sexec1 (Kconst (Const_b0 tag)) R = Some (set_accu R (Vint (int_of_nat tag)))).
apply: (PostW_pre_regs V V _ _ _ _ _ (set_accu R (Vint (int_of_nat tag))) (wle_refl V) Hs) => //.
apply: (finish (W:=V) _ _ _ _ Hm' _ Hsi (npops_sp _ _ _ _ _ _ Henv Hnp)).
exact: vr_int.
Qed.

(** A block of [args] with tag [tag]: [Lmakeblock], and [Lprod] whose
    code is the same (tag 0). From 245 on the block is nested
    ([code_makeblock]): the first field is pushed, the integer
    [tag - 245] loaded, and MAKEBLOCK builds the block of tag 245 with
    one more field. *)
Lemma sim_makeblock_gen {md} V ρ tag args vs r sz cont code st st' FV tt s R :
  eval_args_ok ρ args vs -> P_argsW V ρ args vs ->
  is_immed (tag - last_non_constant_constructor_tag) -> 0 < #|args| ->
  mode_ok md ρ -> forallb (wf_lamM md #|ρ|) args ->
  compile_lam (gmode md) r (Lmakeblock tag args) sz cont st = (code, st') -> fv_ok st ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
  cenv_ok r sz tt -> matchk code s R -> env_relW V ρ r sz FV R -> store_invW V (r_store R) ->
  npops cont <= sz -> PostW V cont (L.Vblock tag vs) s R.
Proof.
move=> Hargs IHargs Ht2 Hn Hmd Hwa Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp.
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
rw compile_lam_makeblock in Hc.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
apply bind_inv in Hc as [c1 [st2 [E2 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [_ Hok2] := mono_code_makeblock _ _ _ _ _ _ _ E2 Hok1.
move: Hc; rw (_ : (#|args| =? 0) = false); first by apply/Nat.eqb_neq; lia.
rw comp_args_loop => Hc.
have Hlen := eval_args_ok_length _ _ _ Hargs.
have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
have [Hrd1 Hpc1] : ret_drop c1 = None /\ ~~ pop_head c1.
  by move: E2; rw /code_makeblock; case: Nat.ltb => [[<- _]|E2] //;
    apply bind_inv in E2 as [[] [? [_ [= <- _]]]].
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf [Hsi1 Hm1]]]]]]]] := IHargs md r _ 0 _ code st2 st' FV tt s R Hmd Hwa
  ltac:(move=> E; rw E /= in Hn; lia) Hc Hok2 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm
  ltac:(by rw Ed) Hsi Hrd1 Hpc1.
rw /= in Hm1.
move: (st_store s1) Hsi1 Hm1 => σ1 Hsi1 Hm1.
have Hk : #|args| = S #|ws| by rw Hlen (Forall2_length Hf).
have Hvsne : vs <> [] by move=> Ev; move: Hf; rw Ev; inversion 1.
have Hvb : vrelW V1 (L.Vblock tag vs) (block_val tag (w :: ws)).
  by apply: vr_block => //; exact: is_immed_nest_bound.
move: E2 Hvb; rw /code_makeblock /block_val; case: Nat.ltb_spec => Ht E2 Hvb.
- move: E2 => [Ec1 _]; subst c1.
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl erefl.
  subst s1.
  set wb := Vblock (Z.of_nat tag) (w :: ws) in Hvb.
  apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q + isize (emit_instr (Kmakeblock #|args| tag))))
                                 (mkRegs (r_sp R) wb (r_env R) (r_extra R) σ1)) _
            (mkRegs (r_sp R) wb (r_env R) (r_extra R) σ1) HV1) => //.
    apply: (star_trans _ _ _ _ _ Hs1); apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hk => Hd.
    apply: SR_makeblock Hd _ (pop_vals_map ws _).
    rw /max_block_tag /last_non_constant_constructor_tag in Ht *; lia.
  by apply: finish; [at_code|exact: Hvb|exact: Hsi1|exact: Hnps].
- apply bind_inv in E2 as [[] [? [_ [= Ec1 _]]]]; subst c1.
  have [s2 [Hs2 Hm2]] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
  have [s3 [Hs3 Hm3]] := advance _ _ _ _ _ _ _ _ _ Hm2 erefl
    (ltac:(by rw /= Ht2) : sexec1 (Kconst (Const_b0 (tag - last_non_constant_constructor_tag))) _ =
       Some (set_accu _ (Vint (int_of_nat (tag - last_non_constant_constructor_tag))))).
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm3 erefl erefl erefl.
  subst s3.
  set wb := Vblock _ (_ :: w :: ws) in Hvb.
  apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q + isize (emit_instr
            (Kmakeblock (#|args| + 1) last_non_constant_constructor_tag))))
            (mkRegs (r_sp R) wb (r_env R) (r_extra R) σ1)) _
            (mkRegs (r_sp R) wb (r_env R) (r_extra R) σ1) HV1) => //.
    apply: (star_trans _ _ _ _ _ Hs1); apply: (star_trans _ _ _ _ _ Hs2).
    apply: (star_trans _ _ _ _ _ Hs3); apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hk (_ : S #|ws| + 1 = S (S #|ws|)); first lia.
    move=> Hd; apply: SR_makeblock Hd _ (pop_vals_map (w :: ws) _).
    by rw /max_block_tag /last_non_constant_constructor_tag.
  by apply: finish; [at_code|exact: Hvb|exact: Hsi1|exact: Hnps].
Qed.

Lemma sim_makeblock ρ tag args vs :
  eval_args_ok ρ args vs -> P_argsA ρ args vs -> P_evalA ρ (Lmakeblock tag args) (L.Vblock tag vs).
Proof.
move=> Hargs IHargs V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi
  Hnp _.
move: Hwf => /andP [/andP [/andP [/Nat.leb_le Ht1 Ht2] /Nat.ltb_lt Hn] Hwa].
exact: (sim_makeblock_gen V ρ tag args vs r sz cont code st st' FV tt s R Hargs (IHargs V HV) Ht2
  Hn Hmd Hwa Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp).
Qed.

(** A product: the code of [Lprod dom codom] is the code of
    [Lmakeblock 0 [dom; codom]] (vmbytegen.ml compiles both with
    [MAKEBLOCK2 0] after the codomain, pushed, and the domain). *)
Lemma compile_lam_prod {md} r d cd sz cont st :
  compile_lam (gmode md) r (Lprod d cd) sz cont st = compile_lam (gmode md) r (Lmakeblock 0 [d; cd]) sz cont st.
Proof.
rw /= /bind /comp_args /code_makeblock /=.
case: (set_max_stack_size sz st) => [[] s1].
rw (_ : sz + 1 - 0 = S sz); first lia.
rw (_ : sz + 1 - 1 = sz); first lia.
rw /bind /ret.
case: (compile_lam (gmode md) r d (S sz) (Kmakeblock 2 0 :: cont) s1) => c1 s2.
by case: (compile_lam (gmode md) r cd sz (Kpush :: c1) s2).
Qed.

Lemma sim_force_done v : L.is_cofix v = false -> P_forceA v v.
Proof.
move=> _ W' HW rp R wv Hfp HpR Hvw Ea Hinv.
exists W', wv, (at_pc rp R); split; first exact: wle_refl.
split; first exact: star_refl.
do 2 (split => //).
by case: R Ea {Hfp HpR Hvw Hinv} => ? ? ? ? ? /= <-.
Qed.

(** The SWITCH of a match is a forcing point: on a cofixpoint accumulator
    it jumps to MAKESWITCHBLOCK, which calls the body of an unevaluated
    one with the SWITCH as return address, and comes back to the SWITCH
    with the result of an evaluated one. *)
Lemma switch_force_point lsw lc lb lacc typ annot sz rest :
  placed (lpos lsw) (emit_code (Kswitch lc lb :: Klabel lacc ::
                                Kmakeswitchblock typ lsw annot sz :: rest)) ->
  (Z.of_nat #|lb| < 256)%Z -> (Z.of_nat #|lc| < 2 ^ 24)%Z -> nth_error lb 0 = Some lacc ->
  force_point (Cpos (lpos lsw)).
Proof.
move=> Hpl Hb Hc H0 [sp ac en ex σ] l cl HpR /= Ea Hcl; subst ac.
set R0 := mkRegs sp (Vref l) en ex σ.
have [Hd [_ [Htb _]]] := decode_switch ge c gd lpos lc lb _ _ Hb Hc (switch_placed _ _ _ _ Hpl).
have Hplacc : placed (lpos lacc)
    (emit_code (Klabel lacc :: Kmakeswitchblock typ lsw annot sz :: rest)).
  exact: (placed_label _ _ _ _ [Kswitch lc lb] _ _ _ Hpl).
have [? [_ [_ Hm2]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ R0 Hplacc ltac:(pend)).
have [q [Eq Hplq]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm2 erefl.
have {}Eq : lpos lacc = q by case: Eq.
have [id [Hgd [Hdm Hpl5]]] := decode_msb _ _ _ _ _ _ _ _ _ _ Hplq.
have Hjump : star (at_pc (Cpos (lpos lsw)) R0) (at_pc (Cpos (lpos lacc)) R0).
  apply: star_one; last by eapply gdyn_at; [exact: Hd|move=> t /=|pend].
  rw /at_pc /= (_ : lpos lacc = lpos lsw + 2 + (lpos lacc - (lpos lsw + 2)))%Z; first lia.
  apply: SR_switch_ref Hd _ _; first by case: (lb) H0 => //= *; lia.
  by have := Htb _ _ H0; rw Nat.add_0_r.
have Hdyn : forall t fs, cell_atom cl = Vblock t fs -> fs <> [] -> (0 <= t < 256)%Z ->
    (t = atom_cofix_tag ->
       cell_args cl = [] \/ exists q, fetch c q = Some (Z.of_nat #|cell_args cl|)) ->
    gdyn off c (at_pc (Cpos q) R0).
{ move=> t fs Hat Hfs Ht Hco; eapply gdyn_at; [exact: Hdm| |pend].
  rw /dyn_instr /=; split; last split => //.
  - rw Hcl Hat => atom' [<-]; split; first by move=> t0 [_ E]; case: Hfs.
    by split => // t0 [<-].
  - move=> atom args /=; rw Hcl Hat => -[<-] [Et] [<-]; exact: Hco Et. }
split.
- move=> f cp Hat Hcv Hco; apply: (star_trans _ _ _ _ _ Hjump); rw Eq; apply: star_one.
  + apply: (SR_makeswitchblock_cofix _ _ _ _ _ _ _ _ _ _ _ _ (cell_atom cl) f cp (cell_args cl)
              _ Hdm) => //.
    * by rw /= Hcl.
    * by rw Hat.
    * by rw Hat.
    * by rw /= Hcl.
  + by apply: (Hdyn _ _ Hat _ _ (fun _ => Hco)) => //; rw /atom_cofix_tag.
- move=> f r Hat; apply: (star_trans _ _ _ _ _ Hjump); rw Eq; apply: star_one.
  + apply: (SR_makeswitchblock_cofixeval _ _ _ _ _ _ _ _ _ _ _ _ (cell_atom cl) r _ Hdm) => //.
    * by rw /= Hcl.
    * by rw Hat.
    * by rw Hat.
  + have Hne : atom_cofixevaluated_tag <> atom_cofix_tag
      by rw /atom_cofixevaluated_tag /atom_cofix_tag; lia.
    by apply: (Hdyn _ _ Hat _ _ (fun E => False_ind _ (Hne E))) => //; rw /atom_cofixevaluated_tag.
Qed.

(** The scrutinee of a match, evaluated then forced at the SWITCH. *)
Lemma case_force {md} V ρ sc v0 v1 r sz cont code_sw code st_a st' FV tt s R lsw lc lb lacc typ annot c3
    branch szb :
  P_evalA ρ sc v0 -> P_forceA v0 v1 -> wle W V ->
  ((exists k, ret_drop cont = Some k /\ branch = Kreturn k /\ szb = sz /\ tailcall annot = true /\
      code_sw = Klabel lsw :: Kswitch lc lb :: Klabel lacc ::
                Kmakeswitchblock typ lsw annot sz :: branch :: c3) \/
   (exists l A c', branch = Kjump /\ szb = sz + 3 /\ tailcall annot = false /\
      code_sw = Kpush_retaddr l :: Klabel lsw :: Kswitch lc lb :: Klabel lacc ::
                Kmakeswitchblock typ lsw annot sz :: branch :: c3 /\
      c3 = A ++ Klabel l :: c' /\ (Klabel l :: c' = cont \/ c' = cont))) ->
  mode_ok md ρ -> wf_lamM md #|ρ| sc -> compile_lam (gmode md) r sc sz code_sw st_a = (code, st') -> fv_ok st_a ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
  cenv_ok r sz tt -> matchk code s R -> env_relW V ρ r sz FV R -> store_invW V (r_store R) ->
  (Z.of_nat #|lb| < 256)%Z -> (Z.of_nat #|lc| < 2 ^ 24)%Z -> nth_error lb 0 = Some lacc ->
  exists V1 w Rb,
    wle V V1 /\ star s (at_pc (Cpos (lpos lsw)) Rb) /\ vrelW V1 v1 w /\
    placed (lpos lsw) (emit_code (Kswitch lc lb :: Klabel lacc ::
                                  Kmakeswitchblock typ lsw annot sz :: branch :: c3)) /\
    mode cont tt (set_accu (set_store R (r_store Rb)) w) sz szb branch annot Rb /\
    store_invW V1 (r_store Rb).
Proof.
move=> IHsc IHf HV Hshape Hmd Hwsc Ec Oka Hpre Hfuns Hcenv Hm Henv Hsi Hblb Hblc H0.
have Hpsw : ~~ pop_head code_sw.
  by case: Hshape => [[? [_ [_ [_ [_ ->]]]]]|[? [? [? [_ [_ [_ [-> _]]]]]]]].
have Hrd : ret_drop code_sw = None.
  by case: Hshape => [[? [_ [_ [_ [_ ->]]]]]|[? [? [? [_ [_ [_ [-> _]]]]]]]].
have := IHsc V HV md r sz code_sw code st_a st' FV tt s R Hmd Hwsc Ec Oka Hpre Hfuns Hcenv Hm Henv Hsi
  (npops0 _ _ Hpsw) (tail_ret_none _ _ Hrd).
move/(Post_none _ _ _ _ Hrd Hpsw) => -[V1 [w [s1 [HV1 [Hs1 [Hvw [Hsi1 Hm1]]]]]]].
move: (st_store s1) Hsi1 Hm1 => σ1 Hsi1 Hm1.
have [Rb [Hs2 [Hplsw [Hmode Hstb]]]] :=
  reach_switch _ tt (set_store R σ1) _ _ _ _ _ _ _ _ _ _ _ _ _ Hshape Hm1.
have Hsib : store_invW V1 (r_store Rb) by rw Hstb.
have Hacc : r_accu Rb = w by case: Hmode.
have Hfp := switch_force_point _ _ _ _ _ _ _ _ Hplsw Hblb Hblc H0.
have [V2 [ww [s' [HV2 [Hs' [Hvww [Hinv2 Es]]]]]]] :=
  IHf V1 (wle_trans _ _ _ HV HV1) (Cpos (lpos lsw)) Rb w Hfp
    (mode_rpend _ _ _ _ _ _ _ _ Hmode (matchk_rpend _ _ _ _ _ _ _ Hm1)) Hvw Hacc Hsib.
exists V2, ww, (set_store (set_accu Rb ww) (st_store s')).
split; first exact: wle_trans HV1 HV2.
split; first by rw -Es; apply: (star_trans _ _ _ _ _ Hs1); exact: star_trans Hs2 Hs'.
do 2 (split => //); split => //.
by case: Hmode => _ [He Hd]; split => //; split.
Qed.

Lemma case_int_gen ρ ci pt sc brs v0 n b v :
  P_evalA ρ sc v0 -> P_forceA v0 (L.Vint n) ->
  nth_error (constant_branches brs) (L.int_tag n) = Some b ->
  P_evalA ρ b v -> P_evalA ρ (Lcase ci pt sc brs) v.
Proof.
set tag := L.int_tag n.
move=> IHsc IHf Hb IHb V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi
  Hnp Htr.
have [code_sw [st_a [lsw [lc [lb [lacc [typ [annot [c3 [branch [szb [Ec [Oka [Lea [Hshape
  [Hlc [Hlb [H0 [Hcb [Hbb [Htyp [Htail Hrtbl]]]]]]]]]]]]]]]]]]]]]] :=
  case_spec _ _ _ _ _ _ _ _ _ _ _ Hwf Hc Hok.
have Hnr := npops_sp _ _ _ _ _ _ Henv Hnp.
move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [Hwsc /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] Hwcb] _] _] _].
rw /last_non_constant_constructor_tag in Hnb.
have [La _] := compile_lam_mono _ _ _ _ _ _ _ _ Ec Oka.
have [V1 [w [Rb [HV1 [Hs1 [Hvw [Hplsw [Hmode Hsib]]]]]]]] :=
  case_force V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IHsc IHf HV Hshape Hmd Hwsc Ec Oka Hpre
    Hfuns Hcenv Hm Henv Hsi ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
    ltac:(rw Hlc; exact: Hnc) H0.
set s1 := at_pc (Cpos (lpos lsw)) Rb in Hs1.
have Hs2 : star s1 s1 by exact: star_refl.
set σ1 := r_store Rb in Hmode Hsib.
have HW1 : wle W V1 := wle_trans _ _ _ HV HV1.
have Henv1 : env_relW V1 ρ r sz FV (set_store R σ1) := env_relW_mono _ _ _ _ _ _ _ HV1 Henv.
have Etag : imm_of_int n = Z.of_nat tag.
  apply: imm_of_int_int_tag.
  have := nth_error_Some_length Hb; move: Hnc; lia.
have Ew : w = Vint n by inversion Hvw.
subst w.
have Hacc : r_accu Rb = Vint n by case: Hmode.
have [Hd [Htc [_ _]]] := decode_switch ge c gd lpos lc lb _ _ ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
  ltac:(rw Hlc; exact: Hnc) (switch_placed _ _ _ _ Hplsw).
have [l [A [ct [st1 [aux [st2 [X [Hl [Ok1 [Le1 [Le2 [Hcomp [HA HX]]]]]]]]]]]]] := Hcb _ _ Hb.
have Hlt : tag < #|lc| by rw Hlc; apply: nth_error_Some_length Hb.
have [Hcb' Heb] := branch_env V1 _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hcenv Henv1.
have Hjump : star (at_pc (Cpos (lpos lsw)) Rb) (at_pc (Cpos (lpos l)) Rb).
  apply: star_one; last by eapply gdyn_at; [exact: Hd|move=> t /=; rw Hacc|pend].
  have -> : Rb = mkRegs (r_sp Rb) (Vint n) (r_env Rb) (r_extra Rb) (r_store Rb).
    by case: (Rb) Hacc => ? ? ? ? ? /= ->.
  rw /at_pc /= (_ : lpos l = lpos lsw + 2 + (lpos l - (lpos lsw + 2)))%Z; first lia.
  have Hf := Htc _ _ Hl; rw -Etag in Hf.
  apply: SR_switch_int Hd _ Hf; rw Etag; lia.
have Hm2 : matchk aux (at_pc (Cpos (lpos l)) Rb) Rb.
  apply: (branch_at (Kswitch lc lb :: Klabel lacc :: Kmakeswitchblock typ lsw annot sz ::
                     branch :: A) l X aux (lpos lsw) Rb _ HX ltac:(pend)).
  by move: Hplsw; rw HA.
have Hwb : wf_lamM md #|ρ| b.
  by move: Hwcb => /forallb_forall; apply; apply: nth_error_In Hb.
have Lst2 := st_le_trans _ _ _ Le2 La.
have := IHb V1 HW1 md r szb (branch :: ct) aux st1 st2 FV 0 _ Rb Hmd Hwb Hcomp Ok1
  (prefix_le _ _ _ Lst2 Hpre) (funs_le _ _ Lst2 Hfuns) Hcb' Hm2 Heb Hsib
  (npops0 _ _ (mode_nopop _ _ _ _ _ _ _ _ Hmode ct)) (mode_tail0 _ _ _ _ _ _ _ _ Hmode Htail Htr ct).
rw -(mode_branch _ _ _ _ _ _ _ _ Hmode ct) => HP.
apply: (PostW_pre_regs V V1 _ _ _ s1 _ (set_accu (set_store R σ1) (Vint n)) HV1 Hs1) => //.
exact: (branch_post V1 _ _ _ _ _ _ _ _ _ _ _ [] ct Rb Hmode (star_trans _ _ _ _ _ Hs2 Hjump)
  erefl erefl erefl Hnr HP).
Qed.

Lemma case_block_gen ρ ci pt sc brs v0 tag vs ids b v :
  P_evalA ρ sc v0 -> P_forceA v0 (L.Vblock tag vs) -> 0 < tag ->
  nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
  #|ids| = #|vs| -> P_evalA (List.rev vs ++ ρ) b v -> P_evalA ρ (Lcase ci pt sc brs) v.
Proof.
move=> IHsc IHf Htag0 Hb Hids IHb V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv
  Hm Henv Hsi Hnp Htr.
have [code_sw [st_a [lsw [lc [lb [lacc [typ [annot [c3 [branch [szb [Ec [Oka [Lea [Hshape
  [Hlc [Hlb [H0 [Hcb [Hbb [Htyp [Htail Hrtbl]]]]]]]]]]]]]]]]]]]]]] :=
  case_spec _ _ _ _ _ _ _ _ _ _ _ Hwf Hc Hok.
have Hnr := npops_sp _ _ _ _ _ _ Henv Hnp.
move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [Hwsc /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] _] Hwnb] _] _].
rw /last_non_constant_constructor_tag in Hnb.
have [La _] := compile_lam_mono _ _ _ _ _ _ _ _ Ec Oka.
have [V1 [w [Rb [HV1 [Hs1 [Hvw [Hplsw [Hmode Hsib]]]]]]]] :=
  case_force V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IHsc IHf HV Hshape Hmd Hwsc Ec Oka Hpre
    Hfuns Hcenv Hm Henv Hsi ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
    ltac:(rw Hlc; exact: Hnc) H0.
set s1 := at_pc (Cpos (lpos lsw)) Rb in Hs1.
have Hs2 : star s1 s1 by exact: star_refl.
set σ1 := r_store Rb in Hmode Hsib.
have HW1 : wle W V1 := wle_trans _ _ _ HV HV1.
have Henv1 : env_relW V1 ρ r sz FV (set_store R σ1) := env_relW_mono _ _ _ _ _ _ _ HV1 Henv.
have [ws [Ew [Hvsne Hf]]] := vrel_block_inv _ _ _ Hvw.
have Hwsne : ws <> [] by move=> Ew'; move: Hf; rw Ew'; inversion 1; subst; exact: Hvsne.
subst w.
have Hacc : r_accu Rb = block_val tag ws by case: Hmode.
have [le [Hle [Hnest Hbb']]] := Hbb.
have [ct [st1 [aux [st2 [Ok1 [Le1 [Le2 [Hcomp Hent]]]]]]]] := Hbb' _ _ _ Hb.
rw (_ : S (tag - 1) = tag) in Hent; first lia.
have [Hcb' Heb] := branch_env V1 _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hcenv Henv1.
have Hlen : #|ids| = #|ws| by rw Hids (Forall2_length Hf).
have [s3 [Hs3 Hm3]] := switch_block_run lc lb le _ (lpos lsw) tag #|ids| aux ws Rb Hplsw
  ltac:(rw Hlc; exact: Hnc) ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
  ltac:(rw Hle; exact: Hnb)
  (nested_entry_app _ _ [Klabel lacc; Kmakeswitchblock typ lsw annot sz; branch] _ Hnest)
  (block_entry_app _ _ [Klabel lacc; Kmakeswitchblock typ lsw annot sz; branch] _ _ _ _ Hent)
  Hacc (esym Hlen) Hwsne ltac:(pend).
have Hwb : wf_lamM md #|List.rev vs ++ ρ| b.
  rw length_app List.length_rev -Hids.
  by move: Hwnb => /forallb_forall /(_ _ (nth_error_In _ _ Hb)).
have Lst2 := st_le_trans _ _ _ Le2 La.
have Henv' := env_rel_param V1 _ _ _ _ Rb (set_sp Rb (map SVal ws ++ r_sp Rb)) _ _ Hcb' Heb Hf
  erefl erefl erefl.
rw -Hids in Henv'.
have := IHb V1 HW1 md (push_param #|ids| szb r) (szb + #|ids|) _ aux st1 st2 FV 0 _ _
  (mode_ok_rev _ _ _ _ _ Hf Hmd) Hwb Hcomp Ok1
  (prefix_le _ _ _ Lst2 Hpre) (funs_le _ _ Lst2 Hfuns) (cenv_ok_param _ _ _ Hcb') Hm3 Henv' Hsib
  (Nat.le_trans _ _ _ (mode_npops _ _ _ _ _ _ _ _ Hmode _ _) (Nat.le_add_l _ _))
  (mode_tail _ _ _ _ _ _ _ _ Hmode Htail Htr _ _).
rw Hlen -(length_map SVal ws) => HP.
apply: (PostW_pre_regs V V1 _ _ _ s1 _ (set_accu (set_store R σ1) (block_val tag ws)) HV1 Hs1) => //.
apply: (branch_post V1 _ _ _ _ _ _ _ _ _ _ _ (map SVal ws) ct _ Hmode _ _ _ _ Hnr HP) => //.
Qed.

Lemma case_accu_gen ρ ci pt sc brs vx a args :
  P_evalA ρ sc vx -> P_forceA vx (L.Vaccu a args) -> ~ slot sl (L.Vaccu a args) ->
  P_evalA ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ pt brs) []).
Proof.
move=> IHsc IHf Hns V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi
  Hnp Htr.
have [code_sw [st_a [lsw [lc [lb [lacc [typ [annot [c3 [branch [szb [Ec [Oka [Lea [Hshape
  [Hlc [Hlb [H0 [Hcb [Hbb [Htyp [Htail Hrtbl]]]]]]]]]]]]]]]]]]]]]] :=
  case_spec _ _ _ _ _ _ _ _ _ _ _ Hwf Hc Hok.
have Hnr := npops_sp _ _ _ _ _ _ Henv Hnp.
move: (Hwf) => /andP [/andP [/andP [/andP [/andP [/andP [Hwsc /Z.ltb_lt Hnc] /Z.ltb_lt Hnb] _] _] _] _].
have [La _] := compile_lam_mono _ _ _ _ _ _ _ _ Ec Oka.
rw /last_non_constant_constructor_tag in Hnb.
have [V1 [w [Rb [HV1 [Hs1 [Hvw [Hplsw [Hmode Hsib]]]]]]]] :=
  case_force V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IHsc IHf HV Hshape Hmd Hwsc Ec Oka Hpre
    Hfuns Hcenv Hm Henv Hsi ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
    ltac:(rw Hlc; exact: Hnc) H0.
set s1 := at_pc (Cpos (lpos lsw)) Rb in Hs1.
have Hs2 : star s1 s1 by exact: star_refl.
set σ1 := r_store Rb in Hmode Hsib.
have Henv1 : env_relW V1 ρ r sz FV (set_store R σ1) := env_relW_mono _ _ _ _ _ _ _ HV1 Henv.
have [wa [ws [Har [Hf Ew]]]] : exists wa ws, arelW V1 a wa /\ Forall2 (vrelU V1) args ws /\
    w = accu_of wa ws.
  inversion Hvw as [| | | |? ? ? ? Har0 Hf0| | | |n0 ? ? ? ? ? Hs _ _| | | |]; subst;
    first by do 2 eexists; eauto.
  by case: Hns; exists n0.
subst w.
have Hacc : r_accu Rb = accu_of wa ws by case: Hmode.
have Henvb : r_env Rb = r_env R by case: Hmode => _ [-> _].
have [Hd [_ [Htb _]]] := decode_switch ge c gd lpos lc lb _ _ ltac:(rw Hlb /last_non_constant_constructor_tag; lia)
  ltac:(rw Hlc; exact: Hnc) (switch_placed _ _ _ _ Hplsw).
have HpRb : rpend off Rb by exact: mode_rpend Hmode ltac:(pend).
have Hjump : star (at_pc (Cpos (lpos lsw)) Rb) (at_pc (Cpos (lpos lacc)) Rb).
  apply: star_one; last by eapply gdyn_at; [exact: Hd|move=> t /=; rw Hacc|pend].
  have -> : Rb = mkRegs (r_sp Rb) (Vclos Caccumulate closure_info (wa :: ws)) (r_env Rb)
                        (r_extra Rb) (r_store Rb) by case: (Rb) Hacc => ? ? ? ? ? /= ->.
  rw /at_pc /= (_ : lpos lacc = lpos lsw + 2 + (lpos lacc - (lpos lsw + 2)))%Z; first lia.
  apply: SR_switch_clos Hd _ _; first by rw Hlb; lia.
  by have := Htb _ _ H0; rw Nat.add_0_r.
have Hplacc : placed (lpos lacc)
    (emit_code (Klabel lacc :: Kmakeswitchblock typ lsw annot sz :: branch :: c3)).
  exact: (placed_label _ _ _ _ [Kswitch lc lb] _ _ _ Hplsw).
have [? [_ [_ Hm2]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ Rb Hplacc ltac:(pend)).
have [q [Eq Hplq]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm2 erefl.
have [id [Hgd [Hdm Hpl5]]] := decode_msb _ _ _ _ _ _ _ _ _ _ Hplq.
have [[Hsz _] [Hst [Hrec [Hfv [Hu1 Hu2]]]]] := env_relW_mono _ _ _ _ _ _ _ HV1 Henv.
have Hsaved : saved_stack (value_of_annot annot) (r_sp Rb) sz =
    Some (Vblock default_tag (map item_value (firstn sz (r_sp R)))) :=
  saved_ok _ _ (set_store R σ1) _ _ _ _ _ _ Hmode Hsz.
set saved := map item_value (firstn sz (r_sp R)) in Hsaved.
have [t [Htag [Ht6 Ht7]]] : exists t, tag_of wa = Some t /\ t <> atom_cofix_tag /\
    t <> atom_cofixevaluated_tag.
  by case: Har => *; eexists; split; first [reflexivity|
    cbv [atom_cofix_tag atom_cofixevaluated_tag atom_id_tag atom_switch_tag atom_type_tag
         atom_inductive_tag atom_fix_tag atom_proj_tag proj_atom]; split; lia].
set wsw := switch_accu (accu_of wa ws) (lpos typ) (lpos lsw) (value_of_annot annot)
             (Vblock default_tag saved) (r_env Rb).
have Hmsb : star (at_pc (Cpos (lpos lacc)) Rb) (at_pc (Cpos (q + 5)) (set_accu Rb wsw)).
  apply: star_one; last first.
    rw Eq; eapply gdyn_at; [exact: Hdm| |pend].
    have Hnco : tag_of wa <> Some atom_cofix_tag by exact: arel_atom_nocofix Har.
    rw /dyn_instr /= Hacc /=; split; first by move=> atom [<-]; exact: arel_atom_ok Har.
    split => //; by move=> atom args0 /=; rw Hacc /= => -[<-] /Hnco.
  rw Eq /at_pc /= Hacc.
  by apply: SR_makeswitchblock Hdm _ Htag Ht6 Ht7 Hgd Hsaved.
have Hvsw : vrelW V1 (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ pt brs) []) wsw.
{ apply: vr_accu; last by constructor.
  apply: (ar_switch md _ _ _ _ _ _ _ _ _ _ _ r sz FV lc lb
           (Klabel lacc :: Kmakeswitchblock typ lsw annot sz :: branch :: c3) Hvw) => //.
  - by rw /saved length_map firstn_length_le.
  - move=> i Hi; have [pos [v0 [w0 [Hp [Hv [Hw Hvw0]]]]]] := Hst i Hi.
    have [Hp1 Hp2] := (proj2 Hcenv) _ _ Hp.
    exists pos, v0, w0; do 2 (split => //); split => //.
    rw /saved nth_error_map nth_error_firstn_lt; first lia.
    by rw (nth_val_nth_error _ _ _ Hw).
  - by move=> j Hj; rw Henvb; exact: Hrec.
  - move=> q0 j Hq; have [_ [v0 [w0 [Hv [Hw Hvw0]]]]] := Hfv q0 j Hq.
    by exists v0, w0; rw Henvb.
  - by rw /saved length_map firstn_length_le.
  - have Hglob : glob_ok st' FV by split.
    exists sc, annot, branch, szb; split => //.
    split; first exact: (cenv_ok_le _ _ _ _ (Nat.le_0_l _) Hcenv).
    split; first by move=> q0 j /Hfv [].
    split => //.
    split.
      case: Hshape => [[k [_ [Eb [Esz [Htc _]]]]]|[l [A [c' [Eb [Esz [Htc _]]]]]]];
        [by left; have Ek := Htr _ (Htail _ Eb); subst k|by right].
    split.
      have [st1 [tcode [st2 [mx [X [Ok1 [_ [Le2 [Ecomp [Hin HX]]]]]]]]]] := Htyp.
      have Lst2 := st_le_trans _ _ _ Le2 La.
      have [q1 Hq1] : Placed (Klabel typ :: X).
        by apply: (Funs_In Hfuns); have [_ [[fs Efs] _]] := La; rw Efs; apply/in_or_app; right.
      exists st1, tcode, st2, mx; split => //.
      split; first exact: glob_ok_le Lst2 Hglob.
      by split => //; exact: label_placed Hq1 HX.
    split.
    + move=> t0 b Hb.
      have [l [A [ct [st1 [aux [st2 [X [Hl [Ok1 [_ [Le2 [Hcomp [HA HX]]]]]]]]]]]]] := Hcb t0 b Hb.
      exists l, (Klabel lacc :: Kmakeswitchblock typ lsw annot sz :: branch :: A), ct, st1, aux,
        st2, X; do 2 (split => //).
      split; first exact: glob_ok_le (st_le_trans _ _ _ Le2 La) Hglob.
      by split => //; split => //; rw HA.
    + split; last exact: Hrtbl.
      have [le [Hle [Hnest Hbb']]] := Hbb.
      exists le; split => //; split; first exact: (nested_entry_app _ _ [_; _; _] _ Hnest).
      move=> t0 ids b Hb.
      have [ct [st1 [aux [st2 [Ok1 [_ [Le2 [Hcomp Hent]]]]]]]] := Hbb' t0 ids b Hb.
      exists ct, st1, aux, st2; split => //.
      split; first exact: glob_ok_le (st_le_trans _ _ _ Le2 La) Hglob.
      by split => //; exact: (block_entry_app _ _ [_; _; _] _ _ _ _ Hent).
  - move=> /Hu1 [Har0 [ι [Ei Hi]]]; split => //; exists ι; split => //.
    rw /saved nth_error_map nth_error_firstn_lt; first lia.
    by rw (nth_val_nth_error _ _ _ Hi).
  - by move=> q0 /Hu2 [ι [Ei Hi]]; exists ι; rw Henvb. }
have HP := finish (W:=V1) _ _ _ _ (code_at _ _ (set_accu Rb wsw) Hpl5 ltac:(pend)) Hvsw Hsib
  (pops0 _ (set_accu Rb wsw) (mode_nopop _ _ _ _ _ _ _ _ Hmode c3) HpRb).
rw -(mode_branch _ _ _ _ _ _ _ _ Hmode c3) in HP.
apply: (PostW_pre_regs V V1 _ _ _ s1 _ (set_accu (set_store R σ1) (accu_of wa ws)) HV1 Hs1) => //.
apply: (branch_post V1 _ _ _ _ _ _ _ _ _ _ _ [] c3 _ Hmode _ _ _ _ Hnr HP) => //.
by apply: star_trans Hs2 (star_trans _ _ _ _ _ Hjump Hmsb).
Qed.

Lemma sim_case_int ρ ci pt sc brs n b v :
  P_evalA ρ sc (L.Vint n) -> nth_error (constant_branches brs) (L.int_tag n) = Some b ->
  P_evalA ρ b v -> P_evalA ρ (Lcase ci pt sc brs) v.
Proof. by move=> IHsc; apply: case_int_gen IHsc (sim_force_done _ _). Qed.

Lemma sim_case_block ρ ci pt sc brs tag vs ids b v :
  P_evalA ρ sc (L.Vblock tag vs) -> 0 < tag ->
  nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
  #|ids| = #|vs| -> P_evalA (List.rev vs ++ ρ) b v -> P_evalA ρ (Lcase ci pt sc brs) v.
Proof. by move=> IHsc; apply: case_block_gen IHsc (sim_force_done _ _). Qed.

Lemma sim_case_accu ρ ci pt sc brs a args :
  P_evalA ρ sc (L.Vaccu a args) -> ~ slot sl (L.Vaccu a args) ->
  P_evalA ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ pt brs) []).
Proof. by move=> IHsc; apply: case_accu_gen IHsc (sim_force_done _ _). Qed.

Lemma sim_args_nil ρ : P_argsA ρ [] [].
Proof. by move=> V HV md r base i c0 code st st' FV tt s R Hmd _ H; case: H. Qed.

Lemma sim_args_cons ρ l ls v vs :
  P_evalA ρ l v -> eval_args_ok ρ ls vs -> P_argsA ρ ls vs -> P_argsA ρ (l :: ls) (v :: vs).
Proof.
move=> IHl Hls IHls V HV md r base i c0 code st st' FV tt s R Hmd Hwf _ Hloop Hok Hpre Hfuns Hle Hcenv Hm
  Henv Hsi Hrd Hpc0.
have Hpc : ~~ pop_head (if i =? 0 then c0 else Kpush :: c0) by case: (i =? 0).
move: Hwf => /= /andP [Hwl Hwls].
have {}Hloop : bind (compile_lam (gmode md) r l (base - i) (if i =? 0 then c0 else Kpush :: c0))
    (fun c => args_loop (compile_lam (gmode md) r) base (S i) ls c) st = (code, st') by [].
apply bind_inv in Hloop as [c1 [st1 [E1 E2]]].
have [Hle1 Hok1] := compile_lam_mono _ _ _ _ _ _ _ _ E1 Hok.
have [Hle2 _] := mono_args_loop (compile_lam (gmode md) r) base (S i) ls c1
  (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ E2 Hok1.
case: ls Hls IHls Hwls E2 Hle Hcenv Henv Hle2 => [|l' ls'] Hls IHls Hwls E2 Hle Hcenv Henv Hle2.
- inversion Hls; subst; move: E2 => [Ec Es]; subst c1 st1.
  have Ed : base - (i + #|[l]| - 1) = base - i by rw /=; lia.
  rw Ed in Hcenv Henv.
  have := IHl V HV md r (base - i) _ code st st' FV tt s R Hmd Hwl E1 Hok Hpre Hfuns Hcenv Hm Henv Hsi
    (npops0 _ _ Hpc) (tail_ret_none _ _ Hrd).
  move/(Post_none _ _ _ _ Hrd Hpc) => -[V1 [w [s' [HV1 [Hs [Hvw [Hsi' Hm']]]]]]].
  by exists V1, w, [], s'; split => //; split => //; split; first by constructor.
- set ls := l' :: ls'.
  have Hlen := eval_args_ok_length _ _ _ Hls.
  have Hpc1 : ~~ pop_head c1.
    by have [i1 [k1 [-> Hi1]]] := compile_lam_head _ _ _ _ _ _ _ _ _
         (env_rel_rec_ok _ _ _ _ _ Henv) Hwl E1; case: i1 Hi1.
  have [V1 [w1 [ws1 [s1 [HV1 [Hs1 [Hf1 [Hsi1 Hm1]]]]]]]] := IHls V HV md r base (S i) c1 code st1 st'
    FV tt s R Hmd Hwls
    ltac:(discriminate) E2 Hok1 Hpre Hfuns ltac:(rw /= in Hle *; lia)
    ltac:(by rw (_ : S i + #|ls| - 1 = i + #|l :: ls| - 1) //=; lia)
    Hm ltac:(by rw (_ : S i + #|ls| - 1 = i + #|l :: ls| - 1) //=; lia) Hsi erefl Hpc1.
  rw /= in Hm1.
  have [s2 [Hs2 Hm2]] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
  have Hlw : #|ls| = S #|ws1| by rw Hlen (Forall2_length Hf1).
  have Ed : base - i = base - (i + #|l :: ls| - 1) + #|map SVal (w1 :: ws1)|.
    by rw length_map /= -Hlw; move: Hle; rw /= => Hle; lia.
  have Henv1 := env_relW_mono _ _ _ _ _ _ _ HV1 Henv.
  have := IHl V1 (wle_trans _ _ _ HV HV1) md r (base - i) _ c1 st st1 FV
    (tt + #|map SVal (w1 :: ws1)|) s2 _ Hmd Hwl E1 Hok
    (prefix_le _ _ _ Hle2 Hpre) (funs_le _ _ Hle2 Hfuns)
    ltac:(rw Ed; exact: cenv_ok_push Hcenv) Hm2
    ltac:(by rw Ed; apply: (env_rel_push (W:=V1) _ _ _ _ R _ (map SVal (w1 :: ws1)) _ Hcenv _ _ _ Henv1))
    Hsi1 (npops0 _ _ Hpc) (tail_ret_none _ _ Hrd).
  move/(Post_none _ _ _ _ Hrd Hpc) => -[V2 [w [s3 [HV2 [Hs3 [Hvw [Hsi3 Hm3]]]]]]].
  exists V2, w, (w1 :: ws1), s3; split; first exact: wle_trans HV1 HV2.
  split; first by apply: star_trans Hs1 (star_trans _ _ _ _ _ Hs2 Hs3).
  split; first by constructor => //; exact: Forall2_vrelW_mono HV2 Hf1.
  by split.
Qed.

Lemma sim_apply_exact ρ n b vs v :
  vs <> [] -> #|vs| = n -> P_evalA (List.rev vs ++ ρ) b v -> P_applyA (L.Vclos ρ n b) vs v.
Proof.
move=> Hne Hn IH V HV wf ws extras ra e x rest a σ s Hvf Hf Hfx Hsi Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
case: (clos_entry (W:=V) _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm) => [|[|]]; revgoals.
  move=> [nu [m [lbl [fvs [vs0 [ws0 [Hpc [Hmo [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]].
  subst s ρ.
  apply: (call_poly_body (W:=V) nu m b lbl _ (vs0 ++ vs) (ws0 ++ ws) extras ra e x rest a v σ _ Hpc _
            (pargs_app Hf0 Hf) _ Hfx Hsi).
  1-3: first [by rw List.rev_app_distr; exact: (IH V HV)
             |by rw List.rev_app_distr; exact: (mode_ok_rev _ _ _ _ _ Hf Hmo)
             |by rw length_app -(pargs_length Hf0) -(Forall2_length Hf) EN; lia].
  move=> [md [N [lb [envv [ls [ρ0 [vs0 [ws0 [Hcb [Hf0 [Eρ [EN [Hn0 Es]]]]]]]]]]]]].
  subst s ρ.
  apply: (call_cofix_body V ρ0 N b lb envv ls (vs0 ++ vs) (ws0 ++ ws) extras ra e x rest a v σ _
            Hcb (Forall2_app Hf0 Hf) _ Hfx Hsi).
  1-2: first [by rw List.rev_app_distr -app_assoc; exact: (IH V HV)
             |by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf) EN; lia].
move=> [md [N [pr [p [FVT [envv [ρ0 [vs0 [ws0 [Hba [Hmo [Hwf [Henv [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]]]]]]].
subst s ρ.
apply: (call_body (W:=V) N pr b p FVT envv ρ0 (vs0 ++ vs) (ws0 ++ ws) extras ra e x rest a v σ _
          Hba Hmo Hwf Henv (Forall2_app Hf0 Hf) _ Hfx (ne_app_l _ _ (ne_app_r _ _ Hwne)) Hsi).
- by rw List.rev_app_distr -app_assoc; exact: (IH V HV).
- by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf) EN; lia.
Qed.

Lemma sim_apply_partial ρ n b vs :
  vs <> [] -> #|vs| < n -> P_applyA (L.Vclos ρ n b) vs (L.Vclos (List.rev vs ++ ρ) (n - #|vs|) b).
Proof.
move=> Hne Hn V HV wf ws extras ra e x rest a σ s Hvf Hf Hfx Hsi Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
case: (clos_entry (W:=V) _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm) => [|[|]]; revgoals.
  move=> [nu [m [lbl [fvs [vs0 [ws0 [Hpc [Hmo [Hf0 [Eρ [EN [Hn0 [Hpart Es]]]]]]]]]]]]].
  subst s ρ.
  have Hall := pargs_app Hf0 Hf.
  have Hne' : vs0 ++ vs <> [] by case: (vs0) => //.
  have Hlt : #|vs0 ++ vs| < S m by rw length_app EN; lia.
  have Hv := Hpart _ _ Hall Hne' Hlt ltac:(by rw List.rev_app_distr; exact: (mode_ok_rev _ _ _ _ _ Hf Hmo)).
  have E1 : S m - #|vs0 ++ vs| = n - #|vs| by rw length_app EN; lia.
  rw E1 List.rev_app_distr in Hv.
  have [w [s' [Hs [Hvw Hd]]]] := poly_partial_ret (W:=V) _ _ _ _ _ _ _ extras ra e x rest a _ σ
    Hpc Hall Hne' Hlt Hv Hsi.
  by exists V, w, s'; split; first exact: wle_refl.
  move=> [md [N [lb [envv [ls [ρ0 [vs0 [ws0 [Hcb [Hf0 [Eρ [EN [Hn0 Es]]]]]]]]]]]]].
  subst s ρ.
  have Hall := Forall2_app Hf0 Hf.
  have Hlt : #|vs0 ++ vs| < N by rw length_app EN; lia.
  have [w [s' [Hs [Hvw Hd]]]] := partial_cofix_ret (W:=V) _ _ _ _ _ _ _ _ extras ra e x rest a σ
    Hcb Hall Hlt Hsi.
  have E1 : N - #|vs0 ++ vs| = n - #|vs| by rw length_app EN; lia.
  rw E1 List.rev_app_distr -app_assoc in Hvw Hd.
  by exists V, w, s'; split; first exact: wle_refl.
move=> [md [N [pr [p [FVT [envv [ρ0 [vs0 [ws0 [Hba [Hmo [Hwf [Henv [Hf0 [Eρ [EN [Hn0 [Hpart Es]]]]]]]]]]]]]]]]]].
subst s ρ.
have Hall := Forall2_app Hf0 Hf.
have Hne' : vs0 ++ vs <> [] by case: (vs0) => //.
have Hlt : #|vs0 ++ vs| < N by rw length_app EN; lia.
have Hv := Hpart _ _ Hall Hne' Hlt.
have E1 : N - #|vs0 ++ vs| = n - #|vs| by rw length_app EN; lia.
rw E1 List.rev_app_distr -app_assoc in Hv.
have [w [s' [Hs [Hvw Hd]]]] := partial_ret (W:=V) _ _ _ _ _ _ _ _ extras ra e x rest a _ σ
  Hba Hall Hne' Hlt Hv Hsi.
by exists V, w, s'; split; first exact: wle_refl.
Qed.

Lemma sim_apply_over ρ n b vs1 vs2 v1 v :
  vs1 <> [] -> #|vs1| = n -> vs2 <> [] -> P_evalA (List.rev vs1 ++ ρ) b v1 ->
  apply_ok v1 vs2 v -> P_applyA v1 vs2 v -> P_applyA (L.Vclos ρ n b) (vs1 ++ vs2) v.
Proof.
move=> Hne1 Hn Hne2 IH Happ IHapp V HV wf ws extras ra e x rest a σ s Hvf Hf Hfx Hsi Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have [ws1 [ws2 [Hf1 [Hf2 Ews]]]] := Forall2_app_inv_l _ _ Hf; subst ws; clear Hf.
have Hw1 : ws1 <> [] by move=> E; subst ws1; apply: Hne1; apply/length_zero_iff_nil; exact: Forall2_length Hf1.
case: ws2 Hf2 Hnorm => [|w2 ws2] Hf2 Hnorm.
  by exfalso; apply: Hne2; apply/length_zero_iff_nil; exact: Forall2_length Hf2.
rw -app_assoc in Hnorm.
case: (clos_entry (W:=V) _ _ _ _ _ _ _ _ _ _ _ Hvf Hf1 Hw1 Hnorm) => [|[|]]; revgoals.
  move=> [nu [m [lbl [fvs [vs0 [ws0 [Hpc [Hmo [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]].
  subst s ρ.
  have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
    call_poly_body (W:=V) nu m b lbl (Vclos (Cpos (lpos lbl)) closure_info fvs) (vs0 ++ vs1) (ws0 ++ ws1)
      ((w2 :: ws2) ++ extras) ra e x rest a v1 σ
      ltac:(by rw List.rev_app_distr; exact: (IH V HV)) Hpc
      ltac:(by rw List.rev_app_distr; exact: (mode_ok_rev _ _ _ _ _ Hf1 Hmo))
      (pargs_app Hf0 Hf1)
      ltac:(by rw length_app -(pargs_length Hf0) -(Forall2_length Hf1) EN; lia)
      (fun _ => apply_ok_fun _ _ _ Happ) Hsi.
  have [V2 [w [s2 [HV2 [Hs2 [Hvw Hd]]]]]] := IHapp V1 (wle_trans _ _ _ HV HV1) w1 (w2 :: ws2) extras
    ra e x rest a1 σ1 s1 Hvw1 (Forall2_vrelW_mono _ _ _ _ HV1 Hf2) Hfx Hsi1 Hn1.
  exists V2, w, s2; split; first exact: wle_trans HV1 HV2.
  by split => //; apply: star_trans Hs1 Hs2.
  move=> [md [N [lb [envv [ls [ρ0 [vs0 [ws0 [Hcb [Hf0 [Eρ [EN [Hn0 Es]]]]]]]]]]]]].
  subst s ρ.
  have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
    call_cofix_body V ρ0 N b lb envv ls (vs0 ++ vs1) (ws0 ++ ws1)
      ((w2 :: ws2) ++ extras) ra e x rest a v1 σ
      ltac:(by rw List.rev_app_distr -app_assoc; exact: (IH V HV)) Hcb
      (Forall2_app Hf0 Hf1)
      ltac:(by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf1) EN; lia)
      (fun _ => apply_ok_fun _ _ _ Happ) Hsi.
  have [V2 [w [s2 [HV2 [Hs2 [Hvw Hd]]]]]] := IHapp V1 (wle_trans _ _ _ HV HV1) w1 (w2 :: ws2) extras
    ra e x rest a1 σ1 s1 Hvw1 (Forall2_vrelW_mono _ _ _ _ HV1 Hf2) Hfx Hsi1 Hn1.
  exists V2, w, s2; split; first exact: wle_trans HV1 HV2.
  by split => //; apply: star_trans Hs1 Hs2.
move=> [md [N [pr [p [FVT [envv [ρ0 [vs0 [ws0 [Hba [Hmo [Hwf [Henv [Hf0 [Eρ [EN [Hn0 [_ Es]]]]]]]]]]]]]]]]]].
subst s ρ.
have [V1 [w1 [s1 [HV1 [Hs1 [_ [a1 [σ1 [Hsi1 [Hvw1 Hn1]]]]]]]]]] :=
  call_body (W:=V) N pr b p FVT envv ρ0 (vs0 ++ vs1) (ws0 ++ ws1)
    ((w2 :: ws2) ++ extras) ra e x rest a v1 σ
    ltac:(by rw List.rev_app_distr -app_assoc; exact: (IH V HV)) Hba Hmo Hwf Henv
    (Forall2_app Hf0 Hf1)
    ltac:(by rw length_app -(Forall2_length Hf0) -(Forall2_length Hf1) EN; lia)
    (fun _ => apply_ok_fun _ _ _ Happ) (ne_app_r _ _ (ne_cons_app _ _ _)) Hsi.
have [V2 [w [s2 [HV2 [Hs2 [Hvw Hd]]]]]] := IHapp V1 (wle_trans _ _ _ HV HV1) w1 (w2 :: ws2) extras
  ra e x rest a1 σ1 s1 Hvw1 (Forall2_vrelW_mono _ _ _ _ HV1 Hf2) Hfx Hsi1 Hn1.
exists V2, w, s2; split; first exact: wle_trans HV1 HV2.
by split => //; apply: star_trans Hs1 Hs2.
Qed.

(** [P_applyA] for an accumulator, whose arguments may be instances. *)
Lemma sim_apply_accuU a args vs :
  vs <> [] -> forall V, wle W V -> forall wf ws extras ra e x rest a1 σ s,
    frelW V σ (L.Vaccu a args) wf -> Forall2 (vrelU V) vs ws ->
    (extras <> [] -> is_fun (L.Vaccu a (args ++ vs))) -> store_invW V σ ->
    norm (entry a1 wf (ws ++ extras) (frame ra e x ++ rest) σ) s ->
    exists W' w s', wle V W' /\ star s s' /\ retrelW W' extras (L.Vaccu a (args ++ vs)) w /\
      done_retW W' (L.Vaccu a (args ++ vs)) w extras ra e x rest s'.
Proof.
move=> Hne V HV wf ws extras ra e x rest a1 σ s Hvf HfU Hfx Hsi Hnorm.
have Hf := HfU.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil;
  exact: Forall2_length Hf.
have Hcase :
    (exists wa ws0, arelW V a wa /\ Forall2 (vrelU V) args ws0 /\ wf = accu_of wa ws0) \/
    (exists n cps env j p q, a = L.Arel n /\ args = [] /\ wf = Vinfix cps env j /\ sl n /\
       (Z.of_nat n < 2 ^ 31)%Z /\
       nth_error cps j = Some (Cpos p) /\ decode c (Cpos p) = Some (Imakeaccu n, q)).
{ inversion Hvf as [| | | |? ? ? ? Har Hf0| | | |n0 cps0 env0 j0 p0 q0 Hsl Hb Hj Hdp| | | |]; subst.
  - by left; do 2 eexists; eauto.
  - by right; exists n0, cps0, env0, j0, p0, q0. }
case: Hcase => [[wa [ws0 [Har [Hf0 Ewf]]]]|[n [cps [env [j [p [q [En [Ea [Ewf [Hsl [Hb [Hj Hdp]]]]]]]]]]]]];
  last first.
{ (* a function slot of [mk_fix_body]'s copy: MAKEACCU *)
  subst a args wf.
  have Es : s = entry a1 (Vinfix cps env j) (ws ++ extras) (frame ra e x ++ rest) σ.
    by move: Hnorm; rw /norm /entry /= Hj Hdp.
  subst s.
  have Hl : S (#|ws ++ extras| - 1) = #|ws ++ extras|.
    by rw length_app; case: (ws) Hwne => //= *; lia.
  exists V, (accu_of (rel_atom n) ws),
    (mkState ra rest (accu_of (rel_atom n) (ws ++ extras)) e x σ).
  split; first exact: wle_refl.
  split.
  { apply: star_one.
    - rw /entry /= Hj. apply: SR_makeaccu; [exact: Hdp|by rw Hl pop_vals_map|exact: pop_frame_frame].
    - apply: (gdyn_safe _ _ _ (Imakeaccu n) q) => //; last by pend.
      by rw /entry /= Hj Hdp. }
  split; first by apply: vrel_ret; apply: vr_accu; [exact: ar_relkey Hsl Hb|].
  case: extras {Hfx Hnorm Hl} => [|y ys]; first by rw /done_retW app_nil_r.
  exists a1, σ; split => //; split; first by left; apply: vr_accu; [exact: ar_relkey Hsl Hb|].
  rw /accu_of (_ : rel_atom n :: ws ++ y :: ys = (rel_atom n :: ws) ++ y :: ys) //.
  by apply: accu_entry. }
subst wf.
have Hca := arelW_not_cofix _ _ _ Har.
have Es := norm_det _ _ _ Hnorm (accu_entry a1 (wa :: ws0) (ws ++ extras) ra e x rest σ
  ltac:(by case: (ws) Hwne) Hca).
subst s.
exists V, (accu_of wa (ws0 ++ ws)), (mkState ra rest
  (Vclos Caccumulate closure_info ((wa :: ws0) ++ ws ++ extras)) e x σ).
split; first exact: wle_refl.
split; first exact: star_refl.
split; first by apply: vrel_ret; apply: vr_accu Har (Forall2_app Hf0 HfU).
case: extras {Hfx Hnorm} => [|y ys]; first by rw /done_retW app_nil_r.
exists a1, σ; split => //; split; first by left; apply: vr_accu Har (Forall2_app Hf0 HfU).
rw /accu_of (_ : (wa :: ws0) ++ ws ++ y :: ys = (wa :: ws0 ++ ws) ++ y :: ys).
  by rw /= app_assoc.
by apply: accu_entry.
Qed.

Lemma sim_apply_accu a args vs :
  vs <> [] -> P_applyA (L.Vaccu a args) vs (L.Vaccu a (args ++ vs)).
Proof.
move=> Hne V HV wf ws extras ra e x rest a1 σ s Hvf Hf.
exact: sim_apply_accuU Hne V HV wf ws extras ra e x rest a1 σ s Hvf (Forall2_vrelU _ _ _ Hf).
Qed.

(** The call of an accumulator on arguments. *)
Lemma appn_accu V a wa vs ws cp :
  wle W V -> vrelW V (L.Vaccu a []) wa -> Forall2 (vrelU V) vs ws -> vs <> [] ->
  code_val wa = Some cp ->
  forall σ, store_invW V σ ->
  forall extras ra e x rest, (extras <> [] -> is_fun (L.Vaccu a vs)) ->
    exists V2 w' s3, wle V V2 /\
      star (entry wa wa (ws ++ extras) (frame ra e x ++ rest) σ) s3 /\
      retrelW V2 extras (L.Vaccu a vs) w' /\ done_retW V2 (L.Vaccu a vs) w' extras ra e x rest s3.
Proof.
move=> HV Hva Hf Hne Ewf σ Hsi extras ra e x rest Hfx.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have [s2 Hn2] := norm_entry (W:=V) _ _ wa (ws ++ extras) ra e x rest σ Hva ltac:(done)
  ltac:(by case: (ws) Hwne) Hsi.
have [V2 [w' [s3 [HV2 [Hs3 [Hvw Hd3]]]]]] :=
  sim_apply_accuU a [] vs Hne V HV wa ws extras ra e x rest wa σ s2 (or_introl Hva) Hf Hfx Hsi Hn2.
exists V2, w', s3; split => //; split => //.
exact: star_trans (norm_gstar (W:=V) _ _ _ _ _ _ _ Hva Hn2) Hs3.
Qed.

(** ** Applying fixpoints *)

(** The closure of a partial application whose code is a RESTART at
    [p - 1] (GRAB, GRABREC), applied to further arguments: RESTART enters
    [p] with all of them. *)
Lemma restart_ret V v p envv allx extras ra e x rest a σ :
  decode c (Cpos (p - 1)) = Some (Irestart, p) -> extras <> [] -> store_invW V σ ->
  vrelW V v (Vclos (Cpos (p - 1)) closure_info (envv :: allx)) ->
  done_retW V v (Vclos (Cpos (p - 1)) closure_info (envv :: allx)) extras ra e x rest
    (at_fun p envv (allx ++ extras) (frame ra e x ++ rest) a σ).
Proof.
move=> Hd1; case: extras => [//|y ys] _ Hsi Hv.
exists a, σ; split => //; split; first by left.
rw /norm (_ : st_pc (entry _ _ _ _ _) = Cpos (p - 1)) // Hd1.
rw /at_fun /entry map_app -app_assoc
   (_ : #|allx ++ y :: ys| - 1 = #|y :: ys| - 1 + #|allx|); first by rw length_app /=; lia.
exact: SR_restart Hd1.
Qed.

(** Finishing an evaluation after a run that leaves its value in [accu],
    in a larger world and another store. *)
Lemma finish_stepW W0 W1 cont v s s' R a σ' :
  wle W0 W1 -> star s s' -> matchk cont s' (set_store (set_accu R a) σ') -> vrelW W1 v a ->
  store_invW W1 σ' -> pops_ok cont R -> PostW W0 cont v s R.
Proof.
move=> HW Hs Hm Hv Hi Hn.
apply: (PostW_pre W0 W1 _ _ _ _ R a σ' HW Hs).
exact: finish Hm Hv Hi Hn.
Qed.

(** The same when the store has not changed. *)
Lemma finish_step W0 cont v s s' R a :
  star s s' -> matchk cont s' (set_accu R a) -> vrelW W0 v a -> store_invW W0 (r_store R) ->
  pops_ok cont R -> PostW W0 cont v s R.
Proof.
move=> Hs Hm Hv Hi Hn.
exact: (finish_stepW W0 W0 cont v s s' R a (r_store R) (wle_refl _) Hs Hm Hv Hi Hn).
Qed.

Lemma sim_apply_fix_partial ρ defs i args vs d :
  vs <> [] -> nth_error defs i = Some d -> #|args ++ vs| <= lf_rarg d ->
  P_applyA (L.Vfix ρ defs i args) vs (L.Vfix ρ defs i (args ++ vs)).
Proof.
move=> Hne Hd Hle W' HW wf ws extras ra e x rest a σ s Hvf Hf Hfx Hinv Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have [md [lbls [FVT [fvs [tcs [ws0 [d' [l [Hfc [Hmo [Hwf [HFV [Huf [Hf0 [Hd' [Hl Es]]]]]]]]]]]]]]]] :=
  fix_entry _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm.
rw Hd in Hd'; case: Hd' => E; subst d' s.
have [ids [b [l' [_ [Hl' [Hd0 [_ H4]]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
rw Hl in Hl'; case: Hl' => E3; subst l'.
have Hall := Forall2_app Hf0 Hf.
have Hne' : args ++ vs <> [] by exact: ne_app_r.
have Hlen : #|ws0 ++ ws| = #|args ++ vs| by rw (Forall2_length Hall).
have Hwne' : ws0 ++ ws <> [] by exact: ne_app_r.
set wr := Vclos (Cpos (lpos l - 1)) closure_info (fixv lbls fvs tcs i :: ws0 ++ ws).
have Hv : vrelW W' (L.Vfix ρ defs i (args ++ vs)) wr.
  exact: (vr_fix_partial _ _ _ _ _ _ _ _ _ _ _ _ Hfc Hmo Hwf HFV Huf Hd Hl Hne' Hle Hall).
exists W'; case: extras Hfx {Hnorm} => [|y ys] Hfx.
- exists wr, (mkState ra rest wr e x σ).
  split; first exact: wle_refl.
  split; last by split.
  apply: star_one; last first.
    apply: (dyn_grabrec _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc Hl Hd0); first by rw app_nil_r.
    move=> w Hr _. move: Hr. rw app_nil_r Hlen. lia.
  rw app_nil_r.
  by apply: grabrec_partial Hd0 Hwne' _; lia.
- have Hl1 : 1 <= #|args ++ vs| by case: (args ++ vs) Hne' => //= *; lia.
  have Hd1 := H4 ltac:(lia).
  exists wr,
    (at_fun (lpos l) (fixv lbls fvs tcs i) ((ws0 ++ ws) ++ y :: ys) (frame ra e x ++ rest) a σ).
  split; first exact: wle_refl.
  split; first exact: star_refl.
  split => //.
  exact: restart_ret Hd1 _ Hinv Hv.
Qed.

Lemma sim_apply_fix_accu ρ defs i args vs d a aargs :
  vs <> [] -> nth_error defs i = Some d ->
  nth_error (args ++ vs) (lf_rarg d) = Some (L.Vaccu a aargs) -> ~ slot sl (L.Vaccu a aargs) ->
  P_applyA (L.Vfix ρ defs i args) vs
    (L.Vaccu (L.Afix (L.Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
             (skipn (S (lf_rarg d)) (args ++ vs))).
Proof.
move=> Hne Hd Hnth Hns W' HW wf ws extras ra e x rest a1 σ s Hvf Hf Hfx Hinv Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have [md [lbls [FVT [fvs [tcs [ws0 [d' [l [Hfc [Hmo [Hwf [HFV [Huf [Hf0 [Hd' [Hl Es]]]]]]]]]]]]]]]] :=
  fix_entry _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm.
rw Hd in Hd'; case: Hd' => E; subst d' s.
have [ids [b [l' [_ [Hl' [Hd0 _]]]]]] := fix_layout _ _ _ _ _ _ Hfc Hd _ Hwf.
rw Hl in Hl'; case: Hl' => E3; subst l'.
have Hall := Forall2_app Hf0 Hf.
have [wacc [Hw Hvacc]] := Forall2_nth_error_Some _ _ Hall Hnth.
have Hacc := vrel_accu_is_accu _ _ _ Hvacc Hns.
have Hrl : lf_rarg d < #|ws0 ++ ws| := nth_error_Some_length Hw.
have Hrl' : lf_rarg d < #|args ++ vs| := nth_error_Some_length Hnth.
have Hw' : nth_error ((ws0 ++ ws) ++ extras) (lf_rarg d) = Some wacc.
  by rw nth_error_app1.
have Hstep := grabrec_accu (fixv lbls fvs tcs i) l (lf_rarg d) ((ws0 ++ ws) ++ extras) ra e x rest a1
  wacc σ Hd0 Hw' Hacc.
have Ef : firstn (lf_rarg d) ((ws0 ++ ws) ++ extras) = firstn (lf_rarg d) (ws0 ++ ws).
  rw firstn_app (_ : lf_rarg d - #|ws0 ++ ws| = 0); first lia.
  by rw firstn_O app_nil_r.
have Esk : skipn (S (lf_rarg d)) ((ws0 ++ ws) ++ extras) = skipn (S (lf_rarg d)) (ws0 ++ ws) ++ extras.
  rw skipn_app (_ : S (lf_rarg d) - #|ws0 ++ ws| = 0); first lia.
  by rw skipn_0.
rw Ef Esk in Hstep.
set wa := Vblock atom_fix_tag [wacc; Vclos (Cpos (lpos l + 2)) closure_info
                                        (fixv lbls fvs tcs i :: firstn (lf_rarg d) (ws0 ++ ws))]
  in Hstep *.
have Hv : vrelW W' (L.Vaccu (L.Afix (L.Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
             (skipn (S (lf_rarg d)) (args ++ vs))) (accu_of wa (skipn (S (lf_rarg d)) (ws0 ++ ws))).
  apply: vr_accu; last by apply: Forall2_vrelU; exact: Forall2_skipn.
  apply: (ar_fix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvacc Hfc Hmo Hwf HFV Huf Hd Hl); last exact: Forall2_firstn.
  by rw firstn_length_le; lia.
exists W', (accu_of wa (skipn (S (lf_rarg d)) (ws0 ++ ws))),
  (mkState ra rest (accu_of wa (skipn (S (lf_rarg d)) (ws0 ++ ws) ++ extras)) e x σ).
split; first exact: wle_refl.
split.
  apply: star_one Hstep _.
  apply: (dyn_grabrec _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc Hl Hd0).
    exact: ne_app_l _ _ (ne_app_r _ _ Hwne).
  move=> w0 _ Hw0. rw Hw' in Hw0. case: Hw0 => <-.
  apply: vrel_rec_arg Hvacc _. right. by exists a, aargs.
split => //.
case: extras {Hfx Hstep Hw' Ef Esk Hnorm} => [|y ys]; first by rw /done_retW app_nil_r.
exists a1, σ; split => //; split; [by left|exact: accu_entry].
Qed.

Lemma sim_apply_fix_exact ρ defs i args vs d ids b vr v :
  vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
  #|args ++ vs| = #|ids| -> P_evalA (List.rev (args ++ vs) ++ L.fix_env ρ defs) b v ->
  P_applyA (L.Vfix ρ defs i args) vs v.
Proof.
move=> Hne Hd Hb Hnth Hctor Hlen IH W' HW wf ws extras ra e x rest a σ s Hvf Hf Hfx Hinv Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have [md [pr [p [envv [FVT [wsall [Hs1 [Hall [Hba [Hmo [Hwb [Henv _]]]]]]]]]]]] :=
  fix_unfold_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor.
have Hs := star_step _ _ _ _ _ Hs1 (star_refl _ _ _)
  (fix_unfold_dyn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor).
have [W1 [w [s' [HW1 [Hs' Hrest]]]]] := call_body (W:=W') #|ids| pr b p FVT envv (L.fix_env ρ defs)
  (args ++ vs) wsall extras ra e x rest a v σ (IH W' HW) Hba Hmo Hwb Henv Hall
  ltac:(by rw -(Forall2_length Hall)) Hfx
  (ne_app_l wsall extras ltac:(by move=> E; move: (Forall2_length Hall); rw E length_app;
                         case: (vs) Hne => //= *; lia)) Hinv.
by exists W1, w, s'; split => //; split => //; apply: star_trans Hs Hs'.
Qed.

Lemma sim_apply_fix_grab ρ defs i args vs d ids b vr :
  vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
  #|args ++ vs| < #|ids| ->
  P_applyA (L.Vfix ρ defs i args) vs
    (L.Vclos (List.rev (args ++ vs) ++ L.fix_env ρ defs) (#|ids| - #|args ++ vs|) b).
Proof.
move=> Hne Hd Hb Hnth Hctor Hlt W' HW wf ws extras ra e x rest a σ s Hvf Hf Hfx Hinv Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have [md [pr [p [envv [FVT [wsall [Hs1 [Hall [Hba [Hmo [Hwb [Henv Hpart]]]]]]]]]]]] :=
  fix_unfold_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor.
have Hs := star_step _ _ _ _ _ Hs1 (star_refl _ _ _)
  (fix_unfold_dyn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor).
have Hne' : args ++ vs <> [] by exact: ne_app_r.
have Hv := Hpart _ _ Hall Hne' Hlt.
have [w [s' [Hs' [Hvw Hrest]]]] :=
  partial_ret (W:=W') _ _ _ _ _ _ _ _ extras ra e x rest a _ σ Hba Hall Hne' Hlt Hv Hinv.
exists W', w, s'; split; first exact: wle_refl.
by split => //; apply: star_trans Hs Hs'.
Qed.

Lemma sim_apply_fix_over ρ defs i args vs vs1 vs2 d ids b vr v1 v :
  vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> L.is_ctor_value vr ->
  args ++ vs = vs1 ++ vs2 -> #|vs1| = #|ids| -> vs2 <> [] ->
  P_evalA (List.rev vs1 ++ L.fix_env ρ defs) b v1 ->
  apply_ok v1 vs2 v -> P_applyA v1 vs2 v ->
  P_applyA (L.Vfix ρ defs i args) vs v.
Proof.
move=> Hne Hd Hb Hnth Hctor Esplit Hlen1 Hne2 IH Happ IHapp W' HW wf ws extras ra e x rest a σ s
  Hvf Hf Hfx Hinv Hnorm.
have {}Hvf := frel_vrel _ _ _ _ Hvf erefl.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have [md [pr [p [envv [FVT [wsall [Hs1 [Hall [Hba [Hmo [Hwb [Henv _]]]]]]]]]]]] :=
  fix_unfold_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor.
have Hs := star_step _ _ _ _ _ Hs1 (star_refl _ _ _)
  (fix_unfold_dyn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hvf Hf Hwne Hnorm Hd Hb Hnth Hctor);
  clear Hs1.
rw Esplit in Hall.
have [ws1 [ws2 [Hf1 [Hf2 Ews]]]] := Forall2_app_inv_l _ _ Hall; subst wsall; clear Hall.
case: ws2 Hf2 Hs => [|w2 ws2] Hf2 Hs.
  by exfalso; apply: Hne2; apply/length_zero_iff_nil; exact: Forall2_length Hf2.
rw -app_assoc in Hs.
have [W1 [w1 [s1 [HW1 [Hs1 [_ [a1 [σ1 [Hinv1 [Hvw1 Hn1]]]]]]]]]] :=
  call_body (W:=W') #|ids| pr b p FVT envv (L.fix_env ρ defs) vs1 ws1
  ((w2 :: ws2) ++ extras) ra e x rest a v1 σ (IH W' HW) Hba Hmo Hwb Henv Hf1
  ltac:(by rw -(Forall2_length Hf1)) (fun _ => apply_ok_fun _ _ _ Happ)
  (ne_app_r _ _ (ne_cons_app _ _ _)) Hinv.
have [W2 [w [s2 [HW2 [Hs2 [Hvw Hd2]]]]]] := IHapp W1 (wle_trans _ _ _ HW HW1) w1 (w2 :: ws2) extras
  ra e x rest a1 σ1 s1 Hvw1 (Forall2_vrelW_mono _ _ _ _ HW1 Hf2) Hfx Hinv1 Hn1.
exists W2, w, s2; split; first exact: wle_trans HW1 HW2.
by split => //; apply: star_trans Hs (star_trans _ _ _ _ _ Hs1 Hs2).
Qed.

Lemma sim_prod ρ dom codom vd vc :
  eval_ok ρ dom vd -> P_evalA ρ dom vd -> eval_ok ρ codom vc -> P_evalA ρ codom vc ->
  P_evalA ρ (Lprod dom codom) (L.Vblock 0 [vd; vc]).
Proof.
move=> Hd IHd Hc IHc W' HW md r sz cont code st st' FV tt s R Hmd Hwf.
rw compile_lam_prod => Hcomp Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
move: Hwf => /= /andP [Hwd Hwc].
have Hargs : eval_args_ok ρ [dom; codom] [vd; vc].
  by apply: ok_args_cons Hd _; apply: ok_args_cons Hc (ok_args_nil _).
have IHargs : P_argsA ρ [dom; codom] [vd; vc].
  by apply: sim_args_cons IHd _ _; [apply: ok_args_cons Hc (ok_args_nil _)
    |apply: sim_args_cons IHc (ok_args_nil _) (sim_args_nil _)].
exact: (sim_makeblock_gen W' ρ 0 [dom; codom] [vd; vc] r sz cont code st st' FV tt s R Hargs
  (IHargs W' HW) ltac:(by []) ltac:(rw /=; lia) Hmd ltac:(by rw /= Hwd Hwc)
  Hcomp Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp).
Qed.

Lemma sim_sort ρ s0 :
  L.is_closed_sort (L.cur_inst ρ) s0 -> P_evalA ρ (Lsort s0) (L.Vaccu (L.Asort s0) []).
Proof.
move=> Hcl W' HW md r sz cont code st st' FV tt s R Hmd Hwf /= Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
have Hs0 : closed_sort (ge_univ (gmode md)) s0.
  destruct md as [|nu]; first by rw (gmode_global Global erefl).
  by case: Hmd => ι [Ei _]; move: Hcl; rw Ei.
apply bind_inv in Hc as [[] [st1 [_ Hc]]]; rw Hs0 in Hc.
rw /compile_structured_constant in Hc.
apply bind_inv in Hc as [[] [st2 [_ Hc]]].
move: Hc => [Ec _]; subst code.
have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm erefl
  (erefl : sexec1 (Kconst (Const_sort s0)) R = Some (set_accu R (value_of_const ge (Const_sort s0)))).
apply: (finish_step _ _ _ _ _ _ _ Hs Hm' _ Hinv (npops_sp _ _ _ _ _ _ Henv Hnp)).
by apply: vr_accu; [exact: ar_sort|constructor].
Qed.

(** ** Universe instances

    The value of an instance [ι] is the OCaml instance of its levels
    ([Emit.level_val]). Code run in an instance finds the current one
    below the arguments of a polymorphic constant or in the closure
    environment ([univ_relW]). *)

(** SUBSTINSTANCE on the values of the instances computes the value of
    [L.inst_eval]. The index [n] of a variable [Var n] is an OCaml [int]
    and the instance [ι] an OCaml array: [ι] has at most [2^62] levels. *)
Lemma subst_inst_levels_val ι u u' :
  (Z.of_nat #|ι| <= 2 ^ 62)%Z -> L.inst_eval (Some ι) u = Some u' ->
  subst_inst_levels (map (level_val ge) ι) (map (level_val ge) u) = Some (map (level_val ge) u').
Proof.
move=> Hb; rw /L.inst_eval; elim: u u' => [|l u IH] u' /=; first by case=> <-.
case El: L.subst_level => [l'|] //=; case Eu: map_option_out => [lr|] //= [<-] /=.
rw (IH _ Eu) /=.
case: l El => [|s|n] /=; [by case=> <-|by case=> <-|move=> En].
have Hn : (n < #|ι|)%nat by apply: nth_error_Some_length En.
rw /subst_level /= imm_of_int_nat; first lia.
have -> : (0 <=? Z.of_nat n)%Z = true by apply/Z.leb_le; lia.
by rw Nat2Z.id nth_error_map En.
Qed.

Lemma inst_eval_vars ι k u :
  is_level_vars k u -> k + #|u| = #|ι| -> L.inst_eval (Some ι) u = Some (skipn k ι).
Proof.
rw /L.inst_eval; elim: u k => [|l u IH] k /=.
- by move=> _ E; rw Nat.add_0_r in E; rw E skipn_all.
- case: l => // n /andP [Hn Hv] E.
  have En : n = k by move: Hn => /=; case: (eqb_spec (Some n) (Some k)) => // -[].
  subst n; rw (IH (S k) Hv ltac:(lia)) /=.
  have [x Ex] : exists x, nth_error ι k = Some x.
    by case E': (nth_error ι k) => [x|]; [exists x|apply nth_error_None in E'; lia].
  rw Ex; congr Some.
  by rw (skipn_nth_error_cons _ _ _ Ex).
Qed.

Lemma inst_eval_closed ι u :
  forallb (fun l => if var_index l is Some _ then false else true) u -> L.inst_eval (Some ι) u = Some u.
Proof.
rw /L.inst_eval; elim: u => [|l u IH] //= /andP [Hl Hu].
by rw (IH Hu); case: l Hl.
Qed.

(** The code of [compile_instance] loads the value of the instance. *)
Lemma compile_instance_run md ρ r sz FV R u u' K st code st' s :
  mode_ok md ρ -> isB md \/ u <> [] ->
  univ_relW ρ r sz FV R -> fv_ok st ->
  compile_instance (gmode md) r u sz K st = (code, st') ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV ->
  L.inst_eval (L.cur_inst ρ) u = Some u' -> matchk code s R ->
  exists s1, star s s1 /\ matchk K s1 (set_accu R (inst_val u')).
Proof.
case: md => [|nu] Hmd Hcl.
  case: Hcl => [//|Hu] _ _ Hc Hpre Hi Hm.
  apply bind_inv in Hc as [[] [st1 [_ Hc]]].
  move: Hc; rw /= (gmode_global Global erefl) /= => Hc.
  apply bind_inv in Hc as [[] [st2 [_ Ec]]]; case: Ec => Ecode _; subst code.
  move: Hi; rw /= in Hmd; rw Hmd => -[<-].
  exact: advance Hm erefl erefl.
move: Hmd => [ι [Ei [Hl Hb]]] Hu Hok Hc Hpre; rw Ei => Hi Hm.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; case Et: is_toplevel_inst => Hc.
  apply bind_inv in Hc as [k [st2 [Ek Ec]]]; case: Ec => Ecode Est; subst code st2.
  have [ι' [Ei' Hx]] := pos_instance_run _ _ _ _ _ _ _ _ Hu Hok1 Ek Hpre.
  rw Ei in Ei'; case: Ei' => Eι; subst ι'.
  move: Et => /andP [/Nat.eqb_spec El Hv].
  move: Hi; rw (inst_eval_vars ι 0 u Hv ltac:(simpl; lia)) /= => -[<-].
  exact: advance Hm (pos_instance_grows _ _ _ _ _ Ek) Hx.
case Ecl: is_closed_inst Hc => Hc.
  apply bind_inv in Hc as [[] [st2 [E2 Ec]]]; case: Ec => Ecode Est; subst code.
  move: Hi; rw (inst_eval_closed _ _ Ecl) => -[<-].
  exact: advance Hm erefl erefl.
apply bind_inv in Hc as [k [st2 [Ek Ec]]]; case: Ec => Ecode Est; subst code st2.
have [ι' [Ei' Hx]] := pos_instance_run _ _ _ _ _ _ _ _ Hu Hok1 Ek Hpre.
rw Ei in Ei'; case: Ei' => Eι; subst ι'.
have [s1 [Hs1 Hm1]] := advance _ _ _ _ _ _ _ _ _ Hm (pos_instance_grows _ _ _ _ _ Ek) Hx.
have [q [Es1 Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm1 erefl.
move: Hpl => /placed_app [Hp1 Hp2].
have [id [Hgd Hd]] := decode_substinstance ge c gd lpos _ q Hp1.
subst s1.
set p := (q + isize (emit_instr (Ksubstinstance u)))%Z.
exists (at_pc (Cpos p) (set_accu R (inst_val u'))); split; last by at_code.
have Hst : step_rel c gd (at_pc (Cpos q) (set_accu R (inst_val ι)))
    (Continue (at_pc (Cpos p) (set_accu R (inst_val u')))).
  rw /at_pc /=.
  apply: SR_substinstance Hd Hgd (inst_levels_val _) (inst_levels_val _) _.
  exact: (subst_inst_levels_val ι u u' ltac:(lia) Hi).
by apply: (star_trans _ _ _ _ _ Hs1 (star_step _ _ _ _ _ Hst (star_refl _ _ _) _)); gsafe.
Qed.

(** The code of the instance and of the constant of [compile_constant]
    with no argument. *)
Lemma const_inst_prefix md ρ r sz FV R kn u u' K st code st' s :
  mode_ok md ρ -> isB md \/ u <> [] ->
  univ_relW ρ r sz FV R -> fv_ok st ->
  comp_args (fun a sz cont => a sz cont) [compile_instance (gmode md) r u] sz
    (Kpush :: Kgetglobal kn :: K) st = (code, st') ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV ->
  L.inst_eval (L.cur_inst ρ) u = Some u' -> matchk code s R ->
  exists s1, star s s1 /\
    matchk K s1 (mkRegs (map SVal [inst_val u'] ++ r_sp R) (ge_const_val ge kn) (r_env R) (r_extra R)
                  (r_store R)).
Proof.
move=> Hmd Hcl Hu Hok Ea Hpre Hi Hm.
rw comp_args_loop /= Nat.add_0_r Nat.sub_0_r in Ea.
apply bind_inv in Ea as [c1 [st4 [Ea Eb]]]; case: Eb => Ec1 Est; subst code st4.
have [s1 [Hs1 Hm1]] := compile_instance_run _ _ _ _ _ _ _ _ _ _ _ _ _ Hmd Hcl Hu Hok Ea Hpre Hi Hm.
have [s2 [Hs2 Hm2]] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
have [s3 [Hs3 Hm3]] := advance _ _ _ _ _ _ _ _ _ Hm2 erefl erefl.
exists s3; split; last exact: Hm3.
by apply: star_trans Hs1 (star_trans _ _ _ _ _ Hs2 Hs3).
Qed.

(** The end of the code of an application to one argument [w] of the
    function [wa], given the run of the call. *)
Lemma app1_post V cont v s s1 R wa w cp :
  code_val wa = Some cp -> pops_ok cont R ->
  (forall extras ra e x rest, (extras <> [] -> is_fun v) ->
     exists V2 w' s3, wle V V2 /\
       star (entry wa wa ([w] ++ extras) (frame ra e x ++ rest) (r_store R)) s3 /\
       retrelW V2 extras v w' /\ done_retW V2 v w' extras ra e x rest s3) ->
  star s s1 ->
  matchk (if is_tailcall cont is Some k then Kappterm 1 (k + 1) :: discard_dead_code cont
          else Kshort_apply 1 :: cont)
    s1 (mkRegs (map SVal [w] ++ r_sp R) wa (r_env R) (r_extra R) (r_store R)) ->
  PostW V cont v s R.
Proof.
move=> Ewf Hnps Happ Hs1; case Etc: (is_tailcall cont) => [k|] Hm1.
- rw /PostW (is_tailcall_ret _ _ Etc) => extras ra e x rest Hfx [L [E1' [E2' E3']]].
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl ltac:(by apply/Nat.leb_le; lia).
  subst s1.
  have [V2 [w' [s3 [HV2 [Hs3 [Hvw Hd3]]]]]] := Happ extras ra e x rest Hfx.
  exists V2, w', s3; split => //; split => //.
  apply: (star_trans _ _ _ _ _ Hs1).
  apply: (star_step _ _ _ _ _ _ Hs3); last gsafe.
  have -> : entry wa wa ([w] ++ extras) (frame ra e x ++ rest) (r_store R) =
            mkState cp (map SVal [w] ++ map SVal extras ++ frame ra e x ++ rest) wa wa
                    (r_extra R + 0) (r_store R).
    by rw /entry Ewf map_app -app_assoc length_app E3' /=; congr mkState; lia.
  have Hp : pop_vals 1 (map SVal [w] ++ r_sp R) = Some ([w], r_sp R) by [].
  rw /at_pc /=; apply: SR_appterm Hd _ Hp _ _.
  + lia.
  + rw E1' (_ : k + 1 - 1 = k); first lia.
    rw drop_app; first lia.
    by rw -E2' skipn_all.
  + by rw Ewf.
- have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl
    ltac:(by apply/andP; split; apply/Nat.leb_le; lia).
  subst s1.
  set p := (q + isize (emit_instr (Kshort_apply 1)))%Z in Hd Hpl.
  have [V2 [w' [s3 [HV2 [Hs3 [Hvw [Es3 Hsi3]]]]]]] :=
    Happ [] (Cpos p) (r_env R) (r_extra R) (r_sp R) ltac:(done).
  move: (st_store s3) Es3 Hsi3 => σ3 Es3 Hsi3; subst s3.
  apply: (PostW_pre_regs V V2 _ _ _ (at_pc (Cpos p) (mkRegs (r_sp R) w' (r_env R) (r_extra R) σ3)) _
            (mkRegs (r_sp R) w' (r_env R) (r_extra R) σ3) HV2) => //.
    apply: (star_trans _ _ _ _ _ Hs1).
    apply: (star_step _ _ _ _ _ _ Hs3); last gsafe.
    rw /entry Ewf app_nil_r /at_pc.
    by apply: SR_apply_short Hd _ Ewf; exact: (pop_vals_map [w] _).
  by apply: finish; [at_code|exact: Hvw|exact: Hsi3|exact: Hnps].
Qed.

(** The end of the code of an application to the arguments [ws] (at most
    four, or a tail call) of the function [wa], given the run of the call. *)
Lemma appn_post V cont v s s1 R wa ws cp :
  code_val wa = Some cp -> pops_ok cont R -> ws <> [] ->
  (forall extras ra e x rest, (extras <> [] -> is_fun v) ->
     exists V2 w' s3, wle V V2 /\
       star (entry wa wa (ws ++ extras) (frame ra e x ++ rest) (r_store R)) s3 /\
       retrelW V2 extras v w' /\ done_retW V2 v w' extras ra e x rest s3) ->
  star s s1 ->
  (if is_tailcall cont is None then #|ws| <= 4 else True) ->
  matchk (if is_tailcall cont is Some k then Kappterm #|ws| (k + #|ws|) :: discard_dead_code cont
          else Kshort_apply #|ws| :: cont)
    s1 (mkRegs (map SVal ws ++ r_sp R) wa (r_env R) (r_extra R) (r_store R)) ->
  PostW V cont v s R.
Proof.
move=> Ewf Hnps Hne Happ Hs1; have Hn : 1 <= #|ws| by case: (ws) Hne => //= *; lia.
case Etc: (is_tailcall cont) => [k|] Hle Hm1.
- rw /PostW (is_tailcall_ret _ _ Etc) => extras ra e x rest Hfx [L [E1' [E2' E3']]].
  have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl ltac:(by apply/Nat.leb_le; lia).
  subst s1.
  have [V2 [w' [s3 [HV2 [Hs3 [Hvw Hd3]]]]]] := Happ extras ra e x rest Hfx.
  exists V2, w', s3; split => //; split => //.
  apply: (star_trans _ _ _ _ _ Hs1).
  apply: (star_step _ _ _ _ _ _ Hs3); last gsafe.
  case Ews: #|ws| Hn Hd => [|n'] Hn Hd; first lia.
  have -> : entry wa wa (ws ++ extras) (frame ra e x ++ rest) (r_store R) =
            mkState cp (map SVal ws ++ map SVal extras ++ frame ra e x ++ rest) wa wa
                    (r_extra R + n') (r_store R).
    by rw /entry Ewf map_app -app_assoc length_app E3' Ews; congr mkState; lia.
  have Hp : pop_vals (S n') (map SVal ws ++ r_sp R) = Some (ws, r_sp R) by rw -Ews pop_vals_map.
  rw /at_pc /=; apply: SR_appterm Hd _ Hp _ _.
  + lia.
  + rw E1' (_ : k + S n' - S n' = k); first lia.
    rw drop_app; first lia.
    by rw -E2' skipn_all.
  + by rw Ewf.
- have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl
    ltac:(by apply/andP; split; apply/Nat.leb_le; lia).
  subst s1.
  set p := (q + isize (emit_instr (Kshort_apply #|ws|)))%Z in Hd Hpl.
  have [V2 [w' [s3 [HV2 [Hs3 [Hvw [Es3 Hsi3]]]]]]] :=
    Happ [] (Cpos p) (r_env R) (r_extra R) (r_sp R) ltac:(done).
  move: (st_store s3) Es3 Hsi3 => σ3 Es3 Hsi3; subst s3.
  apply: (PostW_pre_regs V V2 _ _ _ (at_pc (Cpos p) (mkRegs (r_sp R) w' (r_env R) (r_extra R) σ3)) _
            (mkRegs (r_sp R) w' (r_env R) (r_extra R) σ3) HV2) => //.
    apply: (star_trans _ _ _ _ _ Hs1).
    apply: (star_step _ _ _ _ _ _ Hs3); last gsafe.
    rw /entry Ewf app_nil_r /at_pc.
    by apply: SR_apply_short Hd _ Ewf; exact: (pop_vals_map ws _).
  by apply: finish; [at_code|exact: Hvw|exact: Hsi3|exact: Hnps].
Qed.

(** The call of an accumulator on one argument. *)
Lemma app1_accu V a wa w va cp :
  wle W V -> vrelW V (L.Vaccu a []) wa -> vrelU V va w -> code_val wa = Some cp ->
  forall σ, store_invW V σ ->
  forall extras ra e x rest, (extras <> [] -> is_fun (L.Vaccu a [va])) ->
    exists V2 w' s3, wle V V2 /\
      star (entry wa wa ([w] ++ extras) (frame ra e x ++ rest) σ) s3 /\
      retrelW V2 extras (L.Vaccu a [va]) w' /\ done_retW V2 (L.Vaccu a [va]) w' extras ra e x rest s3.
Proof.
move=> HV Hva Hw Ewf σ Hsi extras ra e x rest Hfx.
have [s2 Hn2] := norm_entry (W:=V) _ _ wa ([w] ++ extras) ra e x rest σ Hva ltac:(done)
  ltac:(discriminate) Hsi.
have [V2 [w' [s3 [HV2 [Hs3 [Hvw Hd3]]]]]] :=
  sim_apply_accuU a [] [va] ltac:(discriminate) V HV wa [w] extras ra e x rest wa σ s2
    (or_introl Hva) (Forall2_cons _ _ Hw (Forall2_nil _)) Hfx Hsi Hn2.
exists V2, w', s3; split => //; split => //.
exact: star_trans (norm_gstar (W:=V) _ _ _ _ _ _ _ Hva Hn2) Hs3.
Qed.

(** An open sort: its atom applied to the current instance (the code of
    [Lsort] in [Bound] mode, an application of the sort constant to the
    instance). *)
Lemma sim_sort_inst ρ s0 ι :
  L.cur_inst ρ = Some ι -> Universes.closedu_sort 0 s0 = false ->
  P_evalA ρ (Lsort s0) (L.Vaccu (L.Asort s0) [L.Vuinst ι]).
Proof.
move=> Ei Hs0 V HV md r sz cont code st st' FV t0 s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
destruct md as [|nu]; first by move: Hmd; rw /= Ei.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /= Hs0 /comp_app /=.
set wa := value_of_const ge (Const_sort s0).
have Hva : vrelW V (L.Vaccu (L.Asort s0) []) wa by apply: vr_accu; [exact: ar_sort|constructor].
have [cp Ewf] := vrel_code_val (W:=V) _ _ Hva ltac:(done).
have Happ := app1_accu V _ wa (inst_val ι) (L.Vuinst ι) cp HV Hva (or_intror (ex_intro _ ι (conj erefl erefl))) Ewf _ Hsi.
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
have Hpre_run : forall K st2 code2 st3,
    comp_args (compile_sort_instance r) [tt] sz (Kpush :: Kconst (Const_sort s0) :: K) st2
      = (code2, st3) -> fv_ok st2 -> is_prefix (rev (fv_rev (cs_fv st3))) FV -> matchk code2 s R ->
    exists s1, star s s1 /\
      matchk K s1 (mkRegs (map SVal [inst_val ι] ++ r_sp R) wa (r_env R) (r_extra R) (r_store R)).
{ move=> K st2 code2 st3 Ea Hok2 Hpre3 Hm2.
  rw comp_args_loop /= /compile_sort_instance Nat.add_0_r Nat.sub_0_r in Ea.
  apply bind_inv in Ea as [c1 [st4 [Ea Eb]]]; case: Eb => Ec1 Est; subst code2 st4.
  apply bind_inv in Ea as [[] [st5 [Ea1 Ea]]].
  apply bind_inv in Ea as [ki [st6 [Ea2 Ea]]]; case: Ea => Ec Est6; subst c1 st6.
  have [_ Hok5] := mono_set_max_stack_size _ _ _ _ Ea1 Hok2.
  have [ι' [Ei' Hx]] := pos_instance_run _ _ _ _ _ _ _ _ Henv.2.2.2.2 Hok5 Ea2 Hpre3.
  rw Ei in Ei'; case: Ei' => Eι; subst ι'.
  have [s1 [Hs1 Hm1]] := advance _ _ _ _ _ _ _ _ _ Hm2 (pos_instance_grows _ _ _ _ _ Ea2) Hx.
  have [s2 [Hs2 Hm2']] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
  have [s3 [Hs3 Hm3]] := advance _ _ _ _ _ _ _ _ _ Hm2' erefl
    (erefl : sexec1 (Kconst (Const_sort s0)) _ = Some (set_accu _ wa)).
  exists s3; split; last exact: Hm3.
  by apply: star_trans Hs1 (star_trans _ _ _ _ _ Hs2 Hs3). }
case Etc: (is_tailcall cont) => [k|] Hc.
all: apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; move: Ec; rw /compile_structured_constant => Ec;
  apply bind_inv in Ec as [[] [st2' [Ec1 Ec2]]]; case: Ec2 => Ecf Est; subst cf st2;
  have [_ Hok2] := mono_set_max_stack_size _ _ _ _ Ec1 Hok1;
  have [s1 [Hs1 Hm1]] := Hpre_run _ _ _ _ Ea Hok2 Hpre Hm;
  apply: (app1_post V cont _ s s1 R wa (inst_val ι) cp Ewf Hnps Happ Hs1); by rw Etc.
Qed.

(** An inductive type applied to a universe instance: as [sim_sort_inst]
    and [sim_const_inst] ([comp_app] of [Const_ind ind] to
    [compile_instance u], [app1_post]). *)
Lemma sim_ind_inst ρ ind u u' :
  u <> [] -> L.inst_eval (L.cur_inst ρ) u = Some u' ->
  P_evalA ρ (Lind ind u) (L.Vaccu (L.Aind ind) [L.Vuinst u']).
Proof.
move=> Hu Hi V HV md r sz cont code st st' FV t0 s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
have Hcl : isB md \/ u <> [] by destruct md; [right|left].
case: u Hu Hi Hwf Hc Hcl => [//|l u] _ Hi Hwf Hc Hcl.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /comp_app /=.
set wa := value_of_const ge (Const_ind ind).
have Hva : vrelW V (L.Vaccu (L.Aind ind) []) wa by apply: vr_accu; [exact: ar_ind|constructor].
have [cp Ewf] := vrel_code_val (W:=V) _ _ Hva ltac:(done).
have Happ := app1_accu V _ wa (inst_val u') (L.Vuinst u') cp HV Hva
  (or_intror (ex_intro _ u' (conj erefl erefl))) Ewf _ Hsi.
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
have Hpre_run : forall K st2 code2 st3,
    comp_args (compile_instance (gmode md) r) [l :: u] sz (Kpush :: Kconst (Const_ind ind) :: K) st2
      = (code2, st3) -> fv_ok st2 -> is_prefix (rev (fv_rev (cs_fv st3))) FV -> matchk code2 s R ->
    exists s1, star s s1 /\
      matchk K s1 (mkRegs (map SVal [inst_val u'] ++ r_sp R) wa (r_env R) (r_extra R) (r_store R)).
{ move=> K st2 code2 st3 Ea Hok2 Hpre3 Hm2.
  rw comp_args_loop /= Nat.add_0_r Nat.sub_0_r in Ea.
  apply bind_inv in Ea as [c1 [st4 [Ea Eb]]]; case: Eb => Ec1 Est; subst code2 st4.
  have [s1 [Hs1 Hm1]] :=
    compile_instance_run _ _ _ _ _ _ _ _ _ _ _ _ _ Hmd Hcl Henv.2.2.2.2 Hok2 Ea Hpre3 Hi Hm2.
  have [s2 [Hs2 Hm2']] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
  have [s3 [Hs3 Hm3]] := advance _ _ _ _ _ _ _ _ _ Hm2' erefl
    (erefl : sexec1 (Kconst (Const_ind ind)) _ = Some (set_accu _ wa)).
  exists s3; split; last exact: Hm3.
  by apply: star_trans Hs1 (star_trans _ _ _ _ _ Hs2 Hs3). }
case Etc: (is_tailcall cont) => [k|] Hc.
all: apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; move: Ec; rw /compile_structured_constant => Ec;
  apply bind_inv in Ec as [[] [st2' [Ec1 Ec2]]]; case: Ec2 => Ecf Est; subst cf st2;
  have [_ Hok2] := mono_set_max_stack_size _ _ _ _ Ec1 Hok1;
  have [s1 [Hs1 Hm1]] := Hpre_run _ _ _ _ Ea Hok2 Hpre Hm;
  apply: (app1_post V cont _ s s1 R wa (inst_val u') cp Ewf Hnps Happ Hs1); by rw Etc.
Qed.

Lemma inst_eval_length ι u u' : L.inst_eval ι u = Some u' -> #|u'| = #|u|.
Proof.
case: ι => [ι|[<-] //] /=; elim: u u' => [|l u IH] u' /=; first by case=> <-.
case: L.subst_level => // l'; case E: map_option_out => [lr|] //= [<-] /=.
by rw (IH _ E).
Qed.

(** A constant applied to a universe instance ([compile_constant] with no
    argument). *)
Lemma sim_const_inst ρ kn u mask b u' v :
  const_slots -> u <> [] -> G kn = Some (BCdefined_poly #|u| mask b) ->
  L.inst_eval (L.cur_inst ρ) u = Some u' ->
  eval_ok [L.Vuinst u'] (poly_inst_body b) v ->
  P_evalA [L.Vuinst u'] (poly_inst_body b) v -> P_evalA ρ (Lconst kn u) v.
Proof.
move=> Hcs Hu Hg Hi Hev IH V HV md r sz cont code st st' FV t0 s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
have Hcl : isB md \/ u <> [] by destruct md; [right|left].
have Hpos : 0 < #|u| by case: (u) Hu => [|? ?] /=; [done|lia].
have Hb := UB _ _ _ _ Hg; have [lbl [Ewa Hpc]] := (Hcs kn).2.2 _ _ _ Hg Hpos.
have Hmd' : mode_ok (Bound #|u|) [L.Vuinst u'] by exists u'; rw (inst_eval_length _ _ _ Hi).
case: u Hu Hi Hwf Hc Hg Hpos Hb Hpc Hmd' Hcl => [//|l u] _ Hi Hwf Hc Hg Hpos Hb Hpc Hmd' Hcl.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /compile_constant => Hc.
apply bind_inv in Hc as [[] [st2 [E2 Hc]]].
have [_ Hok2] := mono_set_max_stack_size _ _ _ _ E2 Hok1.
move: Hc; rw /comp_app /=.
set wa := ge_const_val ge kn.
have Ewf : code_val wa = Some (Cpos (lpos lbl)) by rw /wa Ewa.
have Hwu : pargs_rel (vrelW V) (Bound (S #|u|)) [] [L.Vuinst u'] [inst_val u'].
  by right; split => //; split => //; exists u', [], []; split => //; split => //; constructor.
have Happ : forall extras ra e x rest, (extras <> [] -> is_fun v) ->
    exists V2 w' s3, wle V V2 /\
      star (entry wa wa ([inst_val u'] ++ extras) (frame ra e x ++ rest) (r_store R)) s3 /\
      retrelW V2 extras v w' /\ done_retW V2 v w' extras ra e x rest s3.
{ move=> extras ra e x rest Hfx.
  have -> : entry wa wa ([inst_val u'] ++ extras) (frame ra e x ++ rest) (r_store R) =
            at_fun (lpos lbl) wa ([inst_val u'] ++ extras) (frame ra e x ++ rest) wa (r_store R).
    by rw /entry Ewf.
  move: IH Hev Hpc; rw /poly_inst_body; case: (decompose_Llam b) => [[|id ids] body] /= IH Hev Hpc.
  - apply: (call_poly_body (W:=V) _ 0 body lbl wa [L.Vuinst u'] [inst_val u'] extras ra e x rest wa v
              (r_store R) (IH V HV) Hpc Hmd' Hwu erefl Hfx Hsi).
  - inversion Hev; subst.
    have Hvr : vrelW V (L.Vclos [L.Vuinst u'] #|id :: ids| body)
        (Vclos (Cpos (lpos lbl - 1)) closure_info (wa :: [inst_val u'])).
    { rw /wa Ewa.
      apply: (vr_partial (Bound (S #|u|)) [] (S #|ids|) body [L.Vuinst u'] lbl [] [] [inst_val u']).
      all: first [ by right; exists (S #|u|), (S #|ids|); split => //; split => //=; lia
                 | match goal with |- is_true (wf_lamM _ ?n _) =>
                     have -> : n = S (S #|ids|) by simpl; lia end; exact: poly_wf Hpc
                 | by []
                 | by move=> [|q] j
                 | exact: (univ_fv_nil [] [])
                 | exact: Hmd' | exact: Hwu | done | lia ]. }
    have [w' [s' [Hs' [Hvw Hd]]]] := poly_partial_ret (W:=V) _ _ _ _ wa [L.Vuinst u'] [inst_val u'] extras
      ra e x rest wa _ (r_store R) Hpc Hwu ltac:(done) ltac:(simpl; lia) Hvr Hsi.
    by exists V, w', s'; split; first exact: wle_refl. }
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
case Etc: (is_tailcall cont) => [k|] Hc.
all: apply bind_inv in Hc as [cf [st3 [Ec Ea]]]; case: Ec => Ecf Est; subst cf st3;
  have [s1 [Hs1 Hm1]] := const_inst_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmd Hcl Henv.2.2.2.2 Hok2 Ea Hpre Hi Hm;
  apply: (app1_post V cont _ s s1 R wa (inst_val u') _ Ewf Hnps Happ Hs1); by rw Etc.
Qed.

Lemma args_loop_shift2 {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i l k0 st :
  args_loop comp base (S (S i)) l k0 st = args_loop comp (base - 1) (S i) l k0 st.
Proof.
elim: l i k0 st => [|a l IH] i k0 st //=.
rw (_ : base - S (S i) = base - 1 - S i); first lia.
by rw /bind; case: (comp a _ _ _) => c' st'; rw IH.
Qed.

Lemma args_loop_shift {A} (comp : A -> nat -> bytecodes -> M bytecodes) base l k0 st :
  args_loop comp base 1 l k0 st =
  args_loop comp (base - 1) 0 l (if l is [] then k0 else Kpush :: k0) st.
Proof.
case: l => [|a l] //=; rw (_ : base - 1 = base - 1 - 0); first lia.
rw !Nat.sub_0_r /bind; case: (comp a (base - 1) (Kpush :: k0) st) => c' st'.
exact: args_loop_shift2.
Qed.

Lemma args_loop_map {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i l k0 st :
  args_loop (fun a sz cont => a sz cont) base i (map (fun a sz cont => comp a sz cont) l) k0 st =
  args_loop comp base i l k0 st.
Proof.
elim: l i k0 st => [|a l IH] i k0 st //=.
by rw /bind; case: (comp a _ _ _) => c' st'; rw IH.
Qed.

Lemma const_code_split md r u args sz0 K st code st' :
  args <> [] ->
  comp_args (fun a sz cont => a sz cont)
    (compile_instance (gmode md) r u :: map (fun a sz cont => compile_lam (gmode md) r a sz cont) args)
    sz0 K st = (code, st') ->
  exists ci st2, compile_instance (gmode md) r u (sz0 + #|args|) K st = (ci, st2) /\
    args_loop (compile_lam (gmode md) r) (sz0 + (#|args| - 1)) 0 args (Kpush :: ci) st2 = (code, st').
Proof.
move=> Hne; rw comp_args_loop /= length_map Nat.sub_0_r Nat.sub_0_r => Ea.
apply bind_inv in Ea as [ci [st2 [Ec Ea]]].
exists ci, st2; split; first exact: Ec.
move: Ea; rw args_loop_shift args_loop_map.
have -> : sz0 + #|args| - 1 = sz0 + (#|args| - 1) by case: (args) Hne => //= *; lia.
by case: (args) Hne.
Qed.

(** Evaluating the arguments, then the instance, then the constant, of
    [compile_constant] with arguments. *)
Lemma const_args_prefix V md ρ args vs r d kn u u' K ci st1 st2 code st3 FV tt s R :
  P_argsA ρ args vs -> wle W V -> eval_args_ok ρ args vs ->
  mode_ok md ρ -> isB md \/ u <> [] ->
  forallb (wf_lamM md #|ρ|) args -> args <> [] ->
  compile_instance (gmode md) r u (d + #|args|) (Kpush :: Kgetglobal kn :: K) st1 = (ci, st2) ->
  args_loop (compile_lam (gmode md) r) (d + (#|args| - 1)) 0 args (Kpush :: ci) st2 = (code, st3) ->
  fv_ok st1 -> is_prefix (rev (fv_rev (cs_fv st3))) FV -> Funs (cs_funs st3) ->
  cenv_ok r d tt -> matchk code s R -> env_relW V ρ r d FV R -> store_invW V (r_store R) ->
  L.inst_eval (L.cur_inst ρ) u = Some u' ->
  exists V' ws s' σ', wle V V' /\ star s s' /\ Forall2 (vrelW V') vs ws /\
    #|ws| = #|args| /\ store_invW V' σ' /\
    matchk K s' (mkRegs (map SVal (inst_val u' :: ws) ++ r_sp R) (ge_const_val ge kn) (r_env R)
                  (r_extra R) σ').
Proof.
move=> IHargs HV Hargs Hmd Hcl Hwa Hne Ec Ea Hok1 Hpre Hfuns Hcenv Hm Henv Hsi Hi.
have [Hle2 Hok2] := mono_compile_instance _ _ _ _ _ _ _ _ Ec Hok1.
have [Hle3 _] := mono_args_loop (compile_lam (gmode md) r) _ 0 args _
  (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ Ea Hok2.
have Hlen := eval_args_ok_length _ _ _ Hargs.
have Hn : 1 <= #|args| by case: (args) Hne => //= *; lia.
have Ed : d + (#|args| - 1) - (0 + #|args| - 1) = d by lia.
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf1 [Hsi1 Hm1]]]]]]]] := IHargs V HV md r _ 0 _ code st2 st3 FV tt s R
  Hmd Hwa Hne Ea Hok2 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl isT.
rw /= in Hm1.
have [s2 [Hs2 Hm2]] := advance _ _ _ _ _ _ _ _ _ Hm1 erefl erefl.
have Hlw : #|args| = #|map SVal (w :: ws)| by rw length_map Hlen (Forall2_length Hf1).
have Henv1 := env_relW_mono _ _ _ _ _ _ _ HV1 Henv.
set R2 := set_sp _ _ in Hm2.
have Henv2 : env_relW V1 ρ r (d + #|args|) FV R2.
  by rw Hlw; apply: (env_rel_push (W:=V1) _ _ _ _ R R2 (map SVal (w :: ws)) _ Hcenv erefl erefl (le_n _) Henv1).
have [s3 [Hs3 Hm3]] := compile_instance_run _ _ _ _ _ _ _ _ _ _ _ _ _ Hmd Hcl Henv2.2.2.2.2 Hok1 Ec
  (prefix_le _ _ _ Hle3 Hpre) Hi Hm2.
have [s4 [Hs4 Hm4]] := advance _ _ _ _ _ _ _ _ _ Hm3 erefl erefl.
have [s5 [Hs5 Hm5]] := advance _ _ _ _ _ _ _ _ _ Hm4 erefl erefl.
exists V1, (w :: ws), s5, (st_store s1); split => //; split.
  by apply: star_trans Hs1 (star_trans _ _ _ _ _ Hs2 (star_trans _ _ _ _ _ Hs3 (star_trans _ _ _ _ _ Hs4 Hs5))).
split => //; split; first by rw Hlw length_map.
by split => //; exact: Hm5.
Qed.

(** An application of a constant to a universe instance and arguments
    ([compile_constant]): one APPLY of the constant to the instance and the
    arguments. *)
Lemma sim_app_const ρ f args vf vs v kn u :
  const_slots -> const_head f = Some (kn, u) ->
  eval_args_ok ρ args vs -> P_argsA ρ args vs -> eval_ok ρ f vf -> P_evalA ρ f vf ->
  P_headA ρ f vf -> apply_ok vf vs v -> P_applyA vf vs v ->
  P_evalA ρ (Lapp f args) v.
Proof.
move=> Hcs Eh Hargs IHargs Hf IHf Hh Happ IHapp V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok
  Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
have [Ef Hu] := const_head_some _ _ _ Eh; subst f.
move: Hwf => /andP [/andP [/Nat.ltb_lt Hn Hwf] Hwa].
have Hne : args <> [] by move=> E; rw E /= in Hn; lia.
have Hlen := eval_args_ok_length _ _ _ Hargs.
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
have Hcl : isB md \/ u <> [] by destruct md; [right|left].
have Hvsne : vs <> [] by move=> E; subst vs; apply: Hne; apply/length_zero_iff_nil.
(* the call of the constant on the instance and the arguments *)
have [u' [wa [cp [Ewa [Ewf [Hi Hcall]]]]]] : exists u' wa cp, ge_const_val ge kn = wa /\
    code_val wa = Some cp /\ L.inst_eval (L.cur_inst ρ) u = Some u' /\
    forall V', wle W V' -> forall ws, Forall2 (vrelW V') vs ws -> forall σ, store_invW V' σ ->
    forall extras ra e x rest, (extras <> [] -> is_fun v) ->
    exists V2 w' s3, wle V' V2 /\
      star (entry wa wa ((inst_val u' :: ws) ++ extras) (frame ra e x ++ rest) σ) s3 /\
      retrelW V2 extras v w' /\ done_retW V2 v w' extras ra e x rest s3.
{ inversion Hf; subst; try done.
  - (* polymorphic *)
    have Hpos : 0 < #|u| by case: (u) Hu => [|? ?] /=; [done|lia].
    match goal with Hg : G kn = Some (BCdefined_poly _ ?mask ?b), Hi : L.inst_eval _ _ = Some ?u1 |- _ =>
      have Hb := UB _ _ _ _ Hg; have [lbl [Ewa' Hpc]] := (Hcs kn).2.2 _ _ _ Hg Hpos;
      have [Hev IHb] := Hh kn u mask b u1 erefl Hu Hg Hi;
      exists u1, (Vclos (Cpos (lpos lbl)) closure_info []), (Cpos (lpos lbl)); split => //; split => //;
      split => //;
      have Hmd' : mode_ok (Bound #|u|) [L.Vuinst u1] by exists u1; rw (inst_eval_length _ _ _ Hi)
    end.
    move=> V' HV' ws Hf' σ Hsi' extras ra e x rest Hfx.
    exact: (poly_call V' _ _ lbl _ vf vs ws v HV' Hpc Hmd' Hf' Hvsne Hev IHb Happ IHapp σ Hsi' extras
              ra e x rest Hfx).
  - (* accumulator *)
    match goal with Hg : G kn = Some BCconstant, Hi : L.inst_eval _ _ = Some ?u1 |- _ =>
      exists u1, (ge_const_val ge kn); have Hva : forall V', vrelW V' (L.Vaccu (L.Aconst kn) []) (ge_const_val ge kn)
        by move=> V'; rw ((Hcs kn).2.1 Hg); apply: vr_accu; [exact: ar_const|constructor]
    end.
    have [cp Ewf] := vrel_code_val (W:=W) _ _ (Hva W) ltac:(done).
    exists cp; split => //; split => //; split => //.
    inversion Happ; subst.
    move=> V' HV' ws Hf' σ Hsi' extras ra e x rest Hfx.
    exact: (appn_accu V' (L.Aconst kn) _ (L.Vuinst _ :: vs) (inst_val _ :: ws) cp HV' (Hva V')
              (Forall2_cons _ _ (or_intror (ex_intro _ _ (conj erefl erefl))) (Forall2_vrelU _ _ _ Hf'))
              ltac:(done) Ewf σ Hsi' extras ra e x rest Hfx). }
have Hc' : compile_lam (gmode md) r (Lapp (Lconst kn u) args) sz cont st =
    (set_max_stack_size sz ;;; compile_constant (gmode md) r kn u
       (map (fun a sz cont => compile_lam (gmode md) r a sz cont) args) sz cont) st.
  by case: (u) Hu.
rw Hc' in Hc.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /compile_constant => Hc.
apply bind_inv in Hc as [[] [st1' [E1' Hc]]].
have [_ Hok1'] := mono_set_max_stack_size _ _ _ _ E1' Hok1.
move: Hc; rw /comp_app /= length_map.
case Etc: (is_tailcall cont) => [k|] Hc.
- (* tail call: APPTERM *)
  apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; case: Ec => Ecf Est; subst cf st2.
  have [ci [st2 [Eci Ea']]] := const_code_split md r u args sz _ st1' code st' Hne Ea.
  have [V1 [ws [s1 [σ1 [HV1 [Hs1 [Hf1 [Hlw [Hsi1 Hm1]]]]]]]]] :=
    const_args_prefix V md ρ args vs r sz kn u u' _ ci st1' st2 code st' FV tt s R
      IHargs HV Hargs Hmd Hcl Hwa Hne Eci Ea' Hok1' Hpre Hfuns Hcenv Hm Henv Hsi Hi.
  set R1 := mkRegs (r_sp R) (r_accu R) (r_env R) (r_extra R) σ1.
  apply: (PostW_pre_regs V V1 _ _ s s R R1 HV1 (star_refl _ _ _)) => //.
  apply: (appn_post V1 cont v s s1 R1 wa (inst_val u' :: ws) cp Ewf Hnps ltac:(done)
            (Hcall V1 (wle_trans _ _ _ HV HV1) ws Hf1 σ1 Hsi1) Hs1); first by rw Etc.
  by rw Etc /= Hlw -Ewa; exact: Hm1.
- move: Hc; case: ifP => Hle4 Hc.
  + (* short application: APPLY1..4 *)
    move/Nat.leb_le: Hle4 => Hle4.
    apply bind_inv in Hc as [cf [st2 [Ec Ea]]]; case: Ec => Ecf Est; subst cf st2.
    have [ci [st2 [Eci Ea']]] := const_code_split md r u args sz _ st1' code st' Hne Ea.
    have [V1 [ws [s1 [σ1 [HV1 [Hs1 [Hf1 [Hlw [Hsi1 Hm1]]]]]]]]] :=
      const_args_prefix V md ρ args vs r sz kn u u' _ ci st1' st2 code st' FV tt s R
        IHargs HV Hargs Hmd Hcl Hwa Hne Eci Ea' Hok1' Hpre Hfuns Hcenv Hm Henv Hsi Hi.
    set R1 := mkRegs (r_sp R) (r_accu R) (r_env R) (r_extra R) σ1.
    apply: (PostW_pre_regs V V1 _ _ s s R R1 HV1 (star_refl _ _ _)) => //.
    apply: (appn_post V1 cont v s s1 R1 wa (inst_val u' :: ws) cp Ewf Hnps ltac:(done)
              (Hcall V1 (wle_trans _ _ _ HV HV1) ws Hf1 σ1 Hsi1) Hs1); first by rw Etc /= Hlw; lia.
    by rw Etc /= Hlw -Ewa; exact: Hm1.
  + (* long application: PUSH_RETADDR ... APPLY *)
    apply bind_inv in Hc as [[lbl cont1] [st2 [El Hc]]]; cbv beta iota zeta in Hc.
    apply bind_inv in Hc as [cf [st3 [Ec Hc]]]; case: Ec => Ecf Est; subst cf st3.
    apply bind_inv in Hc as [ca [st4 [Ea Hc]]]; move: Hc => [Ecode Est]; subst code st4.
    have [_ Hok2] := mono_label_code _ _ _ _ El Hok1'.
    have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm erefl erefl erefl.
    subst s.
    set p := (q + isize (emit_instr (Kpush_retaddr lbl)))%Z in Hd Hpl.
    set R' := mkRegs (frame (Cpos (lpos lbl)) (r_env R) (r_extra R) ++ r_sp R) (r_accu R)
                     (r_env R) 0 (r_store R).
    have Hcenv' : cenv_ok r (sz + 3) 0.
      by apply: cenv_ok_le (cenv_ok_push _ _ _ 3 Hcenv); lia.
    have Henv' : env_relW V ρ r (sz + 3) FV R'.
      exact: (env_rel_push (W:=V) _ _ _ _ R R' (frame (Cpos (lpos lbl)) (r_env R) (r_extra R)) _ Hcenv
               erefl erefl (Nat.le_0_l _) Henv).
    have [ci [st5 [Eci Ea']]] := const_code_split md r u args (sz + 3) _ st2 ca st' Hne Ea.
    have [V1 [ws [s1 [σ1 [HV1 [Hs1 [Hf1 [Hlw [Hsi1 Hm1]]]]]]]]] :=
      const_args_prefix V md ρ args vs r (sz + 3) kn u u' _ ci st2 st5 ca st' FV 0 _ R'
        IHargs HV Hargs Hmd Hcl Hwa Hne Eci Ea' Hok2 Hpre Hfuns Hcenv' (code_at _ _ R' Hpl ltac:(pend))
        Henv' Hsi Hi.
    rw Ewa in Hm1.
    have [q1 [Eq1 [Hd1 Hpl1]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl erefl.
    subst s1.
    have [V2 [w [s3 [HV2 [Hs3 [Hvw [Es3 Hsi3]]]]]]] :=
      Hcall V1 (wle_trans _ _ _ HV HV1) ws Hf1 σ1 Hsi1 [] (Cpos (lpos lbl)) (r_env R) (r_extra R)
        (r_sp R) ltac:(done).
    move: (st_store s3) Es3 Hsi3 => σ3 Es3 Hsi3; subst s3.
    apply: (PostW_pre_regs V V2 _ _ _
              (at_pc (Cpos (lpos lbl)) (mkRegs (r_sp R) w (r_env R) (r_extra R) σ3)) _
              (mkRegs (r_sp R) w (r_env R) (r_extra R) σ3) (wle_trans _ _ _ HV1 HV2)) => //.
      apply: star_step; [by apply: SR_push_retaddr Hd| |gsafe].
      apply: (star_trans _ _ _ _ _ Hs1).
      apply: (star_step _ _ _ _ _ _ Hs3); last gsafe.
      rw /entry Ewf app_nil_r /at_pc /= ?Nat.sub_0_r Hlw.
      exact: SR_apply Hd1 Ewf.
    apply: finish; [|exact: Hvw|exact: Hsi3|exact: Hnps].
    apply: matchk_at.
    move: Hpl1; case: (label_code_sfx _ _ _ _ _ El) => [->|[-> [c' Ec']]].
    * by rw emit_code_step /= => -[<-].
    * move=> Hp; have := Hp; rw {1}Ec' emit_code_step /= => -[El' _].
      by rw El'.
    * by have := (npops_sp _ _ _ _ _ _ Henv Hnp).2; rw /rpend /=; lia.
Qed.

Lemma sim_app_gen ρ f args vf vs v :
  const_slots -> eval_args_ok ρ args vs -> P_argsA ρ args vs -> eval_ok ρ f vf -> P_evalA ρ f vf ->
  P_headA ρ f vf -> apply_ok vf vs v -> P_applyA vf vs v ->
  P_evalA ρ (Lapp f args) v.
Proof.
move=> Hcs Ha IHa Hf IHf Hh Hp IHp; case Eh: (const_head f) => [[kn u]|].
- exact: sim_app_const Hcs Eh Ha IHa Hf IHf Hh Hp IHp.
- exact: sim_app Eh Ha IHa IHf Hp IHp.
Qed.


Lemma sim_const_accu_inst ρ kn u u' :
  const_slots -> u <> [] -> G kn = Some BCconstant -> L.inst_eval (L.cur_inst ρ) u = Some u' ->
  P_evalA ρ (Lconst kn u) (L.Vaccu (L.Aconst kn) [L.Vuinst u']).
Proof.
move=> Hcs Hu Hg Hi V HV md r sz cont code st st' FV t0 s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
have Hcl : isB md \/ u <> [] by destruct md; [right|left].
case: u Hu Hi Hwf Hc Hcl => [//|l u] _ Hi Hwf Hc Hcl.
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
move: Hc; rw /compile_constant => Hc.
apply bind_inv in Hc as [[] [st2 [E2 Hc]]].
have [_ Hok2] := mono_set_max_stack_size _ _ _ _ E2 Hok1.
move: Hc; rw /comp_app /=.
set wa := ge_const_val ge kn.
have Hva : vrelW V (L.Vaccu (L.Aconst kn) []) wa.
  by rw /wa ((Hcs kn).2.1 Hg); apply: vr_accu; [exact: ar_const|constructor].
have [cp Ewf] := vrel_code_val (W:=V) _ _ Hva ltac:(done).
have Happ := app1_accu V _ wa (inst_val u') (L.Vuinst u') cp HV Hva (or_intror (ex_intro _ u' (conj erefl erefl))) Ewf _ Hsi.
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
case Etc: (is_tailcall cont) => [k|] Hc.
all: apply bind_inv in Hc as [cf [st3 [Ec Ea]]]; case: Ec => Ecf Est; subst cf st3;
  have [s1 [Hs1 Hm1]] := const_inst_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmd Hcl Henv.2.2.2.2 Hok2 Ea Hpre Hi Hm;
  apply: (app1_post V cont _ s s1 R wa (inst_val u') cp Ewf Hnps Happ Hs1); by rw Etc.
Qed.

Lemma sim_ind ρ ind : P_evalA ρ (Lind ind []) (L.Vaccu (L.Aind ind) []).
Proof.
move=> W' HW md r sz cont code st st' FV tt s R Hmd Hwf /= Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
apply bind_inv in Hc as [[] [st1 [_ Hc]]].
rw /compile_structured_constant in Hc.
apply bind_inv in Hc as [[] [st2 [_ Hc]]].
move: Hc => [Ec _]; subst code.
have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm erefl
  (erefl : sexec1 (Kconst (Const_ind ind)) R = Some (set_accu R (value_of_const ge (Const_ind ind)))).
apply: (finish_step _ _ _ _ _ _ _ Hs Hm' _ Hinv (npops_sp _ _ _ _ _ _ Henv Hnp)).
by apply: vr_accu; [exact: ar_ind|constructor].
Qed.

(** ** Global constants

    GETGLOBAL (PUSHGETGLOBAL after a push) loads the global data slot of
    the constant, which holds its value by the linking hypothesis
    [const_slots]: for a defined constant, the value of its body, which
    is the value of [Lconst kn] by determinism of [eval_ok]. *)

Lemma sim_getglobal ρ kn v :
  vrelW W v (ge_const_val ge kn) -> P_evalA ρ (Lconst kn []) v.
Proof.
move=> Hvw W' HW md r sz cont code st st' FV tt s R Hmd Hwf /= Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
apply bind_inv in Hc as [[] [st1 [_ Hc]]].
move: Hc => [Ec _]; subst code.
have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm erefl
  (erefl : sexec1 (Kgetglobal kn) R = Some (set_accu R (ge_const_val ge kn))).
apply: (finish_step _ _ _ _ _ _ _ Hs Hm' _ Hinv (npops_sp _ _ _ _ _ _ Henv Hnp)).
exact: vrelW_mono HW Hvw.
Qed.

Lemma sim_const ρ kn m b v :
  const_slots -> G kn = Some (BCdefined m b) -> eval_ok [] b v -> P_evalA ρ (Lconst kn []) v.
Proof.
move=> Hcs Hg Hb; have [v' [Hv' Hvw]] := (Hcs kn).1 _ _ Hg.
have E := (eval_ok_det G).1 _ _ _ Hb _ Hv'; subst v'.
exact: sim_getglobal.
Qed.

Lemma sim_const_accu ρ kn :
  const_slots -> G kn = Some BCconstant -> P_evalA ρ (Lconst kn []) (L.Vaccu (L.Aconst kn) []).
Proof.
move=> Hcs Hg; apply: sim_getglobal; rw ((Hcs kn).2.1 Hg).
by apply: vr_accu; [exact: ar_const|constructor].
Qed.

(** ** Projections *)

Lemma vrel_accu_inv W0 a args w :
  vrelW W0 (L.Vaccu a args) w -> ~ slot sl (L.Vaccu a args) ->
  exists wa ws, arelW W0 a wa /\ Forall2 (vrelU W0) args ws /\ w = accu_of wa ws.
Proof.
move=> Hvw Hns.
inversion Hvw as [| | | |? ? ? ? Har0 Hf0| | | |n0 ? ? ? ? ? Hs _ _| | | |]; subst; first by do 2 eexists; eauto.
by case: Hns; exists n0.
Qed.

(** The code of [Lproj p c]: the code of [c], then PROJ [proj_arg p]
    ([Kproj], a window of its own). *)
Lemma proj_entry {md} W0 ρ p cx w0 r sz cont code st st' FV tt s R :
  P_evalW W0 ρ cx w0 ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lproj p cx) -> compile_lam (gmode md) r (Lproj p cx) sz cont st = (code, st') -> fv_ok st ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
  cenv_ok r sz tt -> matchk code s R -> env_relW W0 ρ r sz FV R -> store_invW W0 (r_store R) ->
  exists W0' w q σ', wle W0 W0' /\
    star s (at_pc (Cpos q) (set_store (set_accu R w) σ')) /\ vrelW W0' w0 w /\
    store_invW W0' σ' /\
    decode c (Cpos q) = Some (Iproj (proj_arg p), (q + isize (emit_instr (Kproj (proj_arg p))))%Z) /\
    placed (q + isize (emit_instr (Kproj (proj_arg p)))) (emit_code cont).
Proof.
move=> IHc Hmd /= /andP [_ Hwf] Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv.
move: Hc => /= Hc; apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have Hrd : ret_drop (Kproj (proj_arg p) :: cont) = None by [].
have Hpsw : ~~ pop_head (Kproj (proj_arg p) :: cont) by [].
have := IHc md r sz (Kproj (proj_arg p) :: cont) code st1 st' FV tt s R Hmd Hwf Hc Hok1 Hpre Hfuns Hcenv Hm
  Henv Hinv (npops0 _ _ Hpsw) (tail_ret_none _ _ Hrd).
rw /PostW Hrd (PostN_nopop _ _ _ _ Hpsw) => -[W0' [w [s1 [HW [Hs1 [Hvw [Hinv1 Hm1]]]]]]].
have [q [Eq [Hd Hpl]]] := matchk_dec _ _ _ _ _ Hm1 erefl erefl erefl.
by exists W0', w, q, (st_store s1); rw -Eq.
Qed.

(** From the PROJ instruction, with the value of the projected term in
    [accu]: a constructor, an accumulator. *)
Lemma proj_block_at W0 W1 cont s R w σ1 q n tag vs v :
  wle W0 W1 -> star s (at_pc (Cpos q) (set_store (set_accu R w) σ1)) ->
  vrelW W1 (L.Vblock tag vs) w -> store_invW W1 σ1 ->
  decode c (Cpos q) = Some (Iproj n, (q + isize (emit_instr (Kproj n)))%Z) ->
  placed (q + isize (emit_instr (Kproj n))) (emit_code cont) ->
  tag < last_non_constant_constructor_tag -> nth_error vs n = Some v ->
  pops_ok cont R -> PostW W0 cont v s R.
Proof.
move=> HW1 Hs1 Hvw Hinv1 Hd Hpl Ht Hn Hnp.
have [ws [Ew [_ Hf]]] := vrel_block_inv _ _ _ Hvw; subst w.
move: Hs1; rw /block_val (_ : (tag <? last_non_constant_constructor_tag) = true);
  first exact/Nat.ltb_lt.
move=> Hs1.
have [wv [Hwv Hvwv]] := Forall2_nth_error_Some _ _ Hf Hn.
rw /last_non_constant_constructor_tag in Ht.
have Hna : is_accu (Vblock (Z.of_nat tag) ws) = false.
  by rw /is_accu /= /closure_tag; apply/Z.eqb_neq; lia.
apply: (finish_stepW W0 W1 _ _ _
          (at_pc (Cpos (q + isize (emit_instr (Kproj n)))) (set_store (set_accu R wv) σ1))
          R wv σ1 HW1 _ (code_at _ _ (set_store (set_accu R wv) σ1) Hpl ltac:(pend)) Hvwv Hinv1 Hnp).
apply: (star_trans _ _ _ _ _ Hs1); apply: star_one.
+ by apply: SR_proj Hd Hna _; rw /=.
+ eapply gdyn_at; [exact: Hd| |pend].
  rw /dyn_instr /=; split; first by rw Hna.
  split => //; split; first by move=> t' [<-]; lia.
  exact: co_args_code_block.
Qed.

Lemma proj_accu_at W0 W1 cont s R w σ1 q n a args :
  (Z.of_nat n < 2 ^ 31)%Z ->
  wle W0 W1 -> star s (at_pc (Cpos q) (set_store (set_accu R w) σ1)) ->
  vrelW W1 (L.Vaccu a args) w -> ~ slot sl (L.Vaccu a args) -> store_invW W1 σ1 ->
  decode c (Cpos q) = Some (Iproj n, (q + isize (emit_instr (Kproj n)))%Z) ->
  placed (q + isize (emit_instr (Kproj n))) (emit_code cont) ->
  pops_ok cont R ->
  PostW W0 cont (L.Vaccu (L.Aproj n (L.Vaccu a args)) []) s R.
Proof.
move=> Hn31 HW1 Hs1 Hvw Hns Hinv1 Hd Hpl Hnp.
have [wa [ws [Har [Hf Ew]]]] := vrel_accu_inv _ _ _ _ Hvw Hns.
subst w.
have [t [Htag [Ht6 Ht7]]] : exists t, tag_of wa = Some t /\ t <> atom_cofix_tag /\
    t <> atom_cofixevaluated_tag.
  by case: Har => *; eexists; split; first [reflexivity|
    cbv [atom_cofix_tag atom_cofixevaluated_tag atom_id_tag atom_switch_tag atom_type_tag
         atom_inductive_tag atom_fix_tag atom_proj_tag proj_atom]; split; lia].
set wp := accu_of (proj_atom n (accu_of wa ws)) [].
apply: (finish_stepW W0 W1 _ _ _
          (at_pc (Cpos (q + isize (emit_instr (Kproj n)))) (set_store (set_accu R wp) σ1))
          R wp σ1 HW1 _ (code_at _ _ (set_store (set_accu R wp) σ1) Hpl ltac:(pend)) _ Hinv1 Hnp).
- apply: (star_trans _ _ _ _ _ Hs1); apply: star_one.
  + rw /at_pc /wp /=; apply: (SR_proj_accu _ _ _ _ _ _ _ _ _ wa t); by eauto.
  + eapply gdyn_at; [exact: Hd| |pend].
    rw /dyn_instr /=; split; first by move=> _ atom [<-]; exact: arel_atom_ok Har.
    split => //; split; first by move=> t' [<-]; rw /closure_tag; lia.
    have Hnco : tag_of wa <> Some atom_cofix_tag by exact: arel_atom_nocofix Har.
    by move=> atom args0 /= [<-] /Hnco.
- by apply: vr_accu; [exact: (ar_proj _ _ _ Hn31 Hvw)|constructor].
Qed.

(** A PROJ instruction is a forcing point: it calls the body of an
    unevaluated cofixpoint with itself as return address, and is run
    again on the result of an evaluated one. *)
Lemma proj_force_point q n p :
  decode c (Cpos q) = Some (Iproj n, p) -> (p - 2 = q)%Z -> force_point (Cpos q).
Proof.
move=> Hd Ep [sp ac en ex σ] l cl HpR /= Ea Hcl; subst ac; split.
- move=> f cp Hat Hcv Hco; apply: star_one.
  + rw /at_pc /= -{2}Ep.
    apply: (SR_proj_cofix _ _ _ _ _ _ _ _ _ (cell_atom cl) f cp (cell_args cl) _ Hd) => //.
    * by rw /= Hcl.
    * by rw Hat.
    * by rw Hat.
    * by rw /= Hcl.
  + eapply gdyn_at; [exact: Hd| |pend].
    rw /dyn_instr /=; split.
      by rw Hcl Hat => _ atom [<-]; split => //; split => // t0 [<-];
        rw /atom_cofix_tag /atom_cofixevaluated_tag; lia.
    split => //; split; first by move=> t' [<-]; rw /closure_tag; lia.
    by move=> atom args /=; rw Hcl => _ _ [<-]; exact: Hco.
- move=> f r Hat; apply: star_one.
  + rw /at_pc /= -{2}Ep.
    apply: (SR_proj_cofixeval _ _ _ _ _ _ _ _ _ (cell_atom cl) r _ Hd) => //.
    * by rw /= Hcl.
    * by rw Hat.
    * by rw Hat.
  + eapply gdyn_at; [exact: Hd| |pend].
    rw /dyn_instr /=; split.
      by rw Hcl Hat => _ atom [<-]; split => //; split => // t0 [<-];
        rw /atom_cofix_tag /atom_cofixevaluated_tag; lia.
    split => //; split; first by move=> t' [<-]; rw /closure_tag; lia.
    move=> atom args /=; rw Hcl Hat => -[<-] /= E; exfalso.
    by rw /atom_cofix_tag /atom_cofixevaluated_tag in E; congruence.
Qed.

Lemma sim_proj ρ p cx tag vs v :
  P_evalA ρ cx (L.Vblock tag vs) -> tag < last_non_constant_constructor_tag ->
  nth_error vs (proj_arg p) = Some v ->
  P_evalA ρ (Lproj p cx) v.
Proof.
move=> IHc Ht Hn W' HW md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
have [W1 [w [q [σ1 [HW1 [Hs1 [Hvw [Hinv1 [Hd Hpl]]]]]]]]] :=
  proj_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IHc W' HW) Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv.
exact: (proj_block_at _ _ _ _ _ _ _ _ _ _ _ _ HW1 Hs1 Hvw Hinv1 Hd Hpl Ht Hn
          (npops_sp _ _ _ _ _ _ Henv Hnp)).
Qed.

Lemma sim_proj_accu ρ p cx a args :
  P_evalA ρ cx (L.Vaccu a args) -> ~ slot sl (L.Vaccu a args) ->
  P_evalA ρ (Lproj p cx) (L.Vaccu (L.Aproj (proj_arg p) (L.Vaccu a args)) []).
Proof.
move=> IHc Hns W' HW md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
have [W1 [w [q [σ1 [HW1 [Hs1 [Hvw [Hinv1 [Hd Hpl]]]]]]]]] :=
  proj_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IHc W' HW) Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv.
have Hn31 : (Z.of_nat (proj_arg p) < 2 ^ 31)%Z by move: Hwf => /= /andP [/Z.ltb_lt].
exact: (proj_accu_at _ _ _ _ _ _ _ _ _ _ _ Hn31 HW1 Hs1 Hvw Hns Hinv1 Hd Hpl
          (npops_sp _ _ _ _ _ _ Henv Hnp)).
Qed.

(** ** Local definitions *)

Lemma cenv_ok_local r sz tt : cenv_ok r sz tt -> cenv_ok (push_local sz r) (S sz) 0.
Proof.
move=> [Hl Hc]; split; first by rw /= Hl.
move=> [|i] pos /=; first by move=> [<-]; lia.
by move/Hc; lia.
Qed.

(** The value of the definition pushed on the stack is the new variable. *)
Lemma env_rel_local W0 ρ r sz FV R R' tt v w :
  cenv_ok r sz tt -> env_relW W0 ρ r sz FV R -> vrelW W0 v w ->
  r_sp R' = SVal w :: r_sp R -> r_env R' = r_env R -> r_extra R' = r_extra R ->
  env_relW W0 (v :: ρ) (push_local sz r) (S sz) FV R'.
Proof.
move=> [_ Hc] [Hsz [Hst [Hrec [Hfv Hu]]]] Hvw E1 E2 E3.
have Hu' : univ_relW (v :: ρ) (push_local sz r) (S sz) FV R'.
  by rw -Nat.add_1_r; apply: (univ_relW_push _ [v] r _ _ _ R R' [SVal w]) => //; rw E1.
move: Hu'; rw /env_relW /rec_relW E1 E2 E3 => Hu'.
split; first by rw /=; lia.
split.
- move=> [|i] /= Hi.
  + by exists (S sz), v, w; rw Nat.sub_diag.
  + have [pos [v0 [w0 [Hp [Hv [Hw Hvw0]]]]]] := Hst i ltac:(lia).
    have Hpos := Hc _ _ Hp.
    exists pos, v0, w0; do 2 (split => //); split => //.
    case: pos Hp Hw Hpos => [|p] Hp Hw Hpos; first lia.
    by rw (_ : sz - p = S (sz - S p)); first lia.
- split; [|split].
  + move=> j Hj; have [v0 [w0 [Hv [Hvw0 Hp]]]] := Hrec j Hj.
    by exists v0, w0.
  + move=> q j Hq; have [Hj [v0 [w0 [Hv [Hw Hvw0]]]]] := Hfv q j Hq.
    split => //; exists v0, w0; split => //.
    have -> : nb_stack (push_local sz r) + #|pos_rec (push_local sz r)| + j - 1 =
              S (nb_stack r + #|pos_rec r| + j - 1) by rw /=; lia.
    exact: Hv.
  + exact: Hu'.
Qed.

(** The pops [add_pop] merges into the continuation of a let body. *)
Lemma PostN_add_pop W0 n cont v s R L :
  ret_drop cont = None -> 1 <= n -> #|L| = n -> pops_ok cont R ->
  PostNW W0 (add_pop n cont) v s (mkRegs (L ++ r_sp R) (r_accu R) (r_env R) (r_extra R) (r_store R)) ->
  PostNW W0 cont v s R.
Proof.
have Hfin : forall cont n R L, #|L| = n ->
    PostNW W0 (Kpop n :: cont) v s
      (mkRegs (L ++ r_sp R) (r_accu R) (r_env R) (r_extra R) (r_store R)) ->
    PostNW W0 cont v s R.
  move=> cont0 n0 R0 L0 HL /= [sp [Hd H]].
  have Esp : sp = r_sp R0.
    by move: Hd; rw (drop_app n0 L0 (r_sp R0) ltac:(lia)) -HL skipn_all => -[<-].
  by subst sp; rw (regs_eta R0); exact: H.
elim: cont n R L => [|i cs IH] n R L Hk Hn HL Hnp.
  by rw (add_pop_nopop n [] Hn isT Hk); exact: Hfin HL.
case Hpi: (pop_head (i :: cs)); last first.
  by rw (add_pop_nopop _ _ Hn (negbT Hpi) Hk); exact: Hfin HL.
case: i Hpi Hk Hnp => // m _; rw /pops_ok /= => Hk Hnp H.
have Hk' : ret_drop cs = None by case: (ret_drop cs) Hk.
exists (skipn m (r_sp R)); split; first by apply: drop_skipn; lia.
apply: (IH (n + m) (set_sp R (skipn m (r_sp R))) (L ++ firstn m (r_sp R))) => //.
- lia.
- by rw length_app firstn_length_le; lia.
- by rw /pops_ok /= length_skipn; lia.
- by rw /= -app_assoc firstn_skipn.
Qed.

(** From the post-condition of the body of a let to the one of the let. *)
Lemma Post_add_pop1 W0 cont v s R w :
  pops_ok cont R ->
  PostW W0 (add_pop 1 cont) v s (mkRegs (SVal w :: r_sp R) (r_accu R) (r_env R) (r_extra R) (r_store R)) ->
  PostW W0 cont v s R.
Proof.
move=> Hn; rw /PostW ret_drop_add_pop; case Hk: (ret_drop cont) => [k|] /=.
- move=> H extras ra e x rest Hf [L [E1 [E2 E3]]].
  apply: (H extras ra e x rest Hf).
  by exists (SVal w :: L); rw /= E1; split => //; split => //=; lia.
- exact: (PostN_add_pop W0 1 cont v s R [SVal w] Hk (le_n 1) erefl Hn).
Qed.

Lemma sim_let ρ na d b vd v :
  eval_ok ρ d vd -> P_evalA ρ d vd -> eval_ok (vd :: ρ) b v -> P_evalA (vd :: ρ) b v ->
  P_evalA ρ (Llet na d b) v.
Proof.
move=> _ IHd _ IHb W' HW md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv
  Hnp Htr.
move: Hwf => /= /andP [Hwd Hwb].
apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
apply bind_inv in Hc as [cb [st2 [E2 E3]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
have [Le2 Hok2] := compile_lam_mono _ _ _ _ _ _ _ _ E2 Hok1.
have [Le3 _] := compile_lam_mono _ _ _ _ _ _ _ _ E3 Hok2.
(* the definition *)
have := IHd W' HW md r sz (Kpush :: cb) code st2 st' FV tt s R Hmd Hwd E3 Hok2 Hpre Hfuns Hcenv Hm Henv
  Hinv ltac:(exact: npops0) (tail_ret_none (Kpush :: cb) sz erefl).
rw /PostW /= => -[W1 [w [s1 [HW1 [Hs1 [Hvw [Hinv1 Hm1]]]]]]].
(* its value is pushed (possibly in the same window as the end of the code
   of [d] and the start of the body) *)
have [s2 [Hs2 Hm2]] := advance ge c gd lpos _ _ _ _ _ Hm1 erefl erefl.
set R2 := mkRegs (SVal w :: r_sp R) w (r_env R) (r_extra R) (st_store s1).
have Hm2' : matchk cb s2 R2 := Hm2.
have Henv2 : env_relW W1 (vd :: ρ) (push_local sz r) (S sz) FV R2 :=
  env_rel_local W1 _ _ _ _ R R2 _ _ _ Hcenv (env_relW_mono _ _ _ _ _ _ _ HW1 Henv) Hvw erefl erefl erefl.
have Hnp2 : npops (add_pop 1 cont) <= S sz by have := npops_add_pop 1 cont; lia.
have Htr2 : forall k, tail_ret (add_pop 1 cont) = Some k -> k = S sz.
  move=> k; rw tail_ret_add_pop; case E: (tail_ret cont) => [k'|] //= [<-].
  by rw (Htr _ E).
have HP := IHb W1 (wle_trans _ _ _ HW HW1) md (push_local sz r) (S sz) (add_pop 1 cont) cb st1 st2 FV 0
  s2 R2 (mode_ok_rev _ _ [vd] _ _ (Forall2_cons _ _ Hvw (Forall2_nil _)) Hmd) Hwb E2 Hok1 (prefix_le _ _ _ Le3 Hpre) (funs_le _ _ Le3 Hfuns) (cenv_ok_local _ _ _ Hcenv)
  Hm2' Henv2 Hinv1 Hnp2 Htr2.
apply: (PostW_pre W' W1 _ _ _ s2 R w (st_store s1) HW1 (star_trans _ _ _ _ _ Hs1 Hs2)).
exact: (Post_add_pop1 W1 _ _ _ (set_store (set_accu R w) (st_store s1)) w
          (npops_sp _ _ _ _ _ _ Henv Hnp) HP).
Qed.

(** A pre-built constant: the block [Emit.value_of_sconst] builds is
    related to the value of the constant. *)
Lemma vrel_sconst W0 sc : wf_sconst sc -> vrelW W0 (L.value_of_sconst sc) (value_of_sconst sc).
Proof.
elim/sconst_ind_all: sc => [t Ht|t args IH|i _] /=; last exact: vr_int.
  exact: vr_int.
move=> /andP [/andP [/andP [_ /is_immed_nest_bound Ht] /Nat.ltb_lt Hn] Hargs].
apply: vr_block => //; first by move=> /map_eq_nil E; move: Hn; rw E /=; lia.
clear Hn; elim: args IH Hargs => [|a args IHa] IH /= Hargs; first by constructor.
move: IH Hargs => /Forall_cons_iff [Ha IH] /andP [Hwa Hargs].
by constructor; [exact: Ha|exact: IHa].
Qed.

Lemma sim_val ρ sc : P_evalA ρ (Lval sc) (L.value_of_sconst sc).
Proof.
move=> W' HW md r sz cont code st st' FV tt s R Hmd Hwf /= Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
apply bind_inv in Hc as [[] [st1 [_ Hc]]].
rw /compile_structured_constant in Hc.
apply bind_inv in Hc as [[] [st2 [_ Hc]]].
move: Hc => [Ec _]; subst code.
have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm erefl
  (erefl : sexec1 (Kconst (Const_val sc)) R = Some (set_accu R (value_of_const ge (Const_val sc)))).
apply: (finish_step _ _ _ _ _ _ _ Hs Hm' _ Hinv (npops_sp _ _ _ _ _ _ Henv Hnp)).
exact: vrel_sconst.
Qed.

(** A block of fixpoints: the free variables of the block (the shared
    table of its types and bodies), then CLOSUREREC. *)
Lemma sim_fix ρ init defs : P_evalA ρ (Lfix init defs) (L.Vfix ρ defs init []).
Proof.
move=> W' HW md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
have [lts [lbs [FVf [s2 [Hlt [Hlb [Hsize [Hscope [_ [Hok2 [_ [Le2 [Hc2 Hdefs]]]]]]]]]]]]] :=
  compile_lam_fix_spec (gmode md) #|ρ| r init defs sz cont st code st' (gmode_global md) Hwf Hok Hc.
have Hfuns2 := funs_le _ _ Le2 Hfuns.
have Hfc_of : (exists q, fetch c q = Some (Z.of_nat #|lbs|)) ->
    fix_code md defs lbs (map Cpos (map lpos lts)) (rev (fv_rev FVf)).
{ move=> Hword. split; first done.
  split.
    split; last by rw -Hlb.
    move=> q j Hq.
    have Hin : In (FVrel j) (fv_rev FVf) by apply/in_rev; rw -rev_eq; exact: nth_error_In Hq.
    by move: Hscope => /Forall_forall /(_ _ Hin) /=; lia.
  split.
  - move=> j d Hd.
    have [_ [ids [b [l [st1 [body [st2 [Eb [Hl [Ok1 [_ [_ [Ec [[new Enew] [[fs Efs] Hin]]]]]]]]]]]]]]] :=
      Hdefs j d Hd.
    exists ids, b, l, st1, body, st2, (cs_max st2); do 4 (split => //).
    split; first by exists (rev new); rw Enew !rev_eq List.rev_app_distr.
    split; last exact: Funs_In Hfuns2 Hin.
    by move: Hfuns2; rw Efs; exact: Funs_app_r.
  - move=> j d Hd.
    have [[l [st1 [tcode [st2 [Hl [Ok1 [_ [_ [Ec [[new Enew] [[fs Efs] Hin]]]]]]]]]]] _] := Hdefs j d Hd.
    exists l, st1, tcode, st2, (cs_max st2).
    split; first by rw !nth_error_map Hl.
    split; first done.
    split; last split; first split.
    + by exists (rev new); rw Enew !rev_eq List.rev_app_distr.
    + by move: Hfuns2; rw Efs; exact: Funs_app_r.
    + done.
    + have [q Hq] := Funs_In Hfuns2 Hin.
      by have [-> ?] := placed_lbl _ _ _ Hq. }
have Hinit : init < #|map lpos lbs| by rw length_map Hlb; exact: wf_fix_init Hwf.
have Hlts : #|lts| = #|lbs| by rw Hlt Hlb.
have Hword : forall q k, placed q (emit_instr (Kclosurerec (size FVf) init lts lbs) ++ k) ->
    exists q, fetch c q = Some (Z.of_nat #|lbs|).
  move=> q k; cbn [emit_instr app placed Zn] => -[_ [H1 _]]. by exists (q + 1)%Z.
case Efv: (fv_rev FVf) Hc2 Hscope Hsize Hfc_of => [|d0 l0] Hc2 Hscope Hsize Hfc_of.
- move: Hc2 => [Ec Es]; subst code st'.
  have [q [Eq Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm erefl.
  have Hfc := Hfc_of (Hword _ _ Hpl).
  have [Hd Hpl'] := decode_closurerec ge c gd lpos _ _ _ _ _ _ Hlts Hpl.
  subst s; set w := fixv lbs [] (map Cpos (map lpos lts)) init.
  apply: (finish_step W' _ _ _ (at_pc (Cpos (q + isize (emit_instr
             (Kclosurerec (size FVf) init lts lbs)))) (set_accu R w)) R w _
             (code_at _ _ (set_accu R w) Hpl' ltac:(pend))
             _ Hinv (npops_sp _ _ _ _ _ _ Henv Hnp)).
    apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hsize => Hd.
    exact: (SR_closurerec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hinit erefl).
  apply: (vr_fix _ _ _ _ _ _ _ _ Hfc Hmd Hwf _ (univ_fv_nil _ _)) => q0 j.
  by rw rev_eq /= nth_error_nil.
- have Hj : Forall (fun d => match d with FVrel j => 1 <= j | FVuniv => True end) (d0 :: l0).
    apply/Forall_forall => -[j|] Hin; move: Hscope => /Forall_forall /(_ _ Hin) //=; lia.
  have [ws [wl [s' [Hs [Hf Hm']]]]] := compile_fv_run _ _ _ _ _ _ _ _ _ _ _ _ Hc2
    ltac:(discriminate) Hj Hok2 Hpre Hcenv Henv Hm.
  have [q [Eq Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm' erefl.
  have Hfc := Hfc_of (Hword _ _ Hpl).
  have [Hd Hpl'] := decode_closurerec ge c gd lpos _ _ _ _ _ _ Hlts Hpl.
  subst s'.
  have Hlen : size FVf = #|wl :: List.rev ws|.
    by rw Hsize (Forall2_length Hf) length_app /= List.length_rev; lia.
  set w := fixv lbs (wl :: List.rev ws) (map Cpos (map lpos lts)) init.
  apply: (finish_step W' _ _ _ (at_pc (Cpos (q + isize (emit_instr
             (Kclosurerec (size FVf) init lts lbs)))) (set_accu R w)) R w _
             (code_at _ _ (set_accu R w) Hpl' ltac:(pend))
             _ Hinv (npops_sp _ _ _ _ _ _ Henv Hnp)).
    apply: (star_trans _ _ _ _ _ Hs); apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hlen => Hd.
    exact: (SR_closurerec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hinit (pop_vals_map (wl :: List.rev ws) _)).
  apply: (vr_fix _ _ _ _ _ _ _ _ Hfc Hmd Hwf _ (univ_fv_run _ _ _ _ Hf)) => q0 j.
  rw rev_eq => Hq.
  have Hf' := Forall2_rev _ _ _ _ _ Hf.
  rw List.rev_app_distr in Hf'.
  have [w0 [Hw0 [v [Hv Hvw]]]] := Forall2_nth_error_Some _ _ Hf' Hq.
  by exists v, w0.
Qed.

(** ** The simulation *)

(** The simulation, for evaluations that inspect no slot ([eval_sl sl];
    [sim] below for [eval_ok] without slots). *)
(** *** Cofixpoints *)

(** *** Cofixpoint accumulators and their cells *)

Lemma vrel_cofix_inv W0 ρ defs i args w :
  vrelW W0 (L.Vcofix ρ defs i args) w ->
  exists l, w = Vref l /\ nth_error W0 l = Some (L.Vcofix ρ defs i args).
Proof. by inversion 1; subst; eexists. Qed.

(** The cell of a cofixpoint accumulator ([cell_okW], opened), with the
    block it belongs to ([cofix_block]). *)
Lemma cell_cofix_block W0 σ l ρ defs i args :
  store_invW W0 σ -> nth_error W0 l = Some (L.Vcofix ρ defs i args) ->
  exists md cl lbls FVT fvs tcs l0 lb,
    nth_error σ l = Some cl /\ Forall2 (vrelW W0) args (cell_args cl) /\
    cofix_code md defs lbls tcs FVT /\ mode_ok md ρ /\ wf_lamM md #|ρ| (Lcofix i defs) /\
    fv_relW W0 ρ fvs FVT /\ univ_fv ρ FVT fvs /\
    (forall j, j < #|defs| -> nth_error W0 (l0 + j) = Some (L.Vcofix ρ defs j [])) /\
    nth_error lbls i = Some lb /\
    (cell_atom cl = Vblock atom_cofix_tag [cofix_clos #|defs| l0 fvs tcs lb] \/
     exists r w,
       cell_atom cl = Vblock atom_cofixevaluated_tag [cofix_clos #|defs| l0 fvs tcs lb; w] /\
       cofix_unfold (L.Vcofix ρ defs i args) r /\ vrelW W0 r w) /\
    cofix_block σ #|defs| l0 fvs tcs lbls.
Proof.
move=> Hinv Hl; have [cl [Hcl Hok]] := store_invW_nth _ _ _ _ Hinv Hl.
case: Hok => [Hok|[E _]]; last by move: E; rw /self_mark.
move: Hok => [md [ρ' [defs' [i' [args' [lbls [FVT [fvs [tcs [l0 [lb [[<- <- <- <-] H]]]]]]]]]]]].
by exists md, cl, lbls, FVT, fvs, tcs, l0, lb; split.
Qed.

(** The cell of a cofixpoint accumulator ([cell_okW], opened). *)
Lemma cell_cofix W0 σ l ρ defs i args :
  store_invW W0 σ -> nth_error W0 l = Some (L.Vcofix ρ defs i args) ->
  exists md cl lbls FVT fvs tcs l0 lb,
    nth_error σ l = Some cl /\ Forall2 (vrelW W0) args (cell_args cl) /\
    cofix_code md defs lbls tcs FVT /\ mode_ok md ρ /\ wf_lamM md #|ρ| (Lcofix i defs) /\
    fv_relW W0 ρ fvs FVT /\ univ_fv ρ FVT fvs /\
    (forall j, j < #|defs| -> nth_error W0 (l0 + j) = Some (L.Vcofix ρ defs j [])) /\
    nth_error lbls i = Some lb /\
    (cell_atom cl = Vblock atom_cofix_tag [cofix_clos #|defs| l0 fvs tcs lb] \/
     exists r w,
       cell_atom cl = Vblock atom_cofixevaluated_tag [cofix_clos #|defs| l0 fvs tcs lb; w] /\
       cofix_unfold (L.Vcofix ρ defs i args) r /\ vrelW W0 r w).
Proof.
move=> Hinv Hl.
have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [H1 [H2 [H3 [H4 [H5 [H6 [H7 [H8 [H9 [H10 _]]]]]]]]]]]]]]]]]] :=
  cell_cofix_block _ _ _ _ _ _ _ Hinv Hl.
by exists md, cl, lbls, FVT, fvs, tcs, l0, lb.
Qed.

(** The value an evaluated cell memoises is the value of the body, by
    determinism of evaluation. *)
Lemma cofix_unfold_det ρ defs i args ty bd ids b v r :
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  #|args| = #|ids| -> eval_sl sl (List.rev args ++ L.cofix_env ρ defs) b v ->
  cofix_unfold (L.Vcofix ρ defs i args) r -> r = v.
Proof.
move=> Hd Hb Hl Hv [ρ' [defs' [i' [args' [ty' [bd' [ids' [b' [[<- <- <- <-] [Hd' [Hb' [_ Hr]]]]]]]]]]]].
rw Hd in Hd'; case: Hd' => ? ?; subst ty' bd'.
rw Hb in Hb'; case: Hb' => ? ?; subst ids' b'.
rw -Hl firstn_all in Hr.
exact: (eval_ok_det G).1 _ _ _ Hr _ ((eval_sl_ok G sl).1 _ _ _ Hv).
Qed.

(** The environment of the body of a cofixpoint, entered on the forced
    accumulator [Vref l] and its arguments, with the closure of the body
    as environment: the arguments on the stack, the accumulators of the
    block then the free variables in the closure. *)
Lemma cofix_body_env {md} W0 ρ defs args lbls tcs FVT fvs l0 lb wargs l stk x σ :
  cofix_code md defs lbls tcs FVT -> fv_relW W0 ρ fvs FVT -> univ_fv ρ FVT fvs ->
  (forall j, j < #|defs| -> nth_error W0 (l0 + j) = Some (L.Vcofix ρ defs j [])) ->
  Forall2 (vrelW W0) args wargs -> x <= #|stk| + off ->
  env_relW W0 (List.rev args ++ L.cofix_env ρ defs) (comp_env_cofix #|defs| #|args|) (#|args| + 1)
    FVT (mkRegs (SVal (Vref l) :: map SVal wargs ++ stk) (Vref l)
           (cofix_clos #|defs| l0 fvs tcs lb) x σ).
Proof.
move=> [_ [Hsc _]] HFV Huf Hcyc Hf Hx.
have Hlw := Forall2_length Hf.
split; first by rw /= length_app length_map; lia.
split; [|split; [|split]].
- move=> k Hk; rw /= in Hk.
  have [v0 Hv0] : exists v0, nth_error args (#|args| - 1 - k) = Some v0.
    case E: (nth_error args (#|args| - 1 - k)) => [v0|]; first by exists v0.
    by move/nth_error_None: E; lia.
  have [w0 [Hw0 Hvw]] := Forall2_nth_error_Some _ _ Hf Hv0.
  exists (S k), v0, w0; split.
    by rw /= nth_add_param; case: Nat.ltb_spec => H; [rw Nat.add_0_r|lia].
  split.
    have Hk' : k < #|List.rev args| by rw List.length_rev.
    rw (nth_error_app1 _ _ Hk') List.nth_error_rev; case: Nat.ltb_spec => H; last lia.
    by rw (_ : #|args| - S k = #|args| - 1 - k); first lia.
  split => //.
  rw (_ : #|args| + 1 - S k = S (#|args| - 1 - k)); first lia.
  have Hk2 : #|args| - 1 - k < #|map SVal wargs| by rw length_map; lia.
  have -> : forall X Y n, nth_val (X :: Y) (S n) = nth_val Y n by [].
  by rw /nth_val (nth_error_app1 _ _ Hk2) nth_error_map Hw0.
- move=> j; rw /= length_map length_seq => Hj.
  exists (L.Vcofix ρ defs (#|defs| - 1 - j) []), (Vref (l0 + (#|defs| - 1 - j))); split.
    rw nth_error_app2 List.length_rev; first lia.
    rw (_ : #|args| + j - #|args| = j); first lia.
    by rw /L.cofix_env nth_error_app1 ?L.length_cofix_vals // L.cofix_vals_nth.
  split; first by apply: vr_cofix; apply: Hcyc; lia.
  right; rw /= length_map length_seq; split; first by rw nth_error_map_seq.
  split => //.
  by rw nth_error_app1 ?length_map ?length_seq ?nth_error_map_seq //; lia.
- move=> q j Hq; split; first exact: Hsc Hq.
  have Hj := Hsc _ _ Hq.
  have [v0 [w0 [H1 [H2 H3]]]] := HFV q j Hq.
  exists v0, w0; split.
    rw /= length_map length_seq nth_error_app2 List.length_rev; first lia.
    rw /L.cofix_env nth_error_app2 L.length_cofix_vals; first lia.
    by rw -H1; congr (nth_error _ _); lia.
  split => //.
  rw /= nth_error_app2 length_map length_seq; first lia.
  rw (_ : #|defs| + q - #|defs| = q); first lia.
  by rw nth_error_app1 //; exact: nth_error_Some_length H2.
- split => // q Hq; have [ι [Ei H2]] := Huf q Hq.
  exists ι; split; first exact: cur_inst_app_some (cur_inst_app_some _ _ _ Ei).
  rw /= nth_error_app2 length_map length_seq; first lia.
  rw (_ : #|defs| + q - #|defs| = q); first lia.
  by rw nth_error_app1 //; exact: nth_error_Some_length H2.
Qed.

(** ACCUMULATE on an accumulator with the words [fs]. *)
Lemma accumulate_norm a wf fs args ra e x rest σ v σ' :
  code_val wf = Some Caccumulate -> closure_words σ wf = Some (Caccumulate, closure_info, fs) ->
  args <> [] -> alloc_accu σ Caccumulate closure_info (fs ++ args) = (v, σ') ->
  norm (entry a wf args (frame ra e x ++ rest) σ) (mkState ra rest v e x σ').
Proof.
move=> Hcv Hcw Hne Ea; rw /norm /entry Hcv /=.
apply: SR_accumulate Ea.
+ done.
+ exact: Hcw.
+ by rw (_ : S (#|args| - 1) = #|args|) ?pop_vals_map //; case: (args) Hne => //= *; lia.
+ exact: pop_frame_frame.
Qed.

(** The cell of an unevaluated cofixpoint with more arguments. *)
Lemma cofix_cell_apply W0 σ ρ defs i args vs cl f ws :
  cofix_cellW W0 σ (L.Vcofix ρ defs i args) cl -> cell_atom cl = Vblock atom_cofix_tag [f] ->
  Forall2 (vrelW W0) vs ws ->
  cofix_cellW W0 σ (L.Vcofix ρ defs i (args ++ vs)) (mkCell (cell_atom cl) (cell_args cl ++ ws)).
Proof.
move=> [md [ρ' [defs' [i' [args' [lbls [FVT [fvs [tcs [l0 [lb
  [[<- <- <- <-] [Hfa [Hcc [Hmo [Hwf [HFV [Huf [Hcyc [Hlb [Hat Hbl]]]]]]]]]]]]]]]]]]]]] Ha Hf.
exists md, ρ, defs, i, (args ++ vs), lbls, FVT, fvs, tcs, l0, lb; split => //.
split; first exact: Forall2_app.
do 6 (split => //); split => //; split => //; left.
by case: Hat => [//|[r [w [E _]]]]; rw E in Ha.
Qed.

(** *** The code of a block of cofixpoints *)

(** The loops of the cofixpoint case of [compile_lam], as
    [fix_type_loop_spec] and [fix_body_loop_spec]. *)
Lemma cofix_type_loop_spec {md} n ndef defs st lts st' :
  cofix_type_loop (gmode md) ndef defs st = (lts, st') -> fv_ok st ->
  (forall d, In d defs -> wf_lamM md n d.1) ->
  #|lts| = #|defs| /\ st_le st st' /\ fv_ok st' /\
  forall j d, nth_error defs j = Some d ->
    exists l st1 tcode st2,
      nth_error lts j = Some l /\ fv_ok st1 /\ st_le st st1 /\ st_le st2 st' /\
      compile_lam (gmode md) (comp_env_cofix_type ndef) d.1 0 [Kstop] st1 = (tcode, st2) /\
      In (Klabel l :: ensure_stack_capacity (cs_max st2) tcode) (cs_funs st').
Proof.
elim: defs st lts st' => [|[ty bd] defs IH] st lts st' /=.
  move=> [<- <-] Hok _; split => //; split; first exact: st_le_refl.
  by split => // -[|j] d.
move=> E Hok Hwf.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [tcode [sb [Eb E]]].
apply bind_inv in E as [mx [sc [Ec E]]].
apply bind_inv in E as [[l fc] [sd [Ed E]]].
apply bind_inv in E as [[] [se [Ee E]]].
apply bind_inv in E as [lbls [sf [Ef E]]]; move: E => [= <- <-].
have [Le_a Hok_a] := mono_set_max _ _ _ _ Ea Hok.
have [Le_b Hok_b] := compile_lam_mono _ _ _ _ _ _ _ _ Eb Hok_a.
move: Ec => [= Emx Esc]; subst mx sc.
have [Le_d Hok_d] := mono_label_code _ _ _ _ Ed Hok_b.
have [Le_e Hok_e] := mono_push_fun _ _ _ _ Ee Hok_d.
have Fe : cs_funs se = fc :: cs_funs sd by move: Ee => [= <-].
have [Hlen [Le_f [Hok_f Hall]]] := IH _ _ _ Ef Hok_e (fun d Hd => Hwf d (or_intror Hd)).
have Hfc : fc = Klabel l :: ensure_stack_capacity (cs_max sb) tcode.
  apply: label_code_entry Ed.
  exact: compile_lam_head _ _ (comp_env_cofix_type ndef) _ _ _ _ _ _ erefl
    (Hwf _ (or_introl erefl)) Eb.
split; first by rw /= Hlen.
split; first by apply: st_le_trans Le_a (st_le_trans _ _ _ Le_b
  (st_le_trans _ _ _ Le_d (st_le_trans _ _ _ Le_e Le_f))).
split => // -[|j] d /= Hj.
- move: Hj => [<-]; exists l, sa, tcode, sb.
  split; first done. split; first exact: Hok_a. split; first exact: Le_a.
  split; first exact: st_le_trans Le_d (st_le_trans _ _ _ Le_e Le_f).
  split; first exact: Eb.
  by apply: st_le_funs Le_f _; rw Fe -Hfc; left.
- have [l1 [st1 [tc [st2 [Hl [Hok1 [Le1 [Le2 [Ec1 Hin]]]]]]]]] := Hall _ _ Hj.
  exists l1, st1, tc, st2; split; first exact: Hl. split; first exact: Hok1.
  split => //.
  exact: st_le_trans (st_le_trans _ _ _ Le_a (st_le_trans _ _ _ Le_b
    (st_le_trans _ _ _ Le_d Le_e))) Le1.
Qed.

Lemma cofix_body_loop_spec {md} ndef defs st lbs st' :
  cofix_body_loop (gmode md) ndef defs st = (lbs, st') -> fv_ok st ->
  #|lbs| = #|defs| /\ st_le st st' /\ fv_ok st' /\
  forall j d ids b, nth_error defs j = Some d -> decompose_Llam d.2 = (ids, b) ->
    exists l st1 body st2,
      nth_error lbs j = Some l /\ fv_ok st1 /\ st_le st st1 /\ st_le st2 st' /\
      compile_lam (gmode md) (comp_env_cofix ndef #|ids|) b (#|ids| + 1) (cont_cofix #|ids|) st1
        = (body, st2) /\
      In (add_grab (#|ids| + 1) l (ensure_stack_capacity (cs_max st2) body)) (cs_funs st').
Proof.
elim: defs st lbs st' => [|[ty bd] defs IH] st lbs st' /=.
  move=> [<- <-] Hok; split => //; split; first exact: st_le_refl.
  by split => // -[|j] d ids b.
move=> E Hok.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [l [sb [Eb E]]].
apply bind_inv in E as [[] [sc [Ec E]]].
apply bind_inv in E as [body [sd [Ed E]]].
apply bind_inv in E as [mx [se [Ee E]]].
apply bind_inv in E as [[] [sf [Ef E]]].
apply bind_inv in E as [lbls [sg [Eg E]]]; move: E => [= <- <-].
have [Le_a Hok_a] := mono_set_max _ _ _ _ Ea Hok.
have [Le_b Hok_b] := mono_new_label _ _ _ Eb Hok_a.
have [Le_c Hok_c] := mono_set_max_stack_size _ _ _ _ Ec Hok_b.
have [Le_d Hok_d] : st_le sc sd /\ fv_ok sd.
  move: Ed; clear -Hok_c.
  by case: bd => [?|? ?|? ?|?|? ?|? ? ? ?|?|? ?|? ?|? ? ?|?|? ?|? ?|? ?|? ?|?|? ? ?|? ?|? ? ? ?] Ed; cbv beta iota in Ed;
    exact: compile_lam_mono _ _ _ _ _ _ _ _ Ed Hok_c.
move: Ee => [= Emx Ese]; subst mx se.
have [Le_f Hok_f] := mono_push_fun _ _ _ _ Ef Hok_d.
have Ff : cs_funs sf = add_grab (#|fst (decompose_Llam bd)| + 1) l
                         (ensure_stack_capacity (cs_max sd) body) :: cs_funs sd.
  by move: Ef => [= <-].
have [Hlen [Le_g [Hok_g Hall]]] := IH _ _ _ Eg Hok_f.
split; first by rw /= Hlen.
split; first by apply: st_le_trans Le_a (st_le_trans _ _ _ Le_b (st_le_trans _ _ _ Le_c
  (st_le_trans _ _ _ Le_d (st_le_trans _ _ _ Le_f Le_g)))).
split => // -[|j] d ids b /= Hj.
- move: Hj => [<-] /= Ebd; exists l, sc, body, sd.
  split; first done. split; first exact: Hok_c.
  split; first exact: st_le_trans Le_a (st_le_trans _ _ _ Le_b Le_c).
  split; first exact: st_le_trans Le_f Le_g.
  split; first by move: Ed; rw cofix_body_match Ebd.
  by apply: st_le_funs Le_g _; rw Ff Ebd; left.
- move=> Hb; have [l1 [st1 [bc [st2 [Hl [Hok1 [Le1 [Le2 [Ec1 Hin]]]]]]]]] := Hall _ _ _ _ Hj Hb.
  exists l1, st1, bc, st2; split; first exact: Hl. split; first exact: Hok1.
  split => //.
  exact: st_le_trans (st_le_trans _ _ _ Le_a (st_le_trans _ _ _ Le_b (st_le_trans _ _ _ Le_c
    (st_le_trans _ _ _ Le_d Le_f)))) Le1.
Qed.

(** The code segment of a body of a block of cofixpoints at the label
    [l]: [add_grab] around a code whose first instruction is not a
    label. *)
Definition seg_ok (l : label) (seg : bytecodes) : Prop :=
  exists ar mx i k, seg = add_grab ar l (ensure_stack_capacity mx (i :: k)) /\
    (forall x, i <> Klabel x).

Lemma isize_emit_nonlabel i k : (forall x, i <> Klabel x) -> (1 <= isize (emit_code (i :: k)))%Z.
Proof.
move=> Hi; rw emit_code_step isize_app.
have := step1_size i k Hi; have := isize_nonneg (emit_code (step1 (i :: k)).2); lia.
Qed.

Lemma isize_emit_label l k : isize (emit_code (Klabel l :: k)) = isize (emit_code k).
Proof. by rw emit_code_step. Qed.

(** The label of a segment is inside it. *)
Lemma seg_ok_pos l seg q :
  seg_ok l seg -> placed q (emit_code seg) -> (q <= lpos l < q + isize (emit_code seg))%Z.
Proof.
move=> [ar [mx [i [k [-> Hi]]]]].
have Hb : (1 <= isize (emit_code (ensure_stack_capacity mx (i :: k))))%Z.
  rw /ensure_stack_capacity; case: (_ <? _); exact: isize_emit_nonlabel.
rw /add_grab; case: (ar =? 1).
  move/placed_lbl => [-> _]; rw isize_emit_label; lia.
have E1 : step1 (Krestart :: Klabel l :: Kgrab (Z.of_nat ar - 1) :: ensure_stack_capacity mx (i :: k))
    = (emit_instr Krestart, Klabel l :: Kgrab (Z.of_nat ar - 1) :: ensure_stack_capacity mx (i :: k)).
  by [].
have Er : isize (emit_instr Krestart) = 1%Z by [].
have Hg : (1 <= isize (emit_code (Kgrab (Z.of_nat ar - 1) :: ensure_stack_capacity mx (i :: k))))%Z.
  exact: isize_emit_nonlabel.
rw emit_code_step E1; cbn [fst snd] => /placed_app [_] /placed_lbl [-> _].
rw isize_app isize_emit_label; lia.
Qed.

(** Of two segments of contiguous functions, the label of the first one
    comes first. *)
Lemma seg_order P seg' M seg F l l' :
  Funs (P ++ seg' :: M ++ seg :: F) -> seg_ok l seg -> seg_ok l' seg' -> (lpos l' < lpos l)%Z.
Proof.
move=> [q]; rw map_app concat_app /= map_app concat_app /=.
move=> /placed_app [_] /placed_app [H1] /placed_app [_] /placed_app [H2 _] Hs Hs'.
have := seg_ok_pos _ _ _ Hs H2; have := seg_ok_pos _ _ _ Hs' H1.
have := isize_nonneg (concat (map emit_code M)); lia.
Qed.

(** The bodies of a block of cofixpoints are pushed one after the other:
    the segment of a later body is nearer the head of [cs_funs]. *)
Lemma cofix_body_loop_segs {md} ndef defs st lbs st' :
  cofix_body_loop (gmode md) ndef defs st = (lbs, st') -> fv_ok st ->
  (forall d, In d defs -> exists m, wf_lamM md m (decompose_Llam d.2).2) ->
  (forall j l, nth_error lbs j = Some l ->
     exists seg P M, cs_funs st' = P ++ seg :: M ++ cs_funs st /\ seg_ok l seg) /\
  (forall j j' l l', j < j' -> nth_error lbs j = Some l -> nth_error lbs j' = Some l' ->
     exists seg seg' P M F, cs_funs st' = P ++ seg' :: M ++ seg :: F /\
       seg_ok l seg /\ seg_ok l' seg').
Proof.
elim: defs st lbs st' => [|[ty bd] defs IH] st lbs st' /=.
  by move=> [<- _] _ _; split => [j l|j j' l l' _]; rw nth_error_nil.
move=> E Hok Hwf.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [l [sb [Eb E]]].
apply bind_inv in E as [[] [sc [Ec E]]].
apply bind_inv in E as [body [sd [Ed E]]].
apply bind_inv in E as [mx [se [Ee E]]].
apply bind_inv in E as [[] [sf [Ef E]]].
apply bind_inv in E as [lbls [sg [Eg E]]]; move: E => [= <- <-].
have [Le_a Hok_a] := mono_set_max _ _ _ _ Ea Hok.
have [Le_b Hok_b] := mono_new_label _ _ _ Eb Hok_a.
have [Le_c Hok_c] := mono_set_max_stack_size _ _ _ _ Ec Hok_b.
have [Le_d Hok_d] : st_le sc sd /\ fv_ok sd.
  move: Ed; clear -Hok_c.
  by case: bd => [?|? ?|? ?|?|? ?|? ? ? ?|?|? ?|? ?|? ? ?|?|? ?|? ?|? ?|? ?|?|? ? ?|? ?|? ? ? ?] Ed; cbv beta iota in Ed;
    exact: compile_lam_mono _ _ _ _ _ _ _ _ Ed Hok_c.
move: Ee => [= Emx Ese]; subst mx se.
have [Le_f Hok_f] := mono_push_fun _ _ _ _ Ef Hok_d.
have [IHA IHB] := IH _ _ _ Eg Hok_f (fun d Hd => Hwf d (or_intror Hd)).
have [_ [Le_g _]] := cofix_body_loop_spec _ _ _ _ _ Eg Hok_f.
case Ebd: (decompose_Llam bd) Ef Ed => [ids b] Ef Ed.
set seg0 := add_grab (#|ids| + 1) l (ensure_stack_capacity (cs_max sd) body).
have Ff : cs_funs sf = seg0 :: cs_funs sd by move: Ef => [= <-].
have Hs0 : seg_ok l seg0.
  have [m Hm] := Hwf (ty, bd) (or_introl erefl); rw /= Ebd /= in Hm.
  move: Ed; rw cofix_body_match Ebd /= => Ed.
  have [i [k [Ebody Hi]]] := compile_lam_head _ _ _ _ _ _ _ _ _ (rec_ok_cofix _ _) Hm Ed.
  exists (#|ids| + 1), (cs_max sd), i, k; rw /seg0 Ebody; split => // x Ex.
  by rw Ex in Hi.
have [_ [[fsd Esd] _]] :=
  st_le_trans _ _ _ Le_a (st_le_trans _ _ _ Le_b (st_le_trans _ _ _ Le_c Le_d)).
have [_ [[fsg Esg] _]] := Le_g.
split.
- move=> [|j] l' /=.
    by move=> [<-]; exists seg0, fsg, fsd; rw Esg Ff Esd.
  move=> /IHA [seg [P [M [E' Hs]]]]; exists seg, P, (M ++ seg0 :: fsd); split => //.
  by rw E' Ff Esd -app_assoc.
- move=> j j' l1 l2 Hlt; case: j j' Hlt => [|j] [|j'] Hlt /=; try lia.
    move=> [<-] /IHA [seg' [P [M [E' Hs']]]].
    by exists seg0, seg', P, M, (fsd ++ cs_funs st); rw E' Ff Esd.
  move=> H1 H2; apply: IHB H1 H2; lia.
Qed.

(** The bodies of a block of cofixpoints start at distinct positions. *)
Lemma segs_nodup fs lbs :
  Funs fs ->
  (forall j j' l l', j < j' -> nth_error lbs j = Some l -> nth_error lbs j' = Some l' ->
     exists seg seg' P M F, fs = P ++ seg' :: M ++ seg :: F /\ seg_ok l seg /\ seg_ok l' seg') ->
  NoDup (map lpos lbs).
Proof.
move=> Hf H; apply/NoDup_nth_error => j j'; rw length_map => Hj.
have [l Hl] : exists l, nth_error lbs j = Some l.
  by case E: (nth_error lbs j) => [l|]; [exists l|move/nth_error_None: E; lia].
rw !nth_error_map Hl /=.
case El': (nth_error lbs j') => [l'|] //= [E].
have Hord : forall a b la lb, a < b -> nth_error lbs a = Some la -> nth_error lbs b = Some lb ->
    (lpos lb < lpos la)%Z.
  move=> a b la lb Hab Ha Hb.
  have [seg [seg' [P [M [F [Efs [Hs Hs']]]]]]] := H _ _ _ _ Hab Ha Hb.
  by rw Efs in Hf; exact: seg_order Hf Hs Hs'.
case: (Nat.lt_total j j') => [Hlt|[//|Hlt]].
- by have := Hord _ _ _ _ Hlt Hl El'; lia.
- by have := Hord _ _ _ _ Hlt El' Hl; lia.
Qed.

(** The code of a block of cofixpoints [Lcofix init defs] (well-scoped in
    [n] variables), as [compile_lam_fix_spec]. *)
Lemma compile_lam_cofix_spec {md} n cenv init defs sz cont st code st' :
  wf_lamM md n (Lcofix init defs) -> fv_ok st ->
  compile_lam (gmode md) cenv (Lcofix init defs) sz cont st = (code, st') ->
  exists lts lbs FV s2,
    #|lts| = #|defs| /\ #|lbs| = #|defs| /\
    size FV = #|fv_rev FV| /\ Forall (fv_in (isB md) n) (fv_rev FV) /\
    fv_ok s2 /\ st_le s2 st' /\
    compile_fv cenv (fv_rev FV) sz (Kclosurecofix (size FV) init lts lbs :: cont) s2 = (code, st') /\
    (Funs (cs_funs s2) -> NoDup (map lpos lbs)) /\
    forall j d, nth_error defs j = Some d ->
      (exists l st1 tcode st2,
         nth_error lts j = Some l /\ fv_ok st1 /\
         compile_lam (gmode md) (comp_env_cofix_type #|defs|) d.1 0 [Kstop] st1 = (tcode, st2) /\
         (exists new, fv_rev FV = new ++ fv_rev (cs_fv st2)) /\
         (exists fs, cs_funs s2 = fs ++ cs_funs st2) /\
         In (Klabel l :: ensure_stack_capacity (cs_max st2) tcode) (cs_funs s2)) /\
      (exists ids b l st1 body st2,
         decompose_Llam d.2 = (ids, b) /\
         nth_error lbs j = Some l /\ fv_ok st1 /\
         compile_lam (gmode md) (comp_env_cofix #|defs| #|ids|) b (#|ids| + 1) (cont_cofix #|ids|) st1
           = (body, st2) /\
         (exists new, fv_rev FV = new ++ fv_rev (cs_fv st2)) /\
         (exists fs, cs_funs s2 = fs ++ cs_funs st2) /\
         In (add_grab (#|ids| + 1) l (ensure_stack_capacity (cs_max st2) body)) (cs_funs s2)).
Proof.
move=> Hwf Hok E.
move: Hwf => /= /andP [_ /forallb_forall Hdefs].
have [lts [lbs [s0 [s01 [s1 [s2 [F0 [Fu0 [L0 [Et [Eb [F2 [Fu2 [L2 Ec]]]]]]]]]]]]]] :=
  compile_lam_cofix_inv _ _ _ _ _ _ _ _ _ E.
have Hok0 : fv_ok s0 by rw /fv_ok F0.
have Hwt : forall d, In d defs -> wf_lamM md n d.1.
  by move=> [ty bd] Hd; have /= /andP [] := Hdefs _ Hd.
have [Hlt [Le01 [Hok01 Ht]]] := cofix_type_loop_spec _ _ _ _ _ _ Et Hok0 Hwt.
have [Hlb [Le1 [Hok1 Hb]]] := cofix_body_loop_spec _ _ _ _ _ Eb Hok01.
have HT : forall d, In d defs ->
    pres (Pfv (isB md) n) (compile_lam (gmode md) (comp_env_cofix_type #|defs|) d.1 0 [Kstop]).
  by move=> d Hd; apply: (compile_lam_pres _ (md:=md)); [exact: gmode_global|exact: Hwt|destruct md].
have HB : forall d, In d defs -> exists ids b, decompose_Llam d.2 = (ids, b) /\
    pres (Pfv (isB md) n) (compile_lam (gmode md) (comp_env_cofix #|defs| #|ids|) b (#|ids| + 1)
                    (cont_cofix #|ids|)).
  move=> [ty bd] Hd; have /= /andP [_ Hbd] := Hdefs _ Hd.
  case Ebd: (decompose_Llam bd) => [ids b].
  exists ids, b; split => //; apply: (compile_lam_pres _ (md:=md)); [exact: gmode_global| |by destruct md].
  rw /= length_map length_seq; move: (wf_lam_decompose _ _ _ _ Hbd Ebd).
  by congr (wf_lamM _ _ _ = true); lia.
have H0 : Pfv (isB md) n (cs_fv s0) by rw F0; constructor.
have H1 := pres_cofix_body_loop _ _ _ _ HB _ _ _ Eb (pres_cofix_type_loop _ _ _ _ HT _ _ _ Et H0).
have Hok2 : fv_ok s2 by rw /fv_ok F2.
have [Le2' _] := mono_compile_fv _ _ _ _ _ _ _ Ec Hok2.
have Hfs : forall st1, st_le st1 s1 -> exists fs, cs_funs s2 = fs ++ cs_funs st1.
  by move=> st1 [_ [[fs Efs] _]]; exists fs; rw Fu2 Efs.
have Hnd : Funs (cs_funs s2) -> NoDup (map lpos lbs).
  have Hwb : forall d, In d defs -> exists m, wf_lamM md m (decompose_Llam d.2).2.
    move=> [ty bd] Hd; have /= /andP [_ Hbd] := Hdefs _ Hd.
    case Ebd: (decompose_Llam bd) => [ids b] /=.
    by eexists; exact: wf_lam_decompose _ _ _ _ Hbd Ebd.
  have [_ HBs] := cofix_body_loop_segs _ _ _ _ _ Eb Hok01 Hwb.
  by rw Fu2 => Hf; apply: segs_nodup Hf HBs.
exists lts, lbs, (cs_fv s1), s2.
split; first exact: Hlt. split; first exact: Hlb. split; first exact: Hok1.
split; first exact: H1. split; first exact: Hok2.
split; first exact: Le2'. split; first exact: Ec.
split; first exact: Hnd.
move=> j d Hj; split.
- have [l [st1 [tc [st2 [Hl [Hok1' [Le_1 [Le_2 [Ec1 Hin]]]]]]]]] := Ht _ _ Hj.
  have Le_21 := st_le_trans _ _ _ Le_2 Le1.
  exists l, st1, tc, st2.
  split; first exact: Hl. split; first exact: Hok1'.
  split; first exact: Ec1. split; first exact: st_le_fv Le_21.
  split; first exact: Hfs _ Le_21.
  by rw Fu2; apply: st_le_funs Le1 _.
- have [ids [b [Ebd _]]] := HB d (nth_error_In _ _ Hj).
  have [l [st1 [bc [st2 [Hl [Hok1' [Le_1 [Le_2 [Ec1 Hin]]]]]]]]] := Hb _ _ _ _ Hj Ebd.
  exists ids, b, l, st1, bc, st2.
  split; first exact: Ebd. split; first exact: Hl. split; first exact: Hok1'.
  split; first exact: Ec1. split; first exact: st_le_fv Le_2.
  split; first exact: Hfs _ Le_2.
  by rw Fu2.
Qed.

(** The cells CLOSURECOFIX allocates at the end of a store of [n0] cells,
    for the bodies at the positions [pls]. *)
Definition cofix_cells (n0 : nat) (pls : list Z) (fvs : list value) (tcs : list codeptr) :
    list cell :=
  map (fun lbl => mkCell (Vblock atom_cofix_tag
                            [Vclos (Cpos lbl) closure_info
                               (map Vref (seq n0 #|pls|) ++ fvs ++ [Vcodes tcs])]) []) pls.

(** CLOSURECOFIX allocates the cells of the block: the world grows by
    the cofixpoints of the block, without arguments. *)
Lemma cofix_alloc_ok {md} W0 σ ρ defs i0 lbls tcs FVT fvs :
  store_invW W0 σ -> cofix_code md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i0 defs) ->
  fv_relW W0 ρ fvs FVT -> univ_fv ρ FVT fvs -> #|tcs| = #|defs| -> NoDup (map lpos lbls) ->
  store_invW (W0 ++ map (fun j => L.Vcofix ρ defs j []) (seq 0 #|defs|))
             (σ ++ cofix_cells #|σ| (map lpos lbls) fvs tcs).
Proof.
move=> Hinv Hcc Hmo Hwf HFV Huf Htcs Hnd.
have Hlb : #|lbls| = #|defs| by case: Hcc.
have Hblk : cofix_block (σ ++ cofix_cells #|σ| (map lpos lbls) fvs tcs) #|defs| #|σ| fvs tcs lbls.
  split => //; split => // j lbj Hj.
  eexists; rw nth_error_app2; first lia.
  rw (_ : #|σ| + j - #|σ| = j); first lia.
  rw /cofix_cells !nth_error_map Hj /=; split => //.
  by rw /cofix_clos length_map Hlb.
set Wn := map _ _.
have HW1 : wle W0 (W0 ++ Wn) by exists Wn.
apply: (store_invW_app _ _ _ _ Hinv); apply: Forall2_of_nth.
  by rw /Wn /cofix_cells !length_map length_seq.
move=> j a b Ha Hb.
have Hj : j < #|defs|.
  by have := nth_error_Some_length Ha; rw /Wn length_map length_seq.
move: Ha; rw /Wn nth_error_map_seq // => -[<-].
move: Hb; rw /cofix_cells !nth_error_map.
case Hl: (nth_error lbls j) => [lb|] //= [<-].
left; exists md, ρ, defs, j, [], lbls, FVT, fvs, tcs, #|σ|, lb; split => //.
split; first by constructor.
do 2 (split => //).
split; first by move: Hwf => /= /andP [_ ->]; rw andbT; apply/Nat.ltb_lt.
split.
  move=> q k /HFV [v0 [w0 [H1 [H2 H3]]]]; exists v0, w0; do 2 (split => //).
  exact: vrelW_mono HW1 H3.
split => //.
split.
  move=> k Hk; rw -(store_invW_length _ _ Hinv) nth_error_app2; first lia.
  by rw (_ : #|W0| + k - #|W0| = k) ?nth_error_map_seq //; lia.
split => //; split; last exact: Hblk.
by left; rw /cofix_clos /= length_map Hlb.
Qed.

Lemma sim_cofix ρ init defs : P_evalA ρ (Lcofix init defs) (L.Vcofix ρ defs init []).
Proof.
move=> W' HW md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
have [lts [lbs [FVf [s2 [Hlt [Hlb [Hsize [Hscope [Hok2 [Le2 [Hc2 [Hnd Hdefs]]]]]]]]]]]] :=
  compile_lam_cofix_spec #|ρ| r init defs sz cont st code st' Hwf Hok Hc.
have Hfuns2 := funs_le _ _ Le2 Hfuns.
have {}Hnd := Hnd Hfuns2.
have Hcc : cofix_code md defs lbs (map Cpos (map lpos lts)) (rev (fv_rev FVf)).
{ split; first done.
  split.
    move=> q j Hq.
    have Hin : In (FVrel j) (fv_rev FVf) by apply/in_rev; rw -rev_eq; exact: nth_error_In Hq.
    by move: Hscope => /Forall_forall /(_ _ Hin) /=; lia.
  split.
  - move=> j ty bd Hd.
    have [_ [ids [b [l [st1 [body [st2 [Eb [Hl [Ok1 [Ec [[new Enew] [[fs Efs] Hin]]]]]]]]]]]]] :=
      Hdefs j _ Hd.
    exists ids, b, l, st1, body, st2, (cs_max st2); do 4 (split => //).
    split; first by exists (rev new); rw Enew !rev_eq List.rev_app_distr.
    split; last exact: Funs_In Hfuns2 Hin.
    by move: Hfuns2; rw Efs; exact: Funs_app_r.
  - move=> j ty bd Hd.
    have [[l [st1 [tcode [st2 [Hl [Ok1 [Ec [[new Enew] [[fs Efs] Hin]]]]]]]]] _] := Hdefs j _ Hd.
    exists l, st1, tcode, st2, (cs_max st2).
    split; first by rw !nth_error_map Hl.
    split; first done.
    split; last split; first split.
    + by exists (rev new); rw Enew !rev_eq List.rev_app_distr.
    + by move: Hfuns2; rw Efs; exact: Funs_app_r.
    + done.
    + have [q Hq] := Funs_In Hfuns2 Hin.
      by have [-> ?] := placed_lbl _ _ _ Hq. }
have Hinit : init < #|map lpos lbs|.
  by rw length_map Hlb; move: Hwf => /= /andP [/Nat.ltb_lt].
have Hlts : #|lts| = #|lbs| by rw Hlt Hlb.
have Htcs : #|map Cpos (map lpos lts)| = #|defs| by rw !length_map Hlt.
set Wn := map (fun j => L.Vcofix ρ defs j []) (seq 0 #|defs|).
have HW1 : wle W' (W' ++ Wn) by exists Wn.
have Hvr : vrelW (W' ++ Wn) (L.Vcofix ρ defs init []) (Vref (#|r_store R| + init)).
  rw -(store_invW_length _ _ Hinv); apply: vr_cofix; rw nth_error_app2; first lia.
  rw (_ : #|W'| + init - #|W'| = init); first lia.
  by rw /Wn nth_error_map_seq //; move: Hinit; rw length_map Hlb.
have Hnr := npops_sp _ _ _ _ _ _ Henv Hnp.
case Efv: (fv_rev FVf) Hc2 Hscope Hsize Hcc => [|d0 l0] Hc2 Hscope Hsize Hcc.
- move: Hc2 => [Ec Es]; subst code st'.
  have [q [Eq Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm erefl.
  have [Hd Hpl'] := decode_closurecofix ge c gd lpos _ _ _ _ _ _ Hlts Hpl.
  subst s.
  have HFV : fv_relW W' ρ [] (rev (@nil fv_elem)) by move=> q0 j; rw rev_eq /= nth_error_nil.
  set σ1 := r_store R ++ cofix_cells #|r_store R| (map lpos lbs) [] (map Cpos (map lpos lts)).
  apply: (finish_stepW W' (W' ++ Wn) _ _ _ (at_pc (Cpos (q + isize (emit_instr
             (Kclosurecofix (size FVf) init lts lbs))))
             (set_store (set_accu R (Vref (#|r_store R| + init))) σ1)) R _ σ1 HW1 _
             (code_at _ _ (set_store (set_accu R (Vref (#|r_store R| + init))) σ1) Hpl' ltac:(pend)) Hvr _ Hnr).
  + apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hsize => Hd.
    exact: (SR_closurecofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hinit erefl).
  + exact: cofix_alloc_ok Hinv Hcc Hmd Hwf HFV (univ_fv_nil _ _) Htcs Hnd.
- have Hj : Forall (fun d => match d with FVrel j => 1 <= j | FVuniv => True end) (d0 :: l0).
    apply/Forall_forall => -[j|] Hin; move: Hscope => /Forall_forall /(_ _ Hin) //=; lia.
  have [ws [wl [s' [Hs [Hf Hm']]]]] := compile_fv_run _ _ _ _ _ _ _ _ _ _ _ _ Hc2
    ltac:(discriminate) Hj Hok2 Hpre Hcenv Henv Hm.
  have [q [Eq Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm' erefl.
  have [Hd Hpl'] := decode_closurecofix ge c gd lpos _ _ _ _ _ _ Hlts Hpl.
  subst s'.
  have Hlen : size FVf = #|wl :: List.rev ws|.
    by rw Hsize (Forall2_length Hf) length_app /= List.length_rev; lia.
  have HFV : fv_relW W' ρ (wl :: List.rev ws) (rev (d0 :: l0)).
    move=> q0 j; rw rev_eq => Hq.
    have Hf' := Forall2_rev _ _ _ _ _ Hf.
    rw List.rev_app_distr in Hf'.
    have [w0 [Hw0 [v [Hv Hvw]]]] := Forall2_nth_error_Some _ _ Hf' Hq.
    by exists v, w0.
  set σ1 := r_store R ++ cofix_cells #|r_store R| (map lpos lbs) (wl :: List.rev ws)
              (map Cpos (map lpos lts)).
  apply: (finish_stepW W' (W' ++ Wn) _ _ _ (at_pc (Cpos (q + isize (emit_instr
             (Kclosurecofix (size FVf) init lts lbs))))
             (set_store (set_accu R (Vref (#|r_store R| + init))) σ1)) R _ σ1 HW1 _
             (code_at _ _ (set_store (set_accu R (Vref (#|r_store R| + init))) σ1) Hpl' ltac:(pend)) Hvr _ Hnr).
  + apply: (star_trans _ _ _ _ _ Hs); apply: star_one; last gsafe.
    rw /at_pc /=; move: Hd; rw Hlen => Hd.
    exact: (SR_closurecofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hinit
              (pop_vals_map (wl :: List.rev ws) _)).
  + exact: cofix_alloc_ok Hinv Hcc Hmd Hwf HFV (univ_fv_run _ _ _ _ Hf) Htcs Hnd.
Qed.

(** A match whose scrutinee is a cofixpoint: SWITCH sends the
    accumulator to MAKESWITCHBLOCK, which forces it and comes back to the
    SWITCH ([force_point]). *)
Lemma sim_case_cofix_int ρ ci pt sc brs ρc defs i args n b v :
  P_evalA ρ sc (L.Vcofix ρc defs i args) -> P_forceA (L.Vcofix ρc defs i args) (L.Vint n) ->
  nth_error (constant_branches brs) (L.int_tag n) = Some b ->
  P_evalA ρ b v -> P_evalA ρ (Lcase ci pt sc brs) v.
Proof. exact: case_int_gen. Qed.

Lemma sim_case_cofix_block ρ ci pt sc brs ρc defs i args tag vs ids b v :
  P_evalA ρ sc (L.Vcofix ρc defs i args) ->
  P_forceA (L.Vcofix ρc defs i args) (L.Vblock tag vs) -> 0 < tag ->
  nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
  #|ids| = #|vs| -> P_evalA (List.rev vs ++ ρ) b v -> P_evalA ρ (Lcase ci pt sc brs) v.
Proof. exact: case_block_gen. Qed.

Lemma sim_case_cofix_accu ρ ci pt sc brs ρc defs i args a aargs :
  P_evalA ρ sc (L.Vcofix ρc defs i args) ->
  P_forceA (L.Vcofix ρc defs i args) (L.Vaccu a aargs) -> ~ slot sl (L.Vaccu a aargs) ->
  P_evalA ρ (Lcase ci pt sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a aargs) ci ρ pt brs) []).
Proof. exact: case_accu_gen. Qed.

(** A projection of a cofixpoint: PROJ forces it and is run again. *)
Lemma sim_proj_cofix ρ p cx ρc defs i args tag vs v :
  P_evalA ρ cx (L.Vcofix ρc defs i args) ->
  P_forceA (L.Vcofix ρc defs i args) (L.Vblock tag vs) ->
  tag < last_non_constant_constructor_tag -> nth_error vs (proj_arg p) = Some v ->
  P_evalA ρ (Lproj p cx) v.
Proof.
move=> IHc IHf Ht Hn W' HW md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv
  Hnp _.
have [W1 [w [q [σ1 [HW1 [Hs1 [Hvw [Hinv1 [Hd Hpl]]]]]]]]] :=
  proj_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IHc W' HW) Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv.
have [W2 [ww [s' [HW2 [Hs' [Hvww [Hinv2 Es]]]]]]] :=
  IHf W1 (wle_trans _ _ _ HW HW1) (Cpos q) (set_store (set_accu R w) σ1) w
    (proj_force_point _ _ _ Hd ltac:(rw /=; lia)) ltac:(pend) Hvw erefl Hinv1.
rw Es in Hs'.
exact: (proj_block_at _ _ _ _ R ww (st_store s') _ _ _ _ _ (wle_trans _ _ _ HW1 HW2)
          (star_trans _ _ _ _ _ Hs1 Hs') Hvww Hinv2 Hd Hpl Ht Hn (npops_sp _ _ _ _ _ _ Henv Hnp)).
Qed.

Lemma sim_proj_cofix_accu ρ p cx ρc defs i args a aargs :
  P_evalA ρ cx (L.Vcofix ρc defs i args) ->
  P_forceA (L.Vcofix ρc defs i args) (L.Vaccu a aargs) -> ~ slot sl (L.Vaccu a aargs) ->
  P_evalA ρ (Lproj p cx) (L.Vaccu (L.Aproj (proj_arg p) (L.Vaccu a aargs)) []).
Proof.
move=> IHc IHf Hns W' HW md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv
  Hnp _.
have [W1 [w [q [σ1 [HW1 [Hs1 [Hvw [Hinv1 [Hd Hpl]]]]]]]]] :=
  proj_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IHc W' HW) Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv.
have [W2 [ww [s' [HW2 [Hs' [Hvww [Hinv2 Es]]]]]]] :=
  IHf W1 (wle_trans _ _ _ HW HW1) (Cpos q) (set_store (set_accu R w) σ1) w
    (proj_force_point _ _ _ Hd ltac:(rw /=; lia)) ltac:(pend) Hvw erefl Hinv1.
rw Es in Hs'.
have Hn31 : (Z.of_nat (proj_arg p) < 2 ^ 31)%Z by move: Hwf => /= /andP [/Z.ltb_lt].
exact: (proj_accu_at _ _ _ _ R ww (st_store s') _ _ _ _ Hn31 (wle_trans _ _ _ HW1 HW2)
          (star_trans _ _ _ _ _ Hs1 Hs') Hvww Hns Hinv2 Hd Hpl (npops_sp _ _ _ _ _ _ Henv Hnp)).
Qed.

(** Applying a cofixpoint: ACCUMULATE allocates a new cell with the
    same atom and the arguments extended. (When the atom of the cell is
    already evaluated the new cell is evaluated too, with the result of
    the shorter application: the invariant of the new cell then needs
    that a cofixpoint is not forced before it has all its arguments,
    which typing gives; see the note on [cofix_unfold] in the README.) *)
Lemma sim_apply_cofix ρ defs i args vs ty bd ids b :
  vs <> [] ->
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
  #|args ++ vs| <= #|ids| ->
  P_applyA (L.Vcofix ρ defs i args) vs (L.Vcofix ρ defs i (args ++ vs)).
Proof.
move=> Hne Hd Hb Hlen W' HW wf ws extras ra e x rest a σ s Hvf Hf Hfx Hinv Hnorm.
have Hwne : ws <> [].
  by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
(* the cell of the cofixpoint, in the store or virtual; it is not evaluated *)
have [cl [f [Hok [Hat [Hcv Hcw]]]]] : exists cl f,
    cofix_cellW W' σ (L.Vcofix ρ defs i args) cl /\ cell_atom cl = Vblock atom_cofix_tag [f] /\
    code_val wf = Some Caccumulate /\
    closure_words σ wf = Some (Caccumulate, closure_info, cell_atom cl :: cell_args cl).
{ case: Hvf => [Hvf|[cl [f [Hok [Hat ->]]]]]; last by exists cl, f.
  have [l [Ew Hl]] := vrel_cofix_inv _ _ _ _ _ _ Hvf; subst wf.
  have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [_ [_ [_ [_ [_ [_ [_ [_ Hat]]]]]]]]]]]]]]]]] :=
    cell_cofix _ _ _ _ _ _ _ Hinv Hl.
  have [cl' [Hcl' Hok]] := store_invW_nth _ _ _ _ Hinv Hl.
  case: Hok => [Hok|[E _]]; last by move: E; rw /self_mark.
  move: Hcl'; rw Hcl => -[?]; subst cl'.
  exists cl, (cofix_clos #|defs| l0 fvs tcs lb); split => //; split; last by rw /= Hcl.
  case: Hat => // -[r [w [_ [[ρ' [defs' [i' [args' [ty' [bd' [ids' [b' [[<- <- <- <-] [Hd' [Hb' [Hl' _]]]]]]]]]]]] _]]]].
  rw Hd in Hd'; case: Hd' => ? ?; subst ty' bd'.
  rw Hb in Hb'; case: Hb' => ? ?; subst ids' b'.
  by move: Hlen Hl'; rw length_app; case: (vs) Hne => //= *; lia. }
have Hca : is_cofix_atom (cell_atom cl) = true by rw Hat.
set cl1 := mkCell (cell_atom cl) (cell_args cl ++ ws).
have Hok1 : cofix_cellW W' σ (L.Vcofix ρ defs i (args ++ vs)) cl1 :=
  cofix_cell_apply _ _ _ _ _ _ _ _ _ _ Hok Hat Hf.
case: extras Hfx Hnorm => [|y ys] Hfx Hnorm.
- rw app_nil_r in Hnorm.
  have Ea : alloc_accu σ Caccumulate closure_info ((cell_atom cl :: cell_args cl) ++ ws) =
            (Vref #|σ|, σ ++ [cl1]) by rw /= Hca.
  have Es := norm_det _ _ _ Hnorm (accumulate_norm a _ _ _ ra e x rest _ _ _ Hcv Hcw Hwne Ea).
  subst s.
  set v' := L.Vcofix ρ defs i (args ++ vs).
  have Hlen' : #|W'| = #|σ| := store_invW_length _ _ Hinv.
  have HW1 : wle W' (W' ++ [v']) by exists [v'].
  exists (W' ++ [v']), (Vref #|σ|), (mkState ra rest (Vref #|σ|) e x (σ ++ [cl1])).
  split => //; split; first exact: star_refl.
  split; first by rw /=; apply: vr_cofix; rw -Hlen' nth_error_app2 // Nat.sub_diag.
  split => //.
  apply: (store_invW_app _ _ _ _ Hinv); constructor; last by constructor.
  by left; exact: cofix_cellW_mono HW1 (sto_le_app _ _) Hok1.
- (* more arguments follow: one cell for them all, and the virtual
     accumulator of the intermediate application *)
  have Ea : alloc_accu σ Caccumulate closure_info
              ((cell_atom cl :: cell_args cl) ++ ws ++ y :: ys) =
            (Vref #|σ|, σ ++ [mkCell (cell_atom cl) (cell_args cl ++ ws ++ y :: ys)]).
    by rw /= Hca.
  have Es := norm_det _ _ _ Hnorm
    (accumulate_norm a _ _ _ ra e x rest _ _ _ Hcv Hcw (ne_app_l _ _ Hwne) Ea).
  subst s.
  exists W', (Vclos Caccumulate closure_info (cell_atom cl1 :: cell_args cl1)),
    (mkState ra rest (Vref #|σ|) e x
       (σ ++ [mkCell (cell_atom cl) (cell_args cl ++ ws ++ y :: ys)])).
  split; first exact: wle_refl.
  split; first exact: star_refl.
  split => //.
  exists a, σ; split => //; split; first by right; exists cl1, f.
  apply: (accumulate_norm a _ (cell_atom cl1 :: cell_args cl1) (y :: ys) ra e x rest σ) => //.
  by rw /= Hca -app_assoc.
Qed.



(** Forcing a cofixpoint: either its cell is not evaluated, the machine
    calls the body, whose continuation [cont_cofix] memoises the result
    and returns it to the forcing point; or it is evaluated, and the
    memoised result is the value of the body by the store invariant and
    the determinism of evaluation. *)
Lemma sim_force_cofix ρ defs i args ty bd ids b v w :
  nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) -> #|args| = #|ids| ->
  eval_sl sl (List.rev args ++ L.cofix_env ρ defs) b v ->
  P_evalA (List.rev args ++ L.cofix_env ρ defs) b v ->
  P_forceA v w -> P_forceA (L.Vcofix ρ defs i args) w.
Proof.
move=> Hd Hb Hlen Hev IH IHf W' HW rp R wv Hfp HpR Hvw Ea Hinv.
have [l [Ew Hl]] := vrel_cofix_inv _ _ _ _ _ _ Hvw; rw Ew in Ea.
have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [Hfa [Hcc [Hmo [Hwf [HFV [Huf [Hcyc [Hlb Hat]]]]]]]]]]]]]]]]] :=
  cell_cofix _ _ _ _ _ _ _ Hinv Hl.
have [Hf1 Hf2] := Hfp R l cl HpR Ea Hcl.
case: Hat => [Hat|[r [wr [Hat [Hun Hvr]]]]]; last first.
- (* evaluated: the memoised result is the value of the body *)
  have Er := cofix_unfold_det _ _ _ _ _ _ _ _ _ _ Hd Hb Hlen Hev Hun; subst r.
  have Hs1 := Hf2 _ _ Hat.
  have [W1 [ww [s' [HW1 [Hs' [Hvww [Hinv1 Es]]]]]]] :=
    IHf W' HW rp (set_accu R wr) wr Hfp HpR Hvr erefl Hinv.
  exists W1, ww, s'; split => //; split; first exact: star_trans Hs1 Hs'.
  by split.
- (* not evaluated: the body is called, and its continuation memoises *)
  set clos := cofix_clos #|defs| l0 fvs tcs lb in Hat.
  have Hlw0 : #|cell_args cl| = #|ids| by rw -(Forall2_length Hfa).
  have Hs1 := Hf1 clos (Cpos (lpos lb)) Hat erefl (cofix_args_code _ _ _ _ _ _ _ _ _ _ _ Hcc Hd Hb Hlb Hlw0).
  have [_ [_ [Hbodies _]]] := Hcc.
  have [ids' [b' [lb' [st [body [st' [mx [Hb' [Hlb' [Hok [Hcomp [Hpre [Hfuns [q Hpl]]]]]]]]]]]]]] :=
    Hbodies _ _ _ Hd.
  rw Hb in Hb'; case: Hb' => ? ?; subst ids' b'.
  rw Hlb in Hlb'; case: Hlb' => ?; subst lb'.
  have Hlw : #|cell_args cl| = #|ids| by rw -(Forall2_length Hfa).
  set stk := frame rp (r_env R) (r_extra R) ++ r_sp R in Hs1.
  set sp1 := SVal (Vref l) :: map SVal (cell_args cl) ++ stk in Hs1.
  set x0 := #|cell_args cl| - #|ids|.
  have Hx0 : x0 = 0 by rw /x0; lia.
  set R1 := mkRegs sp1 (Vref l) clos x0 (r_store R).
  have [s2 [Hs2 Hm2]] : exists s2,
      star (mkState (Cpos (lpos lb)) sp1 (Vref l) clos #|cell_args cl| (r_store R)) s2 /\
      matchk body s2 R1.
  { have [H1 H2] := add_grab_layout _ _ _ _ Hpl.
    case: (Nat.eq_dec (#|ids| + 1) 1) => HN.
    + have [s2 [Hs2 Hm2]] := ens_step _ _ _ R1 (H1 HN) ltac:(pend).
      exists s2; split => //.
      by move: Hs2; rw /at_pc /R1 /x0 (_ : #|ids| = 0) ?Nat.sub_0_r //; lia.
    + have [_ [Hdg Hpl2]] := H2 HN.
      have [s2 [Hs2 Hm2]] := ens_step _ _ _ R1 Hpl2 ltac:(pend).
      exists s2; split => //.
      rw (_ : #|ids| + 1 = S #|ids|) ?grab_instr_pos in Hdg; first lia.
      apply: (star_step _ _ _ _ _ _ Hs2); last by eapply gdyn_safe; [exact: Hdg| |pend].
      by rw /at_pc /R1 /x0 /=; apply: SR_grab Hdg _; lia. }
  have Henv1 : env_relW W' (List.rev args ++ L.cofix_env ρ defs) (comp_env_cofix #|defs| #|ids|)
                 (#|ids| + 1) FVT R1.
    by rw -Hlen; apply: (cofix_body_env _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcc HFV Huf Hcyc Hfa); pend.
  have Hcenv1 : cenv_ok (comp_env_cofix #|defs| #|ids|) (#|ids| + 1) 1.
    split; first by rw /= length_add_param /= Nat.add_0_r.
    move=> k pos /=; rw nth_add_param; case: Nat.ltb_spec => Hk; last by rw nth_error_nil.
    by move=> [<-]; lia.
  have Hwfb : wf_lamM md #|List.rev args ++ L.cofix_env ρ defs| b.
    rw length_app List.length_rev /L.cofix_env length_app L.length_cofix_vals Hlen.
    exact: wf_cofix_def Hwf Hd Hb.
  have Hmob : mode_ok md (List.rev args ++ L.cofix_env ρ defs).
    by rw /L.cofix_env; apply: (mode_ok_rev _ _ _ _ _ Hfa); apply: mode_ok_app (no_uinst_cofix_vals _ _ _) Hmo.
  have := IH W' HW md (comp_env_cofix #|defs| #|ids|) (#|ids| + 1) (cont_cofix #|ids|) body st st' FVT 1
    s2 R1 Hmob Hwfb Hcomp Hok Hpre Hfuns Hcenv1 Hm2 Henv1 Hinv (Nat.le_0_l _) ltac:(by []).
  rw /PostW /= => -[W1 [wr [s3 [HW1 [Hs3 [Hvr [Hinv1 Hm3]]]]]]].
  set σ3 := st_store s3 in Hinv1 Hm3.
  (* the cell after the body *)
  have Hl1 := wle_nth _ _ _ _ HW1 Hl.
  have [md3 [cl3 [lbls3 [FVT3 [fvs3 [tcs3 [l03 [lb3
      [Hcl3 [Hfa3 [Hcc3 [Hmo3 [Hwf3 [HFV3 [Huf3 [Hcyc3 [Hlb3 [Hat3 Hbl3]]]]]]]]]]]]]]]]]] :=
    cell_cofix_block _ _ _ _ _ _ _ Hinv1 Hl1.
  set clos3 := cofix_clos #|defs| l03 fvs3 tcs3 lb3 in Hat3.
  have [t3 [fs3 Hat3']] : exists t fs, cell_atom cl3 = Vblock t (clos3 :: fs).
    by case: Hat3 => [->|[r [w0 [-> _]]]]; eexists _, _.
  (* PUSH; PUSH; ACC 2 *)
  have [s4 [Hs4 Hm4]] := advance _ _ _ _ _ _ _ _ _ Hm3 erefl erefl.
  have [s5 [Hs5 Hm5]] := advance _ _ _ _ _ _ _ _ _ Hm4 erefl erefl.
  set R6 := mkRegs (SVal wr :: SVal wr :: sp1) (Vref l) clos x0 σ3.
  have [s6 [Hs6 Hm6]] := advance _ _ _ _ _ _ _ _ _ Hm5 erefl erefl.
  have {}Hm6 : matchk _ s6 R6 := Hm6.
  (* GETFIELD 2: the atom of the cell *)
  have [q6 [Es6 [Hd6 Hpl6]]] := matchk_dec _ _ _ _ _ Hm6 erefl erefl erefl.
  set q7 := (q6 + isize (emit_instr (Kfield 2)))%Z in Hd6 Hpl6.
  have Hst6 : star s6 (at_pc (Cpos q7) (set_accu R6 (Vblock t3 (clos3 :: fs3)))).
    rw Es6; apply: star_one; last by eapply gdyn_at; [exact: Hd6| |pend].
    by rw /at_pc /=; apply: SR_getfield Hd6 _; rw /= Hcl3 /= Hat3'.
  (* GETFIELD 0: the closure of the body *)
  have [Hd7 Hpl7] := ctrl_dec (Kfield 0) _ q7 _ erefl erefl erefl Hpl6.
  set q8 := (q7 + isize (emit_instr (Kfield 0)))%Z in Hd7 Hpl7.
  have Hst7 : star (at_pc (Cpos q7) (set_accu R6 (Vblock t3 (clos3 :: fs3))))
                   (at_pc (Cpos q8) (set_accu R6 clos3)).
    apply: star_one; last by eapply gdyn_at; [exact: Hd7| |pend].
    by rw /at_pc /=; apply: SR_getfield Hd7 _.
  (* MAKEBLOCK 2: the evaluated atom *)
  have [Hd8 Hpl8] := ctrl_dec (Kmakeblock 2 cofix_evaluated_tag) _ q8 _ erefl erefl erefl Hpl7.
  set q9 := (q8 + isize (emit_instr (Kmakeblock 2 cofix_evaluated_tag)))%Z in Hd8 Hpl8.
  set blk := Vblock atom_cofixevaluated_tag [clos3; wr].
  set R9 := mkRegs (SVal wr :: sp1) blk clos x0 σ3.
  have Hst8 : star (at_pc (Cpos q8) (set_accu R6 clos3)) (at_pc (Cpos q9) R9).
    apply: star_one; last by eapply gdyn_safe; [exact: Hd8| |pend].
    by rw /at_pc /=; apply: SR_makeblock Hd8 _ _.
  (* PUSH; ACC 2; SETFIELD 2 *)
  have Hm9 := code_at _ _ R9 Hpl8 ltac:(pend).
  have [s10 [Hs10 Hm10]] := advance _ _ _ _ _ _ _ _ _ Hm9 erefl erefl.
  set R11 := mkRegs (SVal blk :: SVal wr :: sp1) (Vref l) clos x0 σ3.
  have [s11 [Hs11 Hm11]] := advance _ _ _ _ _ _ _ _ _ Hm10 erefl erefl.
  have {}Hm11 : matchk _ s11 R11 := Hm11.
  have [q11 [Es11 [Hd11 Hpl11]]] := matchk_dec _ _ _ _ _ Hm11 erefl erefl erefl.
  set q12 := (q11 + isize (emit_instr (Ksetfield 2)))%Z in Hd11 Hpl11.
  set σ4 := firstn l σ3 ++ mkCell blk (cell_args cl3) :: skipn (S l) σ3.
  have Hset : set_atom σ3 l blk = Some σ4 by rw /set_atom Hcl3.
  set R12 := mkRegs (SVal wr :: sp1) (Vref l) clos x0 σ4.
  have Hst11 : star s11 (at_pc (Cpos q12) R12).
    rw Es11; apply: star_one; last by eapply gdyn_safe; [exact: Hd11| |pend].
    by rw /at_pc /=; apply: SR_setfield Hd11 Hset.
  (* ACC 0; RETURN *)
  have Hm12 := code_at _ _ R12 Hpl11 ltac:(pend).
  set R13 := mkRegs (SVal wr :: sp1) wr clos x0 σ4.
  have [s13 [Hs13 Hm13]] := advance _ _ _ _ _ _ _ _ _ Hm12 erefl erefl.
  have {}Hm13 : matchk _ s13 R13 := Hm13.
  have Hret := ret_exec _ _ _ _ [] rp (r_env R) (r_extra R) (r_sp R) Hm13 erefl
    ltac:(by exists (SVal wr :: SVal (Vref l) :: map SVal (cell_args cl)); split => //;
             rw /= length_map Hx0; split => //; lia) ltac:(by []).
  (* the store invariant after the update *)
  have Hinv4 : store_invW W1 σ4.
    have Hca : atom_clos blk = atom_clos (cell_atom cl3) by rw Hat3'.
    apply: (store_invW_set _ _ _ _ _ _ _ Hinv1 Hl1 Hcl3 Hca _ Hset).
    left; exists md3, ρ, defs, i, args, lbls3, FVT3, fvs3, tcs3, l03, lb3; do 9 (split => //).
    split; last exact: cofix_block_sto (sto_le_set _ _ _ _ _ Hcl3 Hca Hset) Hbl3.
    right; exists v, wr; split => //; split => //.
    exists ρ, defs, i, args, ty, bd, ids, b; do 3 (split => //); split; first lia.
    rw -Hlen firstn_all; exact: (eval_sl_ok G sl).1 _ _ _ Hev.
  (* the result is forced again *)
  have [W2 [ww [s' [HW2 [Hs' [Hvww [Hinv2 Es]]]]]]] :=
    IHf W1 (wle_trans _ _ _ HW HW1) rp (set_store (set_accu R wr) σ4) wr Hfp HpR Hvr erefl Hinv4.
  exists W2, ww, s'; split; first exact: wle_trans HW1 HW2.
  split; last by split.
  apply: (star_trans _ _ _ _ _ Hs1); apply: (star_trans _ _ _ _ _ Hs2).
  apply: (star_trans _ _ _ _ _ Hs3); apply: (star_trans _ _ _ _ _ Hs4).
  apply: (star_trans _ _ _ _ _ Hs5); apply: (star_trans _ _ _ _ _ Hs6).
  apply: (star_trans _ _ _ _ _ Hst6); apply: (star_trans _ _ _ _ _ Hst7).
  apply: (star_trans _ _ _ _ _ Hst8); apply: (star_trans _ _ _ _ _ Hs10).
  apply: (star_trans _ _ _ _ _ Hs11); apply: (star_trans _ _ _ _ _ Hst11).
  apply: (star_trans _ _ _ _ _ Hs13); apply: (star_trans _ _ _ _ _ Hret).
  exact: Hs'.
Qed.

(** ** Primitive integers *)

(** An integer literal: GETGLOBAL of the slot of [Const_uint i], whose
    value is the immediate of [i] ([Emit.value_of_const]). *)
Lemma sim_uint ρ i : P_evalA ρ (Luint i) (L.Vint i).
Proof.
move=> W' HW md r sz cont code st st' FV tt s R Hmd Hwf /= Hc Hok Hpre Hfuns Hcenv Hm Henv Hinv Hnp _.
apply bind_inv in Hc as [[] [st1 [_ Hc]]].
rw /compile_structured_constant in Hc.
apply bind_inv in Hc as [[] [st2 [_ Hc]]].
move: Hc => [Ec _]; subst code.
have [s' [Hs Hm']] := advance _ _ _ _ _ _ _ _ _ Hm erefl
  (erefl : sexec1 (Kconst (Const_uint i)) R = Some (set_accu R (value_of_const ge (Const_uint i)))).
apply: (finish_step _ _ _ _ _ _ _ Hs Hm' _ Hinv (npops_sp _ _ _ _ _ _ Henv Hnp)).
exact: vr_int.
Qed.

(** An L2 immediate is related to an L1 immediate only: a constant
    constructor or an integer. *)
Lemma vrel_imm V v w : vrelW V v w -> is_imm w -> L.is_imm v.
Proof.
case=> //= *; unfold block_val, accu_of, fixv in *;
  repeat match goal with H : context [Nat.ltb ?a ?b] |- _ => destruct (Nat.ltb a b) end;
  simpl in *; discriminate.
Qed.

(** No L1 value is related to a bare foreign value (only atoms carry
    one, as a field) or to a saved count [Vextra n] (only the stack words
    that MAKESWITCHBLOCK copies into a block are): CHECK<OP>INT63 is never
    stuck on its arguments ([is_opaque], Machine.v). *)
Lemma vrel_not_foreign V v w : vrelW V v w -> is_opaque w = false.
Proof.
case=> //= *; unfold block_val, accu_of, fixv in *;
  repeat match goal with |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb a b) end; done.
Qed.

(** No L1 value is related to a return address (only the stack words
    that MAKESWITCHBLOCK copies into a block are): the arguments of
    CHECK<OP>INT63 are not return addresses ([Dyn.dyn_instr]). *)
Lemma vrel_not_retaddr V v w cp : vrelW V v w -> w <> Vretaddr cp.
Proof.
case=> //= *; unfold block_val, accu_of, fixv in *;
  repeat match goal with |- context [Nat.ltb ?a ?b] => destruct (Nat.ltb a b) end; done.
Qed.

(** The dynamic condition of CHECK<OP>INT63 ([Dyn.dyn_instr]) on its
    arguments [w1] in [accu] and [w2] on the stack. *)
Lemma dyn_checkint63 V v1 v2 w1 w2 q op id sp env extra σ :
  decode c (Cpos q) = Some (Icheckint63 op id, (q + 2)%Z) -> vrelW V v1 w1 -> vrelW V v2 w2 ->
  Dyn.dyn c (at_pc (Cpos q) (mkRegs (SVal w2 :: sp) w1 env extra σ)).
Proof.
move=> Hd H1 H2 i p E. have E2 : decode c (Cpos q) = Some (i, p) by exact: E.
rw Hd in E2. case: E2 => <- _ /=.
split=> cp; first exact: vrel_not_retaddr H1.
move=> sp' [E3 _]. exact: vrel_not_retaddr H2 E3.
Qed.

(** The code of [Lprim kn op args] for an operation of [Icheckint63]
    ([prim_imm2]): the two arguments ([comp_args], the first one in
    [accu], the second one on the stack), then CHECK<OP>INT63 with the
    global data slot of [kn]. *)
Lemma prim_entry {md} V ρ kn op args vs r sz cont code st st' FV tt s R :
  prim_imm2 op ->
  eval_args_ok ρ args vs -> P_argsW V ρ args vs ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lprim kn op args) ->
  compile_lam (gmode md) r (Lprim kn op args) sz cont st = (code, st') -> fv_ok st ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
  cenv_ok r sz tt -> matchk code s R -> env_relW V ρ r sz FV R -> store_invW V (r_store R) ->
  exists V1 w1 w2 q id σ1 v1 v2, vs = [v1; v2] /\ wle V V1 /\ vrelW V1 v1 w1 /\ vrelW V1 v2 w2 /\
    store_invW V1 σ1 /\
    star s (at_pc (Cpos q) (mkRegs (SVal w2 :: r_sp R) w1 (r_env R) (r_extra R) σ1)) /\
    nth_error gd id = Some (ge_const_val ge kn) /\
    decode c (Cpos q) = Some (Icheckint63 op id, (q + 2)%Z) /\ placed (q + 2) (emit_code cont).
Proof.
move=> Hi Hargs IHargs Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi.
move: Hwf => /= /andP [/Nat.eqb_eq Hn Hwa].
have Hlen := eval_args_ok_length _ _ _ Hargs.
move: Hc => /= Hc; apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
cbv beta in Hc; rw comp_args_loop in Hc.
have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf [Hsi1 Hm1]]]]]]]] := IHargs md r _ 0 _ code st1 st' FV tt s R Hmd Hwa
  ltac:(by move=> E; move: Hn; rw E (prim_imm2_arity _ Hi)) Hc Hok1 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm
  ltac:(by rw Ed) Hsi erefl erefl.
rw /= in Hm1.
move: (st_store s1) Hsi1 Hm1 => σ1 Hsi1 Hm1.
have [q [Es1 Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm1 erefl.
subst s1.
move: Hpl => /placed_app [Hpl1 Hpl2].
have [id [Hid Hd]] := decode_checkint63 ge c gd lpos op _ q Hi Hpl1.
have Hl2 : #|vs| = 2 by rw -Hlen Hn (prim_imm2_arity _ Hi).
clear IHargs.
case: vs Hf Hargs Hlen Hl2 => [|v1 [|v2 [|v3 vs]]] Hf Hargs Hlen Hl2 //.
case: ws Hf Hm1 Hs1 => [|w2 [|w3 ws]] Hf Hm1 Hs1;
  inversion Hf as [|? ? ? ? Hv1 Hf2]; subst; inversion Hf2 as [|? ? ? ? Hv2 Hf3]; subst;
  try by inversion Hf3.
by exists V1, w, w2, q, id, σ1, v1, v2.
Qed.

(** The dynamic condition of CHECK<OP>INT63 for the ten other operations
    ([Dyn.dyn_instr]) on its arguments [w1] in [accu] and [ws] on the
    stack. *)
Lemma dyn_checkint63g V v1 vs w1 ws q op id sp env extra σ :
  decode c (Cpos q) = Some (Icheckint63g op id, (q + 2)%Z) -> #|vs| = prim_arity op - 1 ->
  vrelW V v1 w1 -> Forall2 (vrelW V) vs ws ->
  Dyn.dyn c (at_pc (Cpos q) (mkRegs (map SVal ws ++ sp) w1 env extra σ)).
Proof.
move=> Hd Hl H1 H2 i p E. have E2 : decode c (Cpos q) = Some (i, p) by exact: E.
rw Hd in E2. case: E2 => <- _ /=.
split=> cp; first exact: vrel_not_retaddr H1.
rw -Hl (Forall2_length H2) firstn_app length_map Nat.sub_diag firstn_O app_nil_r.
rw (_ : firstn #|ws| (map SVal ws) = map SVal ws); first by rw -(length_map SVal ws) firstn_all.
move=> /in_map_iff [w [[Ew] Hin]]; subst w.
have [v [_ Hv]] : exists v, In v vs /\ vrelW V v (Vretaddr cp).
{ elim: H2 Hin {Hl} => //= v w vs' ws' Hv _ IH [Ew|/IH [v' [Hin' Hv']]].
  - subst w. by exists v; split; [left|].
  - by exists v'; split; [right|]. }
exact: vrel_not_retaddr Hv erefl.
Qed.

(** The code of [Lprim kn op args] for the ten other operations: the
    [prim_arity op] arguments ([comp_args], the first one in [accu], the
    others on the stack), then CHECK<OP>INT63 ([Icheckint63g]). *)
Lemma prim_entry_g {md} V ρ kn op args vs r sz cont code st st' FV tt s R :
  ~~ prim_imm2 op ->
  eval_args_ok ρ args vs -> P_argsW V ρ args vs ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lprim kn op args) ->
  compile_lam (gmode md) r (Lprim kn op args) sz cont st = (code, st') -> fv_ok st ->
  is_prefix (rev (fv_rev (cs_fv st'))) FV -> Funs (cs_funs st') ->
  cenv_ok r sz tt -> matchk code s R -> env_relW V ρ r sz FV R -> store_invW V (r_store R) ->
  exists V1 w1 ws q id σ1 v1 vs', vs = v1 :: vs' /\ #|vs'| = prim_arity op - 1 /\ wle V V1 /\
    vrelW V1 v1 w1 /\ Forall2 (vrelW V1) vs' ws /\ store_invW V1 σ1 /\
    star s (at_pc (Cpos q) (mkRegs (map SVal ws ++ r_sp R) w1 (r_env R) (r_extra R) σ1)) /\
    nth_error gd id = Some (ge_const_val ge kn) /\
    decode c (Cpos q) = Some (Icheckint63g op id, (q + 2)%Z) /\ placed (q + 2) (emit_code cont).
Proof.
move=> Hi Hargs IHargs Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv Hsi.
rw /= in Hwf; move: Hwf => /andP [/Nat.eqb_eq Hn Hwa].
have Hlen := eval_args_ok_length _ _ _ Hargs.
have Hpos := prim_arity_pos op.
rw /= in Hc; apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
cbv beta in Hc; rw comp_args_loop in Hc.
have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf [Hsi1 Hm1]]]]]]]] := IHargs md r _ 0 _ code st1 st' FV tt s R Hmd Hwa
  ltac:(move=> E; rw E /= in Hn; lia) Hc Hok1 Hpre Hfuns ltac:(lia) ltac:(by rw Ed) Hm
  ltac:(by rw Ed) Hsi erefl erefl.
rw /= in Hm1.
move: (st_store s1) Hsi1 Hm1 => σ1 Hsi1 Hm1.
have [q [Es1 Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm1 erefl.
subst s1.
move: Hpl => /placed_app [Hpl1 Hpl2].
have [id [Hid Hd]] := decode_checkint63g ge c gd lpos op _ q Hi Hpl1.
clear IHargs.
case: vs Hf Hargs Hlen => [|v1 vs'] Hf Hargs Hlen; inversion Hf as [|? ? ? ? Hv1 Hf2]; subst.
exists V1, w, ws, q, id, σ1, v1, vs'. split; first done.
split; first by move: Hlen; rw Hn /= => ->; lia.
by do 6 (split => //).
Qed.

(** The ten other operations on integers ([Icheckint63g], [SR_checkint63g]):
    the result [prim_value r] is the immediate of the integer or the
    block of immediates of the carry or the pair, the L2 image of
    [L.value_of_prim_res r]. *)
Lemma sim_prim_g ρ kn op args xs r :
  ~~ prim_imm2 op ->
  eval_args_ok ρ args (map L.Vint xs) -> P_argsA ρ args (map L.Vint xs) ->
  prim_op_eval op xs = Some r ->
  P_evalA ρ (Lprim kn op args) (L.value_of_prim_res r).
Proof.
move=> Hi Hargs IHargs Hr V HV md r0 sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv
  Hsi Hnp _.
have [V1 [w1 [ws [q [id [σ1 [v1 [vs' [Evs [Hl [HV1 [Hv1 [Hvs [Hsi1 [Hs1 [Hid [Hd Hpl]]]]]]]]]]]]]]]]] :=
  prim_entry_g V ρ kn op args _ r0 sz cont code st st' FV tt s R Hi Hargs (IHargs V HV) Hmd Hwf Hc Hok Hpre
    Hfuns Hcenv Hm Henv Hsi.
clear Hargs IHargs.
case: xs Hr Evs => [|x xs] Hr //= [Ev1 Evs]. subst v1 vs'.
inversion Hv1; subst.
(* the stack arguments are the immediates of [xs] *)
have Hmap : forall xs ws, Forall2 (vrelW V1) (map L.Vint xs) ws -> ws = map Vint xs.
{ elim=> [|x' xs' IH] [|w ws'] H; inversion H as [|? ? ? ? Hw Hws]; subst => //.
  inversion Hw; subst. by rw (IH _ Hws). }
have Ews := Hmap _ _ Hvs. subst ws.
have Himm : imm_ints (Vint x :: map Vint xs) = Some (x :: xs).
{ have Himm' : forall l, imm_ints (map Vint l) = Some l.
  { elim=> // y l IH.
    rw (_ : imm_ints (map Vint (y :: l)) = option_map (cons y) (imm_ints (map Vint l))) //.
    by rw IH. }
  exact: (Himm' (x :: xs)). }
have Hpop : pop_vals (prim_arity op - 1) (map SVal (map Vint xs) ++ r_sp R) = Some (map Vint xs, r_sp R).
{ rw -Hl length_map -(length_map Vint xs). exact: pop_vals_map. }
set w := prim_value r.
apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q + 2)) (mkRegs (r_sp R) w (r_env R) (r_extra R) σ1))
          _ (mkRegs (r_sp R) w (r_env R) (r_extra R) σ1) HV1) => //.
  apply: (star_trans _ _ _ _ _ Hs1); apply: star_one; last by split; [exact: dyn_checkint63g Hd Hl Hv1 Hvs|pend].
  exact: SR_checkint63g Hd Hpop Himm Hr.
apply: finish; [at_code| |exact: Hsi1|exact: (npops_sp _ _ _ _ _ _ Henv Hnp)].
rw /w /=.
case: (r) => [i|[]|[]|[i|i]|[i j]] /=; try exact: vr_int.
all: try by match goal with |- vrelW _ (L.Vint ?i) (Vint ?z) =>
  have -> : z = i by vm_compute end; exact: vr_int.
(* a carry or a pair: a block of tag 1 or 2 of immediates *)
all: match goal with |- vrelW _ (L.Vblock ?t ?vs) (Vblock _ ?ws) =>
  refine (vr_block t vs ws _ _ _); [lia|done|by repeat constructor] end.
Qed.

(** The fallback of the ten other operations ([SR_checkint63g_apply]):
    APPLY<k+1> of the accumulator of [kn] to the arguments. *)
Lemma sim_prim_accu_g ρ kn op args vs :
  ~~ prim_imm2 op ->
  const_slots -> eval_args_ok ρ args vs -> P_argsA ρ args vs ->
  ~~ forallb L.is_imm vs -> G kn = Some BCconstant ->
  P_evalA ρ (Lprim kn op args) (L.Vaccu (L.Aconst kn) vs).
Proof.
move=> Hi Hcs Hargs IHargs Himm Hg V HV md r0 sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv
  Hm Henv Hsi Hnp _.
have [V1 [w1 [ws [q [id [σ1 [v1 [vs' [Evs [Hl [HV1 [Hv1 [Hvs [Hsi1 [Hs1 [Hid [Hd Hpl]]]]]]]]]]]]]]]]] :=
  prim_entry_g V ρ kn op args _ r0 sz cont code st st' FV tt s R Hi Hargs (IHargs V HV) Hmd Hwf Hc Hok Hpre
    Hfuns Hcenv Hm Henv Hsi.
subst vs.
(* some argument word is not an immediate *)
have Hall : forall vs ws, Forall2 (vrelW V1) vs ws -> imm_ints ws <> None -> forallb L.is_imm vs.
{ move=> vs0 ws0; elim=> //= v w vs1 ws1 Hv _ IH.
  case: w Hv; try by move=> > _ H; exfalso; apply: H.
  move=> i Hv H. rw (vrel_imm _ _ _ Hv erefl) IH //= => E; apply: H.
  by rw (_ : imm_ints (Vint i :: ws1) = option_map (cons i) (imm_ints ws1)) // E. }
have Hni : imm_ints (w1 :: ws) = None.
{ case E: imm_ints => [xs|] //. move: Himm.
  by rw (Hall _ _ (Forall2_cons _ _ Hv1 Hvs)) // E. }
(* nor a foreign value: [vrel] never relates an L1 value to one *)
have Hnf : ~~ existsb is_opaque (w1 :: ws).
{ rw /= (vrel_not_foreign _ _ _ Hv1) /=.
  by elim: Hvs {Hl} => //= v w vs1 ws1 Hv _; rw (vrel_not_foreign _ _ _ Hv). }
have Hlw : #|ws| = prim_arity op - 1 by rw -(Forall2_length Hvs).
have Hpop : pop_vals (prim_arity op - 1) (map SVal ws ++ r_sp R) = Some (ws, r_sp R).
{ rw -Hlw. exact: pop_vals_map. }
(* the global data of [kn]: the accumulator of the constant *)
have Eg := (Hcs kn).2.1 Hg.
set a := atom_id (ge_const_key ge kn) in Eg.
rw Eg in Hid.
set R1 := mkRegs (r_sp R) (accu_of a (w1 :: ws)) (r_env R) (r_extra R) σ1.
apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q + 2)) R1) _ R1 HV1) => //.
  apply: (star_trans _ _ _ _ _ Hs1).
  (* the call: APPLY<k+1> on the accumulator, i.e. ACCUMULATE *)
  have Hent : step_rel c gd (at_pc (Cpos q) (mkRegs (map SVal ws ++ r_sp R) w1 (r_env R) (r_extra R) σ1))
      (Continue (entry (accu_of a []) (accu_of a []) (w1 :: ws)
                       (frame (Cpos (q + 2)) (r_env R) (r_extra R) ++ r_sp R) σ1)).
    rw /entry /at_pc (_ : #|w1 :: ws| - 1 = prim_arity op - 1) /=; first by rw /= -Hlw; lia.
    eapply SR_checkint63g_apply; [exact Hd|exact Hpop|exact Hni|exact Hnf|exact Hid|reflexivity].
  have Hca := arelW_not_cofix _ _ _ (@ar_const V1 kn).
  have Hn := accu_entry (accu_of a []) [a] (w1 :: ws) (Cpos (q + 2)) (r_env R) (r_extra R) (r_sp R) σ1
    ltac:(discriminate) Hca.
  have Hva : vrelW V1 (L.Vaccu (L.Aconst kn) []) (accu_of a []).
    by apply: vr_accu; [exact: ar_const|constructor].
  apply: (star_step _ _ _ _ _ Hent (norm_gstar (W:=V1) _ _ _ _ _ _ _ Hva Hn)).
  by split; [exact: dyn_checkint63g Hd Hl Hv1 Hvs|pend].
apply: finish; [at_code| |exact: Hsi1|exact: (npops_sp _ _ _ _ _ _ Henv Hnp)].
apply: vr_accu; first exact: ar_const.
by apply: Forall2_vrelU; constructor.
Qed.

(** An operation on two integers: the arguments in [accu] and [sp[0]]
    ([comp_args]), both immediates, then the computing branch of
    CHECK<OP>INT63 ([SR_checkint63]); its result [prim_exec op] on the
    immediates of the arguments is the immediate of the result
    (booleans and comparisons are the immediates of the constant
    constructors). *)
Lemma sim_prim ρ kn op args xs r :
  eval_args_ok ρ args (map L.Vint xs) -> P_argsA ρ args (map L.Vint xs) ->
  prim_op_eval op xs = Some r ->
  P_evalA ρ (Lprim kn op args) (L.value_of_prim_res r).
Proof.
case Hi: (prim_imm2 op); last by apply: sim_prim_g; rw Hi.
move=> Hargs IHargs Hr V HV md r0 sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv Hm Henv
  Hsi Hnp _.
have [V1 [w1 [w2 [q [id [σ1 [v1 [v2 [Evs [HV1 [Hv1 [Hv2 [Hsi1 [Hs1 [Hid [Hd Hpl]]]]]]]]]]]]]]]] :=
  prim_entry V ρ kn op args _ r0 sz cont code st st' FV tt s R Hi Hargs (IHargs V HV) Hmd Hwf Hc Hok Hpre
    Hfuns Hcenv Hm Henv Hsi.
clear Hargs IHargs.
move: Hr; case: xs Evs => [|x [|y [|z zs]]] //= [Ev1 Ev2]; rw (prim_imm2_arity _ Hi) /= => -[<-].
subst v1 v2.
inversion Hv1; subst. inversion Hv2; subst.
set w := Vint (prim_exec op x y).
apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q + 2)) (mkRegs (r_sp R) w (r_env R) (r_extra R) σ1))
          _ (mkRegs (r_sp R) w (r_env R) (r_extra R) σ1) HV1) => //.
  apply: (star_trans _ _ _ _ _ Hs1); apply: star_one; last by split; [exact: dyn_checkint63 Hd Hv1 Hv2|pend].
  exact: SR_checkint63 Hd erefl.
apply: finish; [at_code| |exact: Hsi1|exact: (npops_sp _ _ _ _ _ _ Henv Hnp)].
rw /w /prim_exec /=.
have := prim_op_eval2_imm2 op x y Hi.
case: (prim_op_eval2 op x y) => [i|[]|[]|c0|p0] //= _; first exact: vr_int.
all: by match goal with |- vrelW _ (L.Vint ?i) (Vint ?z) =>
  have -> : z = i by vm_compute end; exact: vr_int.
Qed.

(** An operation on arguments that are not all immediates: the fallback
    of CHECK<OP>INT63 ([SR_checkint63_apply]) pushes [accu] and applies
    the global data of [kn], the accumulator of the constant (as in
    [sim_const_accu]), to the two arguments. Its argument values are not
    immediates, or the L1 value is stuck ([L.eval_prim_accu] requires
    some non-immediate argument, and [vrel] relates exactly the L1
    immediates [L.Vint] to L2 immediates). *)
Lemma sim_prim_accu ρ kn op args vs :
  const_slots -> eval_args_ok ρ args vs -> P_argsA ρ args vs ->
  ~~ forallb L.is_imm vs -> G kn = Some BCconstant ->
  P_evalA ρ (Lprim kn op args) (L.Vaccu (L.Aconst kn) vs).
Proof.
case Hi: (prim_imm2 op); last by apply: sim_prim_accu_g; rw Hi.
move=> Hcs Hargs IHargs Himm Hg V HV md r0 sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv
  Hm Henv Hsi Hnp _.
have [V1 [w1 [w2 [q [id [σ1 [v1 [v2 [Evs [HV1 [Hv1 [Hv2 [Hsi1 [Hs1 [Hid [Hd Hpl]]]]]]]]]]]]]]]] :=
  prim_entry V ρ kn op args _ r0 sz cont code st st' FV tt s R Hi Hargs (IHargs V HV) Hmd Hwf Hc Hok Hpre
    Hfuns Hcenv Hm Henv Hsi.
subst vs.
(* some argument word is not an immediate *)
have Hni : ~~ (is_imm w1 && is_imm w2).
{ apply/negP => /andP [/(vrel_imm _ _ _ Hv1) H1 /(vrel_imm _ _ _ Hv2) H2].
  by move: Himm; rw /= H1 H2. }
(* nor a foreign value: [vrel] never relates an L1 value to one *)
have Hnf : ~~ (is_opaque w1 || is_opaque w2).
{ by rw (vrel_not_foreign _ _ _ Hv1) (vrel_not_foreign _ _ _ Hv2). }
(* the global data of [kn]: the accumulator of the constant *)
have Eg := (Hcs kn).2.1 Hg.
set a := atom_id (ge_const_key ge kn) in Eg.
rw Eg in Hid.
set R1 := mkRegs (r_sp R) (accu_of a [w1; w2]) (r_env R) (r_extra R) σ1.
apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q + 2)) R1) _ R1 HV1) => //.
  apply: (star_trans _ _ _ _ _ Hs1).
  (* the call: APPLY2 on the accumulator, i.e. ACCUMULATE *)
  have Hent : step_rel c gd (at_pc (Cpos q) (mkRegs (SVal w2 :: r_sp R) w1 (r_env R) (r_extra R) σ1))
      (Continue (entry (accu_of a []) (accu_of a []) [w1; w2]
                       (frame (Cpos (q + 2)) (r_env R) (r_extra R) ++ r_sp R) σ1)).
    rw /entry /at_pc /=.
    eapply SR_checkint63_apply; [exact Hd|exact Hni|exact Hnf|exact Hid|reflexivity].
  have Hca := arelW_not_cofix _ _ _ (@ar_const V1 kn).
  have Hn := accu_entry (accu_of a []) [a] [w1; w2] (Cpos (q + 2)) (r_env R) (r_extra R) (r_sp R) σ1
    ltac:(discriminate) Hca.
  have Hva : vrelW V1 (L.Vaccu (L.Aconst kn) []) (accu_of a []).
    by apply: vr_accu; [exact: ar_const|constructor].
  apply: (star_step _ _ _ _ _ Hent (norm_gstar (W:=V1) _ _ _ _ _ _ _ Hva Hn)).
  by split; [exact: dyn_checkint63 Hd Hv1 Hv2|pend].
apply: finish; [at_code| |exact: Hsi1|exact: (npops_sp _ _ _ _ _ _ Henv Hnp)].
apply: vr_accu; first exact: ar_const.
by constructor; [left; exact: Hv1|constructor; [left; exact: Hv2|constructor]].
Qed.

(** The elements of a constant array literal ([as_value]) are the
    values of its blob. *)
Lemma as_value_vrel W0 md n ρ args cs vs :
  as_value args = Some cs -> forallb (wf_lamM md n) args -> eval_args_ok ρ args vs ->
  Forall2 (vrelW W0) vs (map value_of_sconst cs).
Proof using.
elim: args cs vs => [|a args IH] cs vs /=.
  by case=> <- _ Hv; inversion Hv; constructor.
move=> + /andP [Hwa Hwas] Hv; inversion Hv as [|? ? ? v vs' Hav Hvs]; subst; clear Hv.
case: a Hwa Hav => //= [t|sc|i] Hwa Hav; case Er: (as_value args) => [cs'|] //= [<-] /=;
  (constructor; [inversion Hav; subst|exact: IH Er Hwas Hvs]).
- exact: (vrel_sconst W0 (SCint t) Hwa).
- exact: (vrel_sconst W0 sc Hwa).
- exact: (vrel_sconst W0 (SCuint i) isT).
Qed.

(** The VM's [Is_accu] test of the OCaml calls (the closure tag) is true
    only on the words of closure-like values ([L.is_closure_val]). *)
Lemma vrel_is_accu V v w : vrelW V v w -> is_accu w -> L.is_closure_val v.
Proof using.
case=> //= t vs ws _ _ _; rw /block_val /last_non_constant_constructor_tag.
by case: (Nat.ltb_spec t 245) => Ht; rw /is_accu /= /closure_tag // => /Z.eqb_eq; lia.
Qed.

Lemma existsb_is_accu V n vs ws :
  Forall2 (vrelW V) vs ws -> existsb is_accu (firstn n ws) -> existsb L.is_closure_val (firstn n vs).
Proof using.
elim: n vs ws => [|n IH] vs ws Hf //=; case: Hf => //= v w vs' ws' Hv Hf.
by case/orP => [/(vrel_is_accu _ _ _ Hv) ->|/(IH _ _ Hf) ->]; rw ?orbT.
Qed.

(** Conversely, on a closure-like value that is neither the bare function
    [i > 0] of a block of fixpoints (an [Infix_tag] pointer) nor a slot. *)
Lemma vrel_closure_is_accu V v w :
  vrelW V v w -> L.is_closure_val v -> (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) ->
  ~ slot sl v -> is_accu w.
Proof using.
case=> // [md ρ' defs i lbls FVT fvs tcs _ _ _ _ _ _ Hi _|n cps env j p q Hn _ _ _ _ _ []];
  last by exists n.
rw /fixv /is_accu.
by case: i Hi => [|i] Hi //; case: (Hi ρ' defs i).
Qed.

Lemma existsb_closure_is_accu V n vs ws :
  Forall2 (vrelW V) vs ws -> existsb L.is_closure_val (firstn n vs) ->
  Forall (fun v => (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) /\ ~ slot sl v) (firstn n vs) ->
  existsb is_accu (firstn n ws).
Proof using.
elim: n vs ws => [|n IH] vs ws Hf //=; case: Hf => //= v w vs' ws' Hv Hf.
move=> + /Forall_cons_iff [[Hfx Hsl] Hall].
case/orP => [Hc|Hc]; first by rw (vrel_closure_is_accu _ _ _ Hv Hc Hfx Hsl).
by rw (IH _ _ Hf Hc Hall) orbT.
Qed.

(** The words that CHECKCAMLCALL* tests ([Dyn.ccall_tst]): those of
    values that are neither the bare function [i > 0] of a block of
    fixpoints nor a slot. *)
Lemma vrel_ccall_tst V v w :
  vrelW V v w -> (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) -> ~ slot sl v -> Dyn.ccall_tst w.
Proof using.
case=> //= [t vs ws _ Hne Hf|md ρ' defs [|i] lbls FVT fvs tcs _ _ _ _ _ Hi|n cps env j p q Hn _ _ _ _ []] //.
- have Hws : ws <> [] by case: Hf Hne.
  rw /block_val /last_non_constant_constructor_tag.
  case: Nat.ltb_spec => Ht /=; split => //; lia.
- by case: (Hi ρ' defs i).
- by exists n.
Qed.

Lemma ccall_tst_firstn V n vs ws :
  Forall2 (vrelW V) vs ws ->
  Forall (fun v => (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) /\ ~ slot sl v) (firstn n vs) ->
  Forall Dyn.ccall_tst (firstn n ws).
Proof using.
elim: n vs ws => [|n IH] vs ws Hf //=; case: Hf => //= v w vs' ws' Hv Hf.
move=> /Forall_cons_iff [[Hfx Hsl] Hall].
by constructor; [exact: vrel_ccall_tst Hv Hfx Hsl|exact: IH Hf Hall].
Qed.

Lemma not_closure_firstn n vs :
  ~~ existsb L.is_closure_val (firstn n vs) ->
  Forall (fun v => (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) /\ ~ slot sl v) (firstn n vs).
Proof using.
move=> /negP H; apply/Forall_forall => v Hin; split.
- move=> ρ' defs i E; subst v; apply: H; apply/existsb_exists; by exists (L.Vfix ρ' defs (S i) []).
- move=> [k [E _]]; subst v; apply: H; apply/existsb_exists; by exists (L.Vaccu (L.Arel k) []).
Qed.

(** The OCaml function of an operation on the words of its arguments: a
    word related to the result. *)
Lemma arr_exec_vrel V op vs ws r :
  Forall2 (vrelW V) vs ws -> ArrOps.arr_eval L.val_int L.val_arr op vs = Some r ->
  exists w, PrimArray.arr_exec op ws = Some w /\ vrelW V (L.value_of_arr_res r) w.
Proof using.
have Hint : forall v w i, vrelW V v w -> L.val_int v = Some i -> w = Vint i.
  by move=> v w i Hv; case: v Hv => // i' Hv [<-]; inversion Hv.
have Harr : forall v w l d, vrelW V v w -> L.val_arr v = Some (l, d) ->
    exists l' d', w = Varray l' d' /\ Forall2 (vrelW V) l l' /\ vrelW V d d'.
  by move=> v w l d Hv; case: v Hv => // l0 d0 Hv [<- <-]; inversion Hv; subst; eexists _, _.
have Hnth : forall l l' d d' n, Forall2 (vrelW V) l l' -> vrelW V d d' ->
    vrelW V (nth n l d) (nth n l' d').
  by move=> l l' d d' n Hl Hd; elim: Hl n => [|x x' l0 l0' Hx _ IH] [|n] //=.
have Hset : forall l l' e e' n, Forall2 (vrelW V) l l' -> vrelW V e e' ->
    Forall2 (vrelW V) (ArrOps.list_set l n e) (ArrOps.list_set l' n e').
  move=> l l' e e' n Hl He; elim: Hl n => [|x x' l0 l0' Hx Hl IH] [|n] //=; by constructor.
case: op; case: vs => [|v1 [|v2 [|v3 [|v4 vs]]]] Hf //=;
  inversion Hf as [|? w1 ? ws1 Hv1 Hf1]; subst; try (inversion Hf1 as [|? w2 ? ws2 Hv2 Hf2]; subst);
  try (inversion Hf2 as [|? w3 ? ws3 Hv3 Hf3]; subst); try (inversion Hf3; subst).
- case E1: (L.val_int v1) => [n|] // [<-]; rw (Hint _ _ _ Hv1 E1) /PrimArray.arr_exec /=.
  eexists; split; first reflexivity.
  apply: vr_array => //; rw /ArrOps.arr_make; elim: (ArrOps.trunc_size n) => /= [|k IH]; by constructor.
- case E1: (L.val_arr v1) => [[l d]|] //; case E2: (L.val_int v2) => [i|] // [<-].
  have [l' [d' [-> [Hl Hd]]]] := Harr _ _ _ _ Hv1 E1; rw (Hint _ _ _ Hv2 E2) /PrimArray.arr_exec /=.
  by eexists; split; first reflexivity; exact: Hnth.
- case E1: (L.val_arr v1) => [[l d]|] // [<-].
  have [l' [d' [-> [Hl Hd]]]] := Harr _ _ _ _ Hv1 E1; rw /PrimArray.arr_exec /=.
  by eexists; split; first reflexivity.
- case E1: (L.val_arr v1) => [[l d]|] //; case E2: (L.val_int v2) => [i|] // [<-].
  have [l' [d' [-> [Hl Hd]]]] := Harr _ _ _ _ Hv1 E1; rw (Hint _ _ _ Hv2 E2) /PrimArray.arr_exec /=.
  by eexists; split; first reflexivity; apply: vr_array => //; exact: Hset.
- case E1: (L.val_arr v1) => [[l d]|] // [<-].
  have [l' [d' [-> [Hl Hd]]]] := Harr _ _ _ _ Hv1 E1; rw /PrimArray.arr_exec /=.
  by eexists; split; first reflexivity; apply: vr_array.
- case E1: (L.val_arr v1) => [[l d]|] // [<-].
  have [l' [d' [-> [Hl Hd]]]] := Harr _ _ _ _ Hv1 E1; rw /PrimArray.arr_exec /= /ArrOps.arr_length (Forall2_length Hl).
  by eexists; split; first reflexivity; exact: vr_int.
Qed.

(** The array cases of the simulation. *)
Lemma sim_parray ρ args def vs vd :
  eval_args_ok ρ args vs -> P_argsA ρ args vs ->
  eval_ok ρ def vd -> P_evalA ρ def vd ->
  P_evalA ρ (Lparray args def) (L.Varr vs vd).
Proof using.
move=> Hargs IHargs Hdef IHd V HV md r sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv
  Hm Henv Hsi Hnp _.
move: Hwf => /= /andP [Hwa Hwd].
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
rw /= in Hc; apply bind_inv in Hc as [[] [st1 [E1 Hc]]].
have [_ Hok1] := mono_set_max_stack_size _ _ _ _ E1 Hok.
case Eav: (as_value args) Hc => [cs|] Hc.
- (* constant elements: the blob of the global data, the two blocks, then
     the copy, whose argument is not an accumulator *)
  apply bind_inv in Hc as [lbl [st2 [E2 Hc]]].
  apply bind_inv in Hc as [[] [st3 [E3 Hc]]].
  apply bind_inv in Hc as [[] [st4 [E4 Hc]]].
  apply bind_inv in Hc as [c1 [st5 [E5 Hc]]].
  have [_ Hok2] := mono_new_label _ _ _ E2 Hok1.
  have [_ Hok3] := mono_set_max_stack_size _ _ _ _ E3 Hok2.
  have [_ Hok4] := mono_set_max_stack_size _ _ _ _ E4 Hok3.
  move: E5; rw /compile_structured_constant => E5.
  apply bind_inv in E5 as [[] [st6 [E6 E7]]]; case: E7 => Ec1 Est5; subst c1 st5.
  have [_ Hok5] := mono_set_max_stack_size _ _ _ _ E6 Hok4.
  have := IHd V HV md r sz _ code st6 st' FV tt s R Hmd Hwd Hc Hok5 Hpre Hfuns Hcenv Hm Henv Hsi
    ltac:(exact: npops0) (tail_ret_none (Kpush :: _) sz erefl).
  rw {1}/PostW /= => -[V1 [wd [s1 [HV1 [Hs1 [Hvd [Hsi1 Hm1]]]]]]].
  have [s2 [Hs2 Hm2]] := advance ge c gd lpos _ _ _ _ _ Hm1 erefl erefl.
  have [s3 [Hs3 Hm3]] := advance ge c gd lpos _ _ _ _ _ Hm2 erefl erefl.
  have [q1 [Eq1 [Hd1 Hpl1]]] := matchk_dec _ _ _ _ _ Hm3 erefl erefl erefl.
  subst s3.
  move: (st_store s1) Hsi1 Hm1 Hm2 Hs3 Hd1 Hpl1 => σ1 Hsi1 Hm1 Hm2 Hs3 Hd1 Hpl1.
  set B := value_of_const ge (Const_blob cs) in Hs3.
  set R4 := mkRegs (r_sp R) (Vblock 0 [B; wd]) (r_env R) (r_extra R) σ1.
  have [q2 [Eq2 [Hd2 Hpl2]]] :=
    matchk_dec _ _ _ _ _ (code_at _ _ R4 Hpl1 ltac:(pend)) erefl erefl erefl.
  set R5 := mkRegs (r_sp R) (Vblock 0 [Vblock 0 [B; wd]]) (r_env R) (r_extra R) σ1.
  have [q3 [Eq3 [El3 Hm5]]] := matchk_label _ _ _ _ _ _ _ _ (code_at _ _ R5 Hpl2 ltac:(pend)).
  have [q4 [Eq4 Hpl4]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm5 erefl.
  move: Hpl4 => /placed_app [Hpl4 Hpl5].
  have [id [Hid Hd4]] := decode_camlcall ge c gd lpos _ _ q4 Hpl4.
  set R6 := mkRegs (r_sp R) (Varray (map value_of_sconst cs) wd) (r_env R) (r_extra R) σ1.
  clear Hm1 Hm2 Hm3.
  apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q4 + 3)) R6) _ R6 HV1) => //; last first.
    apply: finish; [by apply: matchk_at Hpl5 _; pend| |exact: Hsi1|exact: Hnps].
    by apply: vr_array; [exact: as_value_vrel Eav Hwa Hargs|].
  apply: (star_trans _ _ _ _ _ Hs1); apply: (star_trans _ _ _ _ _ Hs2).
  apply: (star_trans _ _ _ _ _ Hs3).
  clear Hc E1 E2 E3 E4 E6 Hok Hok1 Hok2 Hok3 Hok4 Hok5 Hpl1 Hpl2 Hm5 Hpl4 Hpl5 IHd IHargs Hdef Hpre
    Hfuns.
  apply: (star_step _ _ _ (at_pc (Cpos q2) R4)); last gsafe.
    by rw -Eq2 /at_pc /= -/B; apply: (SR_makeblock _ _ _ _ _ _ _ 1 _ _ [wd]) => //; exact: Hd1.
  apply: (star_step _ _ _ (at_pc (Cpos q4) R5)); last gsafe.
    by rw -Eq4 /at_pc /=; apply: (SR_makeblock _ _ _ _ _ _ _ 0 _ _ []) => //; exact: Hd2.
  apply: star_one; last by (eapply gdyn_at; [exact: Hd4| |pend]) => ys sp' _ /=; repeat constructor.
  rw /at_pc /=; eapply SR_camlcall;
    [exact: Hd4|reflexivity|reflexivity|exact: Hid|reflexivity|reflexivity].
- (* the elements, the three blocks; the handle is adopted ([Imkparray]) *)
  apply bind_inv in Hc as [[] [st2 [E2 Hc]]].
  apply bind_inv in Hc as [[] [st3 [E3 Hc]]].
  apply bind_inv in Hc as [c1 [st4 [E4 Hc]]].
  have Hne : args <> [] by move=> E; rw E in Eav.
  have Hlen := eval_args_ok_length _ _ _ Hargs.
  move: E4; rw (_ : (#|args| =? 0) = false); first by apply/Nat.eqb_neq => /length_zero_iff_nil.
  rw comp_args_loop => E4.
  have [_ Hok2] := mono_set_max_stack_size _ _ _ _ E2 Hok1.
  have [_ Hok3] := mono_set_max_stack_size _ _ _ _ E3 Hok2.
  have [Hle4 Hok4] := mono_args_loop (compile_lam (gmode md) r) _ 0 args _
    (fun a d c _ => compile_lam_mono _ r a d c) _ _ _ E4 Hok3.
  have [Hle5 _] := compile_lam_mono _ _ _ _ _ _ _ _ Hc Hok4.
  have := IHd V HV md r sz _ code st4 st' FV tt s R Hmd Hwd Hc Hok4 Hpre Hfuns Hcenv Hm Henv Hsi
    ltac:(exact: npops0) (tail_ret_none (Kpush :: _) sz erefl).
  rw {1}/PostW /= => -[V1 [wd [s1 [HV1 [Hs1 [Hvd [Hsi1 Hm1]]]]]]].
  have [s2 [Hs2 Hm2]] := advance ge c gd lpos _ _ _ _ _ Hm1 erefl erefl.
  move: (st_store s1) Hsi1 Hm1 Hm2 => σ1 Hsi1 Hm1 Hm2.
  set R2 := set_sp _ _ in Hm2.
  have Henv2 : env_relW V1 ρ r (sz + 1) FV R2.
    by apply: (env_rel_push (W:=V1) _ _ _ _ R R2 [SVal wd] _ Hcenv erefl erefl (le_n _)
                (env_relW_mono _ _ _ _ _ _ _ HV1 Henv)).
  clear Hm1 Hc E1 E2 E3 IHd Hdef.
  have Ed : S sz + (#|args| - 1) - (0 + #|args| - 1) = sz + 1 by lia.
  have [V2 [w [ws [s3 [HV2 [Hs3 [Hf [Hsi3 Hm3]]]]]]]] :=
    IHargs V1 (wle_trans _ _ _ HV HV1) md r _ 0 _ c1 st3 st4 FV (tt + 1) s2 R2 Hmd Hwa Hne E4 Hok3
      (prefix_le _ _ _ Hle5 Hpre) (funs_le _ _ Hle5 Hfuns) ltac:(lia)
      ltac:(by rw Ed; exact: cenv_ok_push Hcenv) Hm2 ltac:(by rw Ed) Hsi1 erefl isT.
  rw /= in Hm3.
  move: (st_store s3) Hsi3 Hm3 => σ3 Hsi3 Hm3.
  have Hk : #|args| = S #|ws| by rw Hlen (Forall2_length Hf).
  have [q1 [Eq1 [Hd1 Hpl1]]] := matchk_dec _ _ _ _ _ Hm3 erefl erefl erefl.
  subst s3.
  set R7 := mkRegs (SVal wd :: r_sp R) (Vblock 0 (w :: ws)) (r_env R) (r_extra R) σ3.
  have [q2 [Eq2 [Hd2 Hpl2]]] :=
    matchk_dec _ _ _ _ _ (code_at _ _ R7 Hpl1 ltac:(pend)) erefl erefl erefl.
  set R8 := mkRegs (r_sp R) (Vblock 0 [Vblock 0 (w :: ws); wd]) (r_env R) (r_extra R) σ3.
  have [q3 [Eq3 [Hd3 Hpl3]]] :=
    matchk_dec _ _ _ _ _ (code_at _ _ R8 Hpl2 ltac:(pend)) erefl erefl erefl.
  set R9 := mkRegs (r_sp R) (Varray (w :: ws) wd) (r_env R) (r_extra R) σ3.
  apply: (PostW_pre_regs V V2 _ _ _ (at_pc (Cpos (q3 + isize (emit_instr Kmkparray))) R9) _ R9
            (wle_trans _ _ _ HV1 HV2)) => //; last first.
    apply: finish; [by apply: matchk_at Hpl3 _; pend| |exact: Hsi3|exact: Hnps].
    by apply: vr_array; [exact: Hf|exact: vrelW_mono HV2 Hvd].
  clear Hm3 Hpl1 Hpl2 Hpl3 E4 Hm2.
  apply: (star_trans _ _ _ _ _ Hs1); apply: (star_trans _ _ _ _ _ Hs2);
    apply: (star_trans _ _ _ _ _ Hs3).
  apply: (star_step _ _ _ (at_pc (Cpos q2) R7)); last gsafe.
    rw -Eq2 /at_pc; move: Hd1; rw Hk => Hd1.
    by eapply SR_makeblock; [exact: Hd1|done|exact: pop_vals_map].
  apply: (star_step _ _ _ (at_pc (Cpos q3) R8)); last gsafe.
    by rw -Eq3 /at_pc; eapply SR_makeblock; [exact: Hd2|done|exact: (pop_vals_map [wd] _)].
  apply: star_one; last gsafe.
  by rw /at_pc /=; apply: SR_mkparray Hd3.
Qed.

Lemma sim_camlprim ρ kn u op p args vs r :
  eval_args_ok ρ args vs -> P_argsA ρ args vs ->
  ~~ existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
  ArrOps.arr_eval L.val_int L.val_arr op vs = Some r ->
  P_evalA ρ (Lcamlprim kn u op (p :: args)) (L.value_of_arr_res r).
Proof using.
move=> Hargs IHargs Hnc Hev V HV md r0 sz cont code st st' FV tt s R Hmd Hwf Hc Hok Hpre Hfuns Hcenv
  Hm Henv Hsi Hnp _.
move: Hwf => /= /andP [/andP [/Nat.eqb_eq Hn /andP [Hwp Hwa]] _].
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
have Hlen := eval_args_ok_length _ _ _ Hargs.
rw /= in Hc.
apply bind_inv in Hc as [[] [st0 [E0 Hc]]].
apply bind_inv in Hc as [[jump cont1] [st1 [E1 Hc]]].
apply bind_inv in Hc as [lbl [st2 [E2 Hc]]].
apply bind_inv in Hc as [cg [st3 [E3 Hc]]].
apply bind_inv in Hc as [cp [st4 [E4 Hc]]].
apply bind_inv in Hc as [[] [st5 [E5 Hc]]].
have [_ Hok0] := mono_set_max_stack_size _ _ _ _ E0 Hok.
have [_ Hok1] := mono_make_branch _ _ _ _ E1 Hok0.
have [_ Hok2] := mono_new_label _ _ _ E2 Hok1.
have [_ Hok3] : st_le st2 st3 /\ fv_ok st3.
  move: E3; rw /compile_get_global; case: u => [|l u'] E3.
    by apply: (mono_bind _ _ (mono_set_max_stack_size _) (fun _ => mono_ret _)) E3 Hok2.
  by apply: (mono_compile_constant _ _ _ _ [] _ _ _ _ _ _ E3 Hok2).
have [_ Hok4] := compile_lam_mono _ _ _ _ _ _ _ _ E4 Hok3.
have [_ Hok5] := mono_push_fun _ _ _ _ E5 Hok4.
have Hne : args <> [] by move=> E; move: Hn; rw E; case: (op).
cbv beta in Hc; rw comp_args_loop in Hc.
have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf [Hsi1 Hm1]]]]]]]] :=
  IHargs V HV md r0 _ 0 _ code st5 st' FV tt s R Hmd Hwa Hne Hc Hok5 Hpre Hfuns ltac:(lia)
    ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl erefl.
rw /= in Hm1.
move: (st_store s1) Hsi1 Hm1 => σ1 Hsi1 Hm1.
have [q [Es1 Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm1 erefl.
subst s1.
move: Hpl => /placed_app [Hpl1 Hpl2].
have [id [Hid Hd]] := decode_camlcall ge c gd lpos _ _ q Hpl1.
have Hpl3 : placed (q + 3) (emit_code cont).
  move: Hpl2; rw (_ : isize (emit_instr (Kcamlprim op lbl)) = 3%Z); first by case: (op).
  clear Hm1 Hc E3 E4 E5 Hm.
  case: (make_branch_spec _ _ _ _ _ E1) => [[k [_ [-> _]]]|[l [c' [_ [Ec1 Hc']]]]] //.
  by case: Hc' => [-> //|<-]; rw Ec1 emit_code_step /= => -[].
clear Hm1 Hc E3 E4 E5 Hm IHargs Hpl1 Hpl2.
have [w' [Hx Hw']] := arr_exec_vrel _ _ _ _ _ Hf Hev.
have Hk : #|ws| = PrimArray.camlcall_nargs (PrimArray.camlcall_of_arr_op op) - 1.
  by rw PrimArray.camlcall_nargs_op -Hn Hlen (Forall2_length Hf) /=; lia.
have Hna : existsb is_accu
    (firstn (PrimArray.camlcall_ntested (PrimArray.camlcall_of_arr_op op)) (w :: ws)) = false.
  apply/negP => /(existsb_is_accu _ _ _ _ Hf).
  rw (_ : PrimArray.camlcall_ntested _ = L.arr_ntested op); first by case: (op).
  by move/negP: Hnc.
set R1 := mkRegs (r_sp R) w' (r_env R) (r_extra R) σ1.
apply: (PostW_pre_regs V V1 _ _ _ (at_pc (Cpos (q + 3)) R1) _ R1 HV1) => //; last first.
  by apply: finish; [by apply: matchk_at Hpl3 _; pend|exact: Hw'|exact: Hsi1|exact: Hnps].
apply: (star_trans _ _ _ _ _ Hs1); apply: star_one; last first.
  (eapply gdyn_at; [exact: Hd| |pend]) => ys sp' /=.
  rw -Hk pop_vals_map => -[<- _].
  apply: ccall_tst_firstn Hf _.
  rw (_ : PrimArray.camlcall_ntested _ = L.arr_ntested op); first by case: (op).
  exact: not_closure_firstn Hnc.
rw /at_pc /=; eapply SR_camlcall;
  [exact: Hd|rw -Hk; exact: pop_vals_map|exact: Hna|exact: Hid|by rw PrimArray.camlcall_nargs_op|
   exact: Hx].
Qed.

(** The call of an accumulator with arguments on more arguments. *)
Lemma appn_accu_args V a args wa vs ws :
  wle W V -> vrelW V (L.Vaccu a args) wa -> Forall2 (vrelU V) vs ws -> vs <> [] ->
  forall σ, store_invW V σ ->
  forall extras ra e x rest, (extras <> [] -> is_fun (L.Vaccu a (args ++ vs))) ->
    exists V2 w' s3, wle V V2 /\
      star (entry wa wa (ws ++ extras) (frame ra e x ++ rest) σ) s3 /\
      retrelW V2 extras (L.Vaccu a (args ++ vs)) w' /\
      done_retW V2 (L.Vaccu a (args ++ vs)) w' extras ra e x rest s3.
Proof using.
move=> HV Hva Hf Hne σ Hsi extras ra e x rest Hfx.
have Hwne : ws <> [] by move=> E; subst ws; apply: Hne; apply/length_zero_iff_nil; exact: Forall2_length Hf.
have [s2 Hn2] := norm_entry (W:=V) _ _ wa (ws ++ extras) ra e x rest σ Hva ltac:(done)
  ltac:(by case: (ws) Hwne) Hsi.
have [V2 [w' [s3 [HV2 [Hs3 [Hvw Hd3]]]]]] :=
  sim_apply_accuU a args vs Hne V HV wa ws extras ra e x rest wa σ s2 (or_introl Hva) Hf Hfx Hsi Hn2.
exists V2, w', s3; split => //; split => //.
exact: star_trans (norm_gstar (W:=V) _ _ _ _ _ _ _ Hva Hn2) Hs3.
Qed.

Lemma sim_camlprim_accu ρ kn u u' op p args vp vs :
  const_slots ->
  eval_ok ρ p vp -> P_evalA ρ p vp -> eval_args_ok ρ args vs -> P_argsA ρ args vs ->
  existsb L.is_closure_val (firstn (L.arr_ntested op) vs) ->
  Forall (fun v => (forall ρ' defs i, v <> L.Vfix ρ' defs (S i) []) /\ ~ slot sl v)
    (firstn (L.arr_ntested op) vs) ->
  u <> [] -> G kn = Some BCconstant -> L.inst_eval (L.cur_inst ρ) u = Some u' ->
  P_evalA ρ (Lcamlprim kn u op (p :: args)) (L.Vaccu (L.Aconst kn) (L.Vuinst u' :: vp :: vs)).
Proof using GG.
move=> Hcs Hp IHp Hargs IHargs Hex Hall Hu Hg Hi V HV md r0 sz cont code st st' FV tt s R Hmd Hwf Hc
  Hok Hpre Hfuns Hcenv Hm Henv Hsi Hnp _.
move: Hwf => /= /andP [/andP [/Nat.eqb_eq Hn /andP [Hwp Hwa]] Hwu].
have Hnps := npops_sp _ _ _ _ _ _ Henv Hnp.
have Hlen := eval_args_ok_length _ _ _ Hargs.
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
case: u Hu Hi Hwu E3 => [//|l0 u] _ Hi Hwu E3.
move: E3; rw /compile_get_global => E3.
have [L3 Hok3] := mono_compile_constant _ _ _ _ [] _ _ (fun _ H => match H with end) _ _ _ E3 Hok2.
have [L4 Hok4] := compile_lam_mono _ _ _ _ _ _ _ _ E4 Hok3.
have [L5 Hok5] := mono_push_fun _ _ _ _ E5 Hok4.
have Hne : args <> [] by move=> E; move: Hn; rw E; case: (op).
cbv beta in Hc; rw comp_args_loop in Hc.
have [L6 _] := mono_args_loop (compile_lam (gmode md) r0) _ 0 args _
  (fun a d c _ => compile_lam_mono _ r0 a d c) _ _ _ Hc Hok5.
(* the arguments, then the jump of CHECKCAMLCALL to the fallback code *)
have Ed : sz + (#|args| - 1) - (0 + #|args| - 1) = sz by lia.
have [V1 [w [ws [s1 [HV1 [Hs1 [Hf [Hsi1 Hm1]]]]]]]] :=
  IHargs V HV md r0 _ 0 _ code st5 st' FV tt s R Hmd Hwa Hne Hc Hok5 Hpre Hfuns ltac:(lia)
    ltac:(by rw Ed) Hm ltac:(by rw Ed) Hsi erefl erefl.
rw /= in Hm1.
move: (st_store s1) Hsi1 Hm1 => σ1 Hsi1 Hm1.
have [q [Es1 Hpl]] := matchk_ctrl _ _ _ _ _ _ _ _ Hm1 erefl.
subst s1.
move: Hpl => /placed_app [Hpl1 Hpl2].
have [id [Hid Hd]] := decode_camlcall ge c gd lpos _ _ q Hpl1.
move: Hpl2; rw (_ : isize (emit_instr (Kcamlprim op lbl)) = 3%Z); first by case: (op).
move=> Hpl2.
have Hk : #|ws| = PrimArray.camlcall_nargs (PrimArray.camlcall_of_arr_op op) - 1.
  by rw PrimArray.camlcall_nargs_op -Hn Hlen (Forall2_length Hf) /=; lia.
have Hya : existsb is_accu
    (firstn (PrimArray.camlcall_ntested (PrimArray.camlcall_of_arr_op op)) (w :: ws)) = true.
  rw (_ : PrimArray.camlcall_ntested _ = L.arr_ntested op); first by case: (op).
  exact: existsb_closure_is_accu Hf Hex Hall.
have Hin : In (Klabel lbl :: Kpush :: cp) (cs_funs st').
  have [_ [[fs Efs] _]] := L6; rw Efs; apply/in_or_app; right.
  by move: E5; rw /push_fun => -[<-]; left.
have [q0 Hpl0] := Funs_In Hfuns Hin.
move: Hpl0; rw emit_code_step /= => -[Hq0 Hpl0].
clear Hm1 Hc Hm IHargs Hpl1.
have Hnw : S #|ws| = ArrOps.arr_nargs op by rw -Hn Hlen (Forall2_length Hf).
set Rj := mkRegs (map SVal ws ++ r_sp R) w (r_env R) (r_extra R) σ1.
have Hsj : star s (at_pc (Cpos q0) Rj).
  apply: (star_trans _ _ _ _ _ Hs1); apply: star_one; last first.
    (eapply gdyn_at; [exact: Hd| |pend]) => ys sp' /=.
    rw -Hk pop_vals_map => -[<- _].
    apply: ccall_tst_firstn Hf _.
    by rw (_ : PrimArray.camlcall_ntested _ = L.arr_ntested op); first by case: (op).
  rw /at_pc /= -Hq0; eapply SR_camlcall_accu; [exact: Hd|rw -Hk; exact: pop_vals_map|exact: Hya].
(* the fallback code: push, the type parameter, push *)
have [s2 [Hs2 Hm2]] := advance ge c gd lpos _ _ _ _ _ (code_at _ _ Rj Hpl0 ltac:(pend)) erefl erefl.
set R2 := set_sp _ _ in Hm2.
have Henv2 : env_relW V1 ρ r0 (sz + ArrOps.arr_nargs op) FV R2.
  rw -Hnw (_ : S #|ws| = #|map SVal (w :: ws)|); first by rw /= length_map.
  apply: (env_rel_push (W:=V1) _ _ _ _ R R2 _ _ Hcenv _ erefl (le_n _)
            (env_relW_mono _ _ _ _ _ _ _ HV1 Henv)).
  done.
have L46 := st_le_trans _ _ _ L5 L6.
have := IHp V1 (wle_trans _ _ _ HV HV1) md r0 _ _ cp st3 st4 FV (tt + ArrOps.arr_nargs op) s2 R2 Hmd
  Hwp E4 Hok3 (prefix_le _ _ _ L46 Hpre) (funs_le _ _ L46 Hfuns) (cenv_ok_push _ _ _ _ Hcenv) Hm2
  Henv2 Hsi1 ltac:(exact: npops0) (tail_ret_none (Kpush :: _) _ erefl).
rw {1}/PostW /= => -[V2 [wp [s3 [HV2 [Hs3 [Hvp [Hsi3 Hm3]]]]]]].
have [s4 [Hs4 Hm4]] := advance ge c gd lpos _ _ _ _ _ Hm3 erefl erefl.
move: (st_store s3) Hsi3 Hm3 Hm4 => σ3 Hsi3 Hm3 Hm4.
clear Hm3 Hm2 IHp E4.
(* the instance, the global value of [kn], APPLY1 *)
move: E3; rw /compile_constant => E3.
apply bind_inv in E3 as [[] [st6 [E6 E3]]].
move: E3; rw /comp_app /= => E3.
apply bind_inv in E3 as [cf [st7 [Ec E3]]]; case: Ec => Ecf Est; subst cf st7.
have [_ Hok6] := mono_set_max_stack_size _ _ _ _ E6 Hok2.
set R3 := mkRegs (SVal wp :: SVal w :: map SVal ws ++ r_sp R) wp (r_env R) (r_extra R) σ3.
have Henv3 : env_relW V2 ρ r0 (sz + S (ArrOps.arr_nargs op)) FV R3.
  rw (_ : sz + S (ArrOps.arr_nargs op) = sz + ArrOps.arr_nargs op + #|[SVal wp]|);
    first by rw /=; lia.
  apply: (env_rel_push (W:=V2) _ _ _ _ R2 R3 [SVal wp] _
            (cenv_ok_push _ _ _ (ArrOps.arr_nargs op) Hcenv)).
  1-3: done.
  exact: (env_relW_mono _ _ _ _ _ _ _ HV2 Henv2).
have Hcl : isB md \/ l0 :: u <> [] by right.
have [s5 [Hs5 Hm5]] := const_inst_prefix _ _ _ _ _ R3 _ _ _ _ _ _ _ _ Hmd Hcl Henv3.2.2.2.2 Hok6 E3
  (prefix_le _ _ _ (st_le_trans _ _ _ L4 L46) Hpre) Hi Hm4.
clear Hm4 E3 E6 E5 E0 E2 L0 L1 L2 L3 L4 L5 L6 L46 Hok Hok0 Hok1 Hok2 Hok3 Hok4 Hok5 Hok6 Hin Hpl0
  Hpre Hfuns Ed.
set wa := ge_const_val ge kn in Hm5.
have HV02 := wle_trans _ _ _ HV (wle_trans _ _ _ HV1 HV2).
have Hva : vrelW V2 (L.Vaccu (L.Aconst kn) []) wa.
  by rw /wa ((Hcs kn).2.1 Hg); apply: vr_accu; [exact: ar_const|constructor].
have [cpa Ewf] := vrel_code_val (W:=V2) _ _ Hva ltac:(done).
have Happ := app1_accu V2 _ wa (inst_val u') (L.Vuinst u') cpa HV02 Hva
  (or_intror (ex_intro _ u' (conj erefl erefl))) Ewf _ Hsi3.
have Hp3 : pops_ok [Kshort_apply (S (ArrOps.arr_nargs op)); branch_instr jump] R3.
  by move: Henv => [[_ He] _]; rw /pops_ok /= length_app length_map; lia.
have := app1_post V2 _ _ s5 s5 R3 wa (inst_val u') cpa Ewf Hp3 Happ (star_refl _ _ _) Hm5.
rw {1}/PostW /= => -[V3 [w3 [s6 [HV3 [Hs6 [Hv3 [Hsi6 Hm6]]]]]]].
clear Hm5 Happ.
(* APPLY<1 + nargs> of that accumulator *)
have Ha4 : S (ArrOps.arr_nargs op) <= 4 by case: (op) => /=; lia.
move: (st_store s6) Hsi6 Hm6 => σ6 Hsi6 Hm6.
have [q6 [Eq6 [Hd6 Hpl6]]] := matchk_dec _ _ _ _ _ Hm6 erefl erefl
  ltac:(by apply/andP; split; apply/Nat.leb_le; lia).
subst s6.
set p6 := (q6 + isize (emit_instr (Kshort_apply (S (ArrOps.arr_nargs op)))))%Z in Hd6 Hpl6.
have HV03 := wle_trans _ _ _ HV02 HV3.
have Hf3 : Forall2 (vrelU V3) (vp :: vs) (wp :: w :: ws).
  apply: Forall2_vrelU; constructor; first exact: vrelW_mono HV3 Hvp.
  exact: Forall2_vrelW_mono _ _ _ _ (wle_trans _ _ _ HV2 HV3) Hf.
clear Hm6.
have [cp3 Ewf3] := vrel_code_val (W:=V3) _ _ Hv3 ltac:(done).
have [V4 [w4 [s7 [HV4 [Hs7 [Hv4 [Es7 Hsi7]]]]]]] :=
  appn_accu_args V3 (L.Aconst kn) [L.Vuinst u'] w3 (vp :: vs) (wp :: w :: ws) HV03 Hv3 Hf3
    ltac:(discriminate) _ Hsi6 [] (Cpos p6) (r_env R) (r_extra R) (r_sp R) ltac:(done).
move: (st_store s7) Es7 Hsi7 => σ7 Es7 Hsi7; subst s7.
set R7 := mkRegs (r_sp R) w4 (r_env R) (r_extra R) σ7.
have Hs7' : star s (at_pc (Cpos p6) R7).
  apply: (star_trans _ _ _ _ _ Hsj); apply: (star_trans _ _ _ _ _ Hs2);
    apply: (star_trans _ _ _ _ _ Hs3).
  apply: (star_trans _ _ _ _ _ Hs4); apply: (star_trans _ _ _ _ _ Hs5);
    apply: (star_trans _ _ _ _ _ Hs6).
  apply: (star_step _ _ _ _ _ _ Hs7); last gsafe.
  rw /entry Ewf3 app_nil_r /at_pc /=.
  have Hpv : pop_vals (S (ArrOps.arr_nargs op)) (SVal wp :: SVal w :: map SVal ws ++ r_sp R) =
      Some (wp :: w :: ws, r_sp R) by rw -Hnw; exact: (pop_vals_map (wp :: w :: ws) _).
  rw (_ : S #|ws| = S (ArrOps.arr_nargs op) - 1); first lia.
  exact: SR_apply_short Hd6 Hpv Ewf3.
clear Hs1 Hsj Hs2 Hs3 Hs4 Hs5 Hs6 Hs7 Hd Hya Hk Hid Henv2 Henv3 Hp3 Hd6 Hf3 Hf Hva Ewf Ewf3 Hcl
  Hwu Hi.
have HV4' : wle V V4 := wle_trans _ _ _ HV1 (wle_trans _ _ _ HV2 (wle_trans _ _ _ HV3 HV4)).
have Hrp : rpend off R7 by move: Henv => [[_ He] _]; rw /rpend /=; lia.
(* the end of the fallback code: RETURN, or BRANCH to the continuation *)
case: (make_branch_spec _ _ _ _ _ E1) => [[k [Ebr [Ec1 Hrd]]]|[l [c' [Ebr [Ec1 Hc']]]]];
  subst jump.
- apply: (PostW_pre_regs V V4 _ _ _ (at_pc (Cpos p6) R7) _ R7 HV4' Hs7') => //.
  have Hp7 : pops_ok [Kreturn k] R7 by move: Henv => [[_ He] _]; rw /pops_ok /=; lia.
  have := finish (W:=V4) [Kreturn k] _ R7 _ (code_at _ _ R7 Hpl6 Hrp) Hv4 Hsi7 Hp7.
  by rw /PostW Hrd.
- have Hpll : placed (lpos l) (emit_code cont).
    move: Hpl2; rw Ec1 emit_code_step /= => -[Hl Hpl']; rw Hl.
    by case: Hc' => [<-|<- //]; rw Ec1 emit_code_step /=.
  have [Hd7 _] := decode_instr ge c gd lpos (Kbranch l) _ p6 [] erefl erefl Hpl6.
  apply: (PostW_pre_regs V V4 _ _ _ (at_pc (Cpos (lpos l)) R7) _ R7 HV4') => //.
    apply: (star_trans _ _ _ _ _ Hs7'); apply: star_one; last gsafe.
    by rw /at_pc /=; apply: SR_branch Hd7.
  exact: (finish (W:=V4) cont _ R7 _ (code_at _ _ R7 Hpll Hrp) Hv4 Hsi7 Hnps).
Qed.

(** The simulation, by induction on the evaluation. *)
Theorem sim_sl :
  const_slots ->
  (forall ρ t v, eval_sl sl ρ t v -> P_evalA ρ t v) /\
  (forall ρ ts vs, eval_args_sl sl ρ ts vs -> P_argsA ρ ts vs) /\
  (forall f vs v, apply_sl sl f vs v -> P_applyA f vs v) /\
  (forall v w, force_sl sl v w -> P_forceA v w).
Proof.
move=> Hcs.
suff H : (forall ρ t v, eval_sl sl ρ t v -> P_evalA ρ t v /\ P_headA ρ t v) /\
  (forall ρ ts vs, eval_args_sl sl ρ ts vs -> P_argsA ρ ts vs) /\
  (forall f vs v, apply_sl sl f vs v -> P_applyA f vs v) /\
  (forall v w, force_sl sl v w -> P_forceA v w).
  by case: H => H1 H2; split => // ρ t v /H1 [].
apply: (eval_sl_all_mut G sl (fun ρ t v _ => P_evalA ρ t v /\ P_headA ρ t v)
  (fun ρ ts vs _ => P_argsA ρ ts vs)
  (fun f vs v _ => P_applyA f vs v) (fun v w _ => P_forceA v w)).
all: intros; repeat match goal with H : _ /\ P_headA _ _ _ |- _ => destruct H end.
all: try match goal with |- _ /\ P_headA _ _ _ =>
  split; last first;
  [ move=> kn0 u0 mask0 b0 u1 E0 Hu0 Hg0 Hi0;
    first [ discriminate E0
          | by case: E0 => ? ?; subst; first [done | congruence]
          | case: E0 => ? ?; subst;
            match goal with
            | Hg : G _ = Some (BCdefined_poly _ _ _), Hi : L.inst_eval _ _ = Some _ |- _ =>
                rw Hg in Hg0; rw Hi in Hi0; case: Hg0 => ? ?; case: Hi0 => ?; subst;
                split; [exact: (proj1 (eval_sl_ok G sl) _ _ _ ltac:(eassumption))|done]
            end ]
  | ] end.
all: first [ by eapply sim_force_cofix; eauto | idtac ]; repeat match goal with
  | E : eval_sl _ ?ρ ?t _, H : P_evalA ?ρ ?t _ |- _ =>
      move: (proj1 (eval_sl_ok G sl) _ _ _ E) => ?; clear E
  | E : eval_args_sl _ _ _ _ |- _ => move: (proj1 (proj2 (eval_sl_ok G sl)) _ _ _ E) => ?; clear E
  | E : apply_sl _ _ _ _ |- _ => move: (proj2 (proj2 (eval_sl_ok G sl)) _ _ _ E) => ?; clear E
  | E : force_sl _ _ _ |- _ => clear E
  end; first
  [ by eapply sim_rel; eauto | by eapply sim_lam; eauto | by eapply sim_app_gen; eauto
  | by eapply sim_int; eauto | by eapply sim_makeblock; eauto | by eapply sim_case_int; eauto
  | by eapply sim_case_block; eauto | by eapply sim_case_accu; eauto
  | by eapply sim_sort; eauto | by eapply sim_ind; eauto | by eapply sim_prod; eauto
  | by eapply sim_let; eauto | by eapply sim_val; eauto
  | by eapply sim_args_nil; eauto | by eapply sim_args_cons; eauto
  | by eapply sim_apply_exact; eauto | by eapply sim_apply_partial; eauto
  | by eapply sim_apply_over; eauto | by eapply sim_apply_accu; eauto
  | by eapply sim_fix; eauto
  | by eapply sim_proj; eauto | by eapply sim_proj_accu; eauto
  | by eapply sim_apply_fix_partial; eauto | by eapply sim_apply_fix_accu; eauto
  | by eapply sim_apply_fix_exact; eauto | by eapply sim_apply_fix_grab; eauto
  | by eapply sim_apply_fix_over; eauto
  | by eapply sim_const; eauto | by eapply sim_const_accu; eauto
  | by eapply sim_uint; eauto | by eapply sim_prim; eauto | by eapply sim_prim_accu; eauto
  | by eapply sim_cofix; eauto | by eapply sim_case_cofix_int; eauto
  | by eapply sim_case_cofix_block; eauto | by eapply sim_case_cofix_accu; eauto
  | by eapply sim_proj_cofix; eauto | by eapply sim_proj_cofix_accu; eauto
  | by eapply sim_apply_cofix; eauto | by eapply sim_force_done; eauto
  | by eapply sim_force_cofix; eauto
  | by eapply sim_sort_inst; eauto | by eapply sim_ind_inst; eauto
  | by eapply sim_const_inst; eauto | by eapply sim_const_accu_inst; eauto
  | by eapply sim_parray; eauto | by eapply sim_camlprim; eauto
  | by eapply sim_camlprim_accu; eauto ].
Qed.

End Rel.

Arguments pargs_length {ge R md ρ vs ws}.
Arguments pargs_app {ge R md ρ vs0 ws0 vs ws}.
Arguments pargs_app_inv {ge R md ρ vs1 vs2 ws}.

(** [pend], for the files that use the simulation. *)
Ltac pend :=
  pend_subst;
  repeat match goal with
  | H : env_relW _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as [H _]; regs_in H
  | H : pops_ok _ _ |- _ => destruct H as [_ H]; regs_in H
  | H : stack_shape _ _ _ _ _ _ _ |- _ => destruct H as [? [? [? ?]]]
  end; pend_core.

(** Without slots, there is no copy of a block of fixpoints. *)
Lemma slots_code_noslot c k n cps : slots_code c noslot k n cps -> n = 0.
Proof. case=> _ H. case: n H => // n H. by have [p [q [_ [_ []]]]] := H 0 ltac:(lia). Qed.

(** The simulation for [eval_ok], with no slot: in a world [W] in which
    the global data are as the loader leaves them ([const_slotsW]), from
    a store that satisfies the invariant of [W] (hypothesis of
    [P_evalW]), the compiled code of [t] computes a value related to [v]
    in a larger world, and the store it leaves satisfies the invariant of
    that world. *)
Theorem sim {off} ge c gd lpos ak G {UB : ctable_univs_bounded G} {GG : ge_global ge} W :
  const_slotsW ge c gd lpos ak noslot G W ->
  (forall ρ t v, eval_ok G ρ t v -> P_evalW (off:=off) ge c gd lpos ak noslot G W ρ t v) /\
  (forall ρ ts vs, eval_args_ok G ρ ts vs -> P_argsW (off:=off) ge c gd lpos ak noslot G W ρ ts vs) /\
  (forall f vs v, apply_ok G f vs v -> P_applyW (off:=off) ge c gd lpos ak noslot G W f vs v) /\
  (forall v w, force_ok G v w -> P_forceW (off:=off) ge c gd lpos ak noslot G W v w).
Proof.
move=> Hcs; have [H1 [H2 [H3 H4]]] := sim_sl (off:=off) ge c gd lpos ak noslot G W Hcs.
have Hr : wle W W by exact: wle_refl.
split; [|split; [|split]].
- move=> ρ t v /(proj1 (eval_ok_sl G)) H; exact: (H1 _ _ _ H W Hr).
- move=> ρ ts vs /(proj1 (proj2 (eval_ok_sl G))) H; exact: (H2 _ _ _ H W Hr).
- move=> f vs v /(proj2 (proj2 (eval_ok_sl G))) H; exact: (H3 _ _ _ H W Hr).
- move=> v w /(force_ok_sl G) H; exact: (H4 _ _ H W Hr).
Qed.
