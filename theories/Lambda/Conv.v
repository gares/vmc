(** * L1: the VM conversion test ([vconv.ml]) and its soundness

    ** The port

    [conv_val], [conv_whd], [conv_fun], [conv_atom], [conv_stack] and
    [conv_args] below follow [Vconv.conv_val], [conv_whd], [conv_fun],
    [conv_atom], [conv_stack] and [conv_arguments] (rocq/kernel/vconv.ml),
    on the L1 values of Eval.v. They are inductive relations ("conversion
    derivations") rather than functions: the re-entries into the machine
    that [vconv.ml] performs ([Vm.apply_whd], [Vm.decompose_vfun2],
    [Vm.type_of_switch], [Vm.branch_of_switch]) are L1 evaluations, given as
    [eval]/[apply] premises; a derivation exists exactly when the VM's test
    terminates with "convertible" (partial correctness, as the main
    theorem). The depth [k] is the [k] of [vconv.ml]: the number of
    binders crossed, and the next fresh variable is the accumulator of the
    level [k] ([Vmvalues.val_of_rel k]).

    - Weak head normal forms: [whd_accu] is [Vmvalues.whd_accu]. An
      accumulator is decomposed into its head atom (a variable [Arel], a sort
      [Asort] or an inductive type [Aind]) and a stack of zippers, innermost
      first: [Zapp args] for the arguments, [Zswitch] for a match stuck on
      the accumulator below it. A product is the block [Vblock 0 [vd; vc]]
      ([Vprod]), a closure is [Vfun], an integer is [Vconst].
    - [conv_whd] has the cases of [Vconv.conv_whd], in the same order:
      products (domains, then codomains with [conv_fun]); two closures
      ([conv_fun]); two integers (equal); two blocks (same tag, same size,
      fields left to right); two accumulators ([conv_atom]); eta on the fly
      when exactly one side is a closure: both sides are applied to the fresh
      variable [k] ([apply_whd]) and compared at depth [k + 1]; applying a
      block or an integer is not defined (the VM's [assert false]), so there
      is no derivation.
    - [conv_fun] is [decompose_vfun2]: both closures are applied to
      [min n1 n2] fresh variables and the results are compared.
    - [conv_atom]: inductive types are compared by name and their stacks by
      shape ([compare_stack]) and contents ([conv_stack]); variables (the
      [RelKey] case of [Aid]) by level; constants (the [ConstKey] case) by
      name; sorts with [compare_sort Σ pb],
      PCUIC's own comparison of sorts for the problem [pb], ignoring the
      stacks, as [sort_cmp_universes pb] does.
    - [conv_stack] compares the zippers innermost first: arguments with
      [conv_args]; matches by [check_switch] (the tables of constructor tags
      and arities, [rtbl]), then the return types ([type_of_switch]: the
      return-type code is run in the switch's environment) with [conv_val],
      then the branches ([branch_of_switch]: for each constructor, in
      declaration order, the match is run on the constructor applied to
      fresh variables, [branch_arg], and the results are compared at depth
      [k + arity]).

    ** Deviations from vconv.ml

    - {b Physical equality.} [conv_val], [conv_fun] and [conv_arguments]
      first test [v1 == v2] (pointer equality) and answer "convertible"
      without looking further. L1 values have no identity, so the shortcut is
      not modelled. On the fragment it never changes the answer: the two
      sides are evaluated separately, so they can only share the
      accumulators of free variables and the global sorts and inductive
      types ([Const_sort], [Const_ind]), on which the full comparison also
      succeeds ([Arel]: equal levels; [Asort]: [compare_sort] is reflexive;
      [Aind]: equal names). Making this argument formal needs heap identity,
      i.e. the L1–L2 relation.
    - {b Order of the fresh variables.} [decompose_vfun2] passes the fresh
      variables [k + m - 1, ..., k] in application order
      ([Vm.mkrel_vstack]); here they are [k, ..., k + m - 1] (the order of
      [branch_arg]). Both sides receive the same variables and levels are
      only tested for equality, so this is a consistent renaming of the
      fresh variables.
    - {b Universes.} The conversion problem [pb] of [vconv.ml] (CONV or
      CUMUL, MetaRocq's [conv_pb]: [Conv] or [Cumul]) is the first index
      of [conv_val], [conv_whd], [conv_fun] and [conv_atom], and is passed
      exactly where [vconv.ml] passes it: from [conv_val] to [conv_whd];
      to the codomains of two products ([cw_prod], [conv_fun pb]; the
      domains are compared for [Conv]); to [conv_atom] ([cw_accu]), which
      uses it for sorts only ([ca_sort]); from [conv_fun] to the
      comparison of the bodies ([cf_fun]). Everything else is [Conv]: two
      closures ([cw_fun]), eta on the fly ([cw_eta]), the fields of
      blocks, stacks, arguments, fixpoints, the return types and branches
      of matches ([conv_stack], [conv_args], [conv_fix] and
      [conv_branches] have no [pb]). Sorts are compared with
      [compare_sort Σ pb] ([eq_sort] or [leq_sort], checked against the
      constraints of [Σ]; the kernel's universe state and its
      [check]/[fail] callbacks are abstracted by this relation). A
      universe instance is the value [Vuinst u], passed as the first
      argument of a polymorphic constant or sort ([Vuniv_level] upstream):
      [whd_accu] reads [Asort s] applied to [Vuinst u] as the instantiated
      sort ([Vmvalues.whd_accu], [whd_sort]), and two polymorphic
      constants compare their instances for equality in the constraints
      ([convert_instances ~flex:false], [ca_const_inst]) and then the
      other arguments ([conv_arguments ~from:1]); so do two inductive
      types applied to their instances ([ca_ind_inst]: [convert_inductives]
      of a non-cumulative inductive type, the only ones of the fragment,
      is [convert_instances ~flex:false]). [Vconv.vm_conv]
      first tests the two terms syntactically ([Constr.leq_constr_univs]
      for CUMUL, [eq_constr_univs] for CONV) and answers "convertible"
      without running the VM when the test succeeds; this pre-check is
      not modelled, which is harmless for soundness: it only accepts terms
      that are equal up to the universe constraints, hence related by
      [pbη pb], and the theorems are about the answers of the VM's test.
    - {b [branch_arg] after the upstream fix.} [branch_arg] mirrors
      [Vmvalues.branch_arg] after rocq-prover/rocq PR #22811 (issue #22760;
      in Rocq 9.3.1 and 9.4): Rocq 9.3.0 gives the arguments of constructors
      with extended tags (≥ 245 non-constant constructors) levels off by one;
      the trusted-base assumption that the OCaml conversion agrees with this
      model needs that fix, which the target, Rocq 9.3.1, has (on 9.3.0 it
      would need inductive types with fewer than 245 non-constant
      constructors).
    - {b Cofixpoints.} [conv_whd] compares two cofixpoints ([cw_cofix]:
      the VM's [Vcofix (cf, _, None)] / [Vcofix (cf, _, Some args)],
      vconv.ml:87-90; both unapplied, or applied to the same number of
      arguments) with [conv_cofix], then the arguments. [conv_cofix]
      ([ccofix], vconv.ml:214-222) is [check_cofix] (the same cofixpoint
      [i] of blocks with the same number of cofixpoints) and
      [reduce_cofix] (vm.ml:99-107): the types run in the environment of
      the block, and the bodies obtained as [Vmvalues.mk_cofix_body] does:
      the closure of the body [j], with the cofixpoints of the block
      replaced by the fresh variables [k .. k + n - 1], applied to ONE
      argument, a fresh accumulator "self" (the accumulator a forcing
      would update). The code of a body takes this accumulator and then
      its parameters, so the result is a closure (GRAB's partial
      application) for a body with parameters, and the value of the body
      for a body without ([cofix_body_val]). Types are compared at depth
      [k], bodies by [conv_val] at depth [k + n]. The memoised result of
      a forced cofixpoint is ignored by the VM's [whd_val] (vmvalues.ml:
      326-339), as here. Checked against vconv.ml, vmvalues.ml and vm.ml
      of Rocq 9.3.1; deviations:
      + the update of the self accumulator by the code of a body
        ([cont_cofix], vmbytegen.ml) is not modelled: nothing reads it
        (L1 has no memoisation, Eval.v);
      + the pointer-equality shortcut of [conv_cofix] ([cf1 == cf2]) is
        not modelled, as for fixpoints;
      + a cofixpoint compared with a closure is applied to a fresh
        variable ([cw_eta]; [apply_whd] runs ACCUMULATE on it, with no
        bound): [apply] is stuck when the cofixpoint already has the
        arguments of its body ([apply_cofix], Eval.v), which typing
        excludes (such a cofixpoint has an inductive type, a closure a
        product type). The relation is larger than the VM's test on this
        ill-typed pair: [cw_eta_cofix] relates a closure and such a
        cofixpoint ([cofix_sat]) with no premise, whatever the VM answers
        on the cofixpoint applied to the variable. It is sound because
        typing excludes the pair: [vm_inv]'s [inv_eta] and [inv_wt] would
        make the cofixpoint applied to one more argument well typed
        ([eta_cofix_sound]). The executable test (ConvFun.v) does not use
        the rule;
      + PCUIC's [tCoFix] gives each cofixpoint a [rarg], which its
        conversion compares and which the VM does not have (nor Rocq's
        [CoFix]). The translated cofixpoints have the [rarg] of
        MetaRocq's quoting, the number of products of their type
        ([Translate.cofix_rarg_ok], carried by [Otr.otr_cofix_defs]), and
        compared cofixpoints have convertible types, hence the same
        number of products ([inv_cofix]; [VmEta.em_prod_arity_of_inv],
        from [EtaInv.ei_heads]): [cofix_sound];
      + the code of the body of a cofixpoint is that of its
        eta-expansion along the products of its type
        ([Translate.eta_expand_syn], as genlambda's
        [Reduction.eta_expand]), so the bodies the VM compares are
        these expansions ([Otr.cofix_body_code],
        [OtrInst.cofix_body_code_eta]). They have the types of the
        bodies, hence are comparable ([inv_cofix], [cofix_eta_rel]), and
        a body is eta-convertible with its expansion ([eta_prod_conv]):
        comparing the expansions is sound for [=η] ([cofix_sound]).
    - {b Fixpoints, Rocq 9.3.1.} [conv_whd] compares two fixpoints
      ([cw_fix]: unapplied, or applied to the same number of arguments,
      the VM's [Vfix (f, None)] / [Vfix (f, Some args)]; one unapplied
      against one applied is [NotConvertible]) with [conv_fix], then the
      arguments; [whd_accu] decomposes a fixpoint stuck on an accumulator
      ([Afix], the [ATOM_FIX_TAG] block) into the head of its recursive
      argument and a [Zfix] zipper (the function and the arguments before
      the recursive one), compared by [compare_stack] (same number of
      arguments) and [conv_stack] ([cs_fix]: [conv_fix], then the
      arguments). [conv_fix] ([cfix]) is [check_fix] (same function [i],
      same number of functions, same recursive arguments) and
      [reduce_fix]: the types run in the environment of the block
      ([eval]), the bodies closed over fresh variables for the functions
      ([fix_bodies], [mk_fix_body]: the function [j] is the level
      [k + j]), types compared at depth [k], bodies as closures
      ([conv_fun]) at depth [k + #|defs|]. The re-entries of conversion
      into a fixpoint's code ([apply_whd] on [Vfix], [apply_stack] on
      [Zfix]) use 9.3.1's [fix_self] (rocq-prover/rocq#22652; 9.3.0's
      [fix_env] enters a mutual block at its last function): the fixpoint
      itself as environment, what [apply] (Eval.v) and Sim.v's [entry]
      model. A body without a leading lambda ([GRAB -1]) gives a body
      closure of arity 0, which [decompose_vfun2] rejects by an assertion
      (an anomaly of Rocq 9.3.0 and 9.3.1, kernel/vm.ml:79 at the 9.3.1 pin,
      found by the differential test; 9.4 eta-expands the bodies): no derivation
      ([cf_fun] needs a non-empty application). Physical equality of the
      two fixpoints ([f1 == f2]) is not modelled, as above.
    - {b Projections.} [whd_accu] decomposes a projection stuck on an
      accumulator ([Aproj], the [ATOM_PROJ_TAG] block) into the head of the
      accumulator and a [Zproj n] zipper, which records only the index [n]
      of the field, as the VM's; [compare_stack] accepts two [Zproj] and
      [conv_stack] compares their indices ([cs_proj]). That the same
      index is the same projection (of the same record type) is what the
      VM relies on: [vm_inv]'s [frame_rel] on [F_proj] frames, discharged
      for the "same type" instance by [VmInv.em_frame_proj]. There is no
      eta for records, neither in the VM's test nor in [convSpecη].
    - {b Global constants.} The evaluation reads the table [ccode Σ] of
      the compiled bodies of the constants (Ctable.v): the re-entries are
      [eval (ccode Σ)] and [apply (ccode Σ)]. A constant without compiled
      body is the accumulator of the atom [Aconst kn] (the VM's
      [Aid (ConstKey kn)]): [conv_atom] compares two such atoms by name
      ([equiv_id_key], [QConstant.equal]) and their stacks by shape and
      contents, as for variables ([ca_const]); a constant against another
      kind of atom is not convertible. A polymorphic constant or
      inductive type carries its instance as the first argument of its
      stack ([ca_const_inst], [ca_ind_inst]).
    - {b Immediates}: two immediates are convertible when they are
      equal ([cw_int]). On a 64-bit VM, [Vmvalues.whd_val] classifies
      every immediate as [Vconst] (a primitive integer is an immediate,
      [Vint64] is the 32-bit boxed case), and [vconv.ml] compares two
      [Vconst] by equality: a constant constructor and a primitive integer
      are not told apart ([vm_inv]'s [inv_int_ctor]: typing excludes
      comparing them).
    - {b Out of the fragment}: section variables
      ([Aid VarKey/EvarKey]), floats, strings and arrays. There are no
      such values in L1, so these cases are absent (values of those kinds
      would be non-convertible).

    ** Soundness

    The conclusion is [pbηp pb] (Spec/PrimRed.v): [t1 =ηp t2] for [Conv],
    [t1 ≤ηp t2] for [Cumul], conversion with eta extended with the rules of
    the primitive operations ([prim_step]): evaluation computes them
    ([eval_prim]), so the terms only reduce for [redp] ([eval_sound_otr],
    under [prim_table_wf Σ]). [=ηp] below is the [Conv] case, and the parts
    of the test that are [Conv] only (arguments, stacks, fixpoints, matches)
    conclude [=ηp] for both problems.
    [conv_val pb k v1 v2] does not imply [t1 =η t2] for arbitrary terms [t1],
    [t2] that [v1], [v2] denote: the VM relies on typing. For instance
    [Vint 0] denotes [true], [O] and the integer [0] (a constructor is a
    tag), and [conv_whd] accepts [Vint 0] against [Vint 0]; a stuck match does not
    record the parameters of its inductive type, so
    [fun x : list nat => match x with nil => 0 | _ => 1 end] and the same
    function on [list bool] are accepted by the VM (no domain, no
    parameter is compared) although they are not [=η]-convertible. The
    kernel only runs the test on terms of the same type (up to
    conversion), and then these erased parts agree. The soundness theorems
    therefore take, as an explicit hypothesis, a relation [R Γ t1 t2] ("the
    VM may compare [t1] and [t2] in [Γ]") with the properties the VM relies
    on, collected in the record [vm_inv] and documented field by field:
    scoping, typing of each side (up to the types of assumptions: that is
    what evaluation needs), subject reduction, eta (both sides of a
    function comparison have a product type), products (and their
    codomains are not functions, [inv_prod_cod]), constructors (same
    tag means same constructor, with convertible parameters), and neutral
    terms (once the parts below a frame are convertible, the frames are
    comparable; for a match: same universe instance, convertible
    parameters, same binder contexts up to names, and the same annotation
    once the return types are convertible). The intended
    instance is "[t1] and [t2] are well typed with convertible types, or
    are both types" ([VmInv.R_vm]); [VmInv.R_vm_vm_inv] proves [vm_inv]
    for it from MetaRocq's metatheory (subject reduction, inversion) plus
    the facts that need the metatheory of PCUIC with eta (uniqueness of
    types, injectivity of products and inductive types, all up to eta),
    which MetaRocq does not provide and are hypotheses there
    ([VmInv.eta_meta]). Each field relates parts only once the VM has
    compared what precedes them: the codomains of products once the
    domains are convertible, the branches of matches once the return
    types are, the frames of two terms only when these have the same
    rigid head under pairwise convertible frames ([spine_conv]); in the
    stronger form (branches unconditionally, frames of any convertible
    terms) no relation containing the same-type pairs satisfies it (the
    examples in VmInv.v). Relevance annotations (of binders, of matches)
    are not compared, by the VM nor by Rocq's kernel, and the target
    relation [=η] ignores them (Spec/ConvEta.v): two binders of the same
    type may have different annotations as long as their domains are not
    known to be convertible ([VmInv.same_type_annot_false]).

    Main results ([Section Sound], for [wf Σ] and [vm_inv Σ R]):
    - [conv_val_sound]: [conv_val pb k v1 v2], [v1], [v2] denote [t1], [t2] at
      depth [k] ([den], levels as in the VM), the values are well scoped
      ([ok]) and [R Ξ t1 t2] with [#|Ξ| = k] imply [∥ pbηp pb Σ Ξ t1 t2 ∥];
    - [conv_term_sound]: for the code the VM compares
      ([vm_lambda_of_term], with the optimisation passes) of [t1], [t2],
      evaluated in the environment of the free variables of [Γ]
      ([rel_env], as [Vmsymtable.slot_for_fv]), [R Γ t1 t2] and
      [conv_val pb #|Γ| v1 v2] imply [∥ pbηp pb Σ Γ t1 t2 ∥]; also for any
      code ([conv_term_sound_otr]) and for the unoptimised translation
      ([conv_term_sound_lot]).
    Fixpoints: [vm_inv]'s [inv_fix] relates the types of two blocks
    compared by the VM and, once the types are convertible, their bodies
    (in [Γ ,,, fix_context]); [spine_conv]'s
    [sc_fix] makes the arguments of two convertible fixpoints (applied, or
    stuck on their recursive argument, frame [F_fix]) comparable; two
    blocks are closed by [convSpecη_Fix] after changing the annotations of
    their binders by a [convη_rel] step ([=η] does not compare relevance
    annotations, as Rocq's kernel and the VM, Spec/ConvEta.v).
    The proof is by induction on conversion derivations; the re-entries
    are related to PCUIC reduction by [eval_sound_otr] (Denote.v), applied to
    renamed values ([ConvLift.reindex]); going under a binder lifts the
    denotations ([ConvLift.den_lift]); a function comparison is closed by
    eta and the one-position congruence under the binder; products and
    matches by [convSpecη_Prod] and [convSpecη_Case] (plus one [cumul_Case]
    step for the binder names of the contexts, and one [convη_rel] step
    for the relevance of the match).
    Cumulativity: [conv_fun Cumul] compares the bodies of two closures for
    cumulativity, which is sound only when the closures are fully applied
    (cumulativity does not cross an abstraction): its statement is
    [sound_fun], and [prod_sound], its only user for [Cumul], needs that
    the codomain of a product does not evaluate to a closure
    ([cod_not_clos], from [vm_inv]'s [inv_prod_cod]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICRedTypeIrrelevance PCUICInduction PCUICClosedTyp PCUICInversion PCUICConversion
  PCUICSpine PCUICClassification PCUICValidity.
From MetaRocq.PCUIC Require Import PCUICPosition.
From VMC.Spec Require Import ConvEta CumulEta PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
From Equations.Type Require Relation.
From VMC.Lambda  Require Import Syntax Translate Eval Otr Ctable Denote Optimize OtrInst OptimizeCorrect ConvLift.
From MetaRocq.PCUIC Require PCUICArities.
From VMC.Lambda Require Canonical.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Weak head normal forms of accumulators ([Vmvalues.whd_accu]) *)

(** Zippers ([Vmvalues.zipper]): the arguments of an application, or a
    match ([vswitch]: annotation, environment, return-type code and
    branches). *)
Inductive zipper : Type :=
| Zapp (args : list value)
| Zfix (ρ : env) (defs : list lfixdef) (i : nat) (args : list value)
| Zswitch (ci : case_info) (ρ : env) (pt : lambda) (brs : lam_branches)
| Zproj (n : nat).

Definition push_args (args : list value) (stk : list zipper) : list zipper :=
  match args with [] => stk | _ :: _ => Zapp args :: stk end.

(** A sort atom applied to a universe instance is the instantiated sort
    ([whd_accu]'s [type_atom_tag] case, [UVars.subst_instance_sort]). The
    VM fails ([assert false]) when the instance is not the only zipper;
    here the other arguments and zippers are kept. *)
Definition whd_sort (s : sort) (stk : list zipper) : atom * list zipper :=
  match stk with
  | Zapp (Vuinst u :: args) :: stk => (Asort (subst_instance (Instance.of_level_instance u) s), push_args args stk)
  | _ => (Asort s, stk)
  end.

(** [whd_accu a args stk]: the accumulator [Vaccu a args] under the stack
    [stk] (innermost zipper first), decomposed into its head atom and its
    full stack. *)
Fixpoint whd_accu (a : atom) (args : list value) (stk : list zipper) : atom * list zipper :=
  let stk := match args with [] => stk | _ :: _ => Zapp args :: stk end in
  match a with
  | Aswitch (Vaccu a' args') ci ρ pt brs => whd_accu a' args' (Zswitch ci ρ pt brs :: stk)
  | Afix (Vaccu a' args') ρ defs i fargs => whd_accu a' args' (Zfix ρ defs i fargs :: stk)
  | Aproj n (Vaccu a' args') => whd_accu a' args' (Zproj n :: stk)
  | Asort s => whd_sort s stk
  | _ => (a, stk)
  end.

Definition compare_zipper (z1 z2 : zipper) : bool :=
  match z1, z2 with
  | Zapp args1, Zapp args2 => #|args1| =? #|args2|
  | Zfix _ _ _ args1, Zfix _ _ _ args2 => #|args1| =? #|args2|
  | Zswitch _ _ _ _, Zswitch _ _ _ _ | Zproj _, Zproj _ => true
  | _, _ => false
  end.

Fixpoint compare_stack (stk1 stk2 : list zipper) : bool :=
  match stk1, stk2 with
  | [], [] => true
  | z1 :: stk1, z2 :: stk2 => compare_zipper z1 z2 && compare_stack stk1 stk2
  | _, _ => false
  end.

(** ** Re-entries into the machine *)

Definition is_clos (v : value) : bool :=
  match v with Vclos _ _ _ => true | _ => false end.

(** The fresh variable of level [k] ([Vmvalues.val_of_rel k]). *)
Definition fresh_var (k : nat) : value := Vaccu (Arel k) [].

(** [n] fresh variables, levels [k] to [k + n - 1]. *)
Fixpoint fresh (k n : nat) : list value :=
  match n with
  | 0 => []
  | S n => fresh_var k :: fresh (S k) n
  end.

(** [Vmvalues.branch_arg]: constructor [tag] of arity [a] applied to fresh
    variables. This mirrors [Vmvalues.branch_arg] after the upstream fix
    rocq-prover/rocq PR #22811 (issue #22760; in Rocq 9.3.1 and 9.4): Rocq
    9.3.0 gives the arguments of constructors with extended tags (≥ 245
    non-constant constructors) levels off by one; the trusted-base
    assumption that the OCaml conversion agrees with this model needs that
    fix, which the target, Rocq 9.3.1, has (on 9.3.0 it would need inductive
    types with fewer than 245 non-constant constructors). *)
Definition branch_arg (k tag a : nat) : value :=
  if a =? 0 then Vint (tag_int tag) else Vblock tag (fresh k a).

(** [Vmvalues.mk_fix_body k ndef fb]: the bodies of a block of fixpoints
    closed by [ρ], the function [j] of the block being the fresh variable
    [k + j] (the VM replaces the code pointers of a copy of the block by
    [relaccu_code (k + j)]). The body of each function is a closure of
    arity [#|ids|] ([decompose_Llam]; the VM's closure points to the
    RESTART after GRABREC, before GRAB [#|ids| - 1]); a body with no
    leading lambda gives a closure of arity 0, which [decompose_vfun2]
    rejects ([assert (0 < arity)], vm.ml:79: an anomaly of Rocq 9.3.0 and 9.3.1, see
    [conv_fix]). *)
Definition fix_body_val (ρ : env) (d : lfixdef) : value :=
  let '(ids, b) := decompose_Llam (lf_body d) in Vclos ρ #|ids| b.

Definition fix_bodies (k : nat) (ρ : env) (defs : list lfixdef) : list value :=
  map (fix_body_val (List.rev (fresh k #|defs|) ++ ρ)) defs.

(** [Vmvalues.mk_cofix_body]: the body of a cofixpoint of a block, in the
    environment [ρ'] (the fresh variables of the cofixpoints of the block,
    then the environment of the block), applied to its self accumulator
    only: a closure when the body has parameters, its value otherwise. *)
Inductive cofix_body_val (G : ctable) (ρ' : env) : lambda * lambda -> value -> Prop :=
| cbv_fun ty bd ids b :
    decompose_Llam bd = (ids, b) -> ids <> [] ->
    cofix_body_val G ρ' (ty, bd) (Vclos ρ' #|ids| b)
| cbv_val ty bd b v :
    decompose_Llam bd = ([], b) -> eval G ρ' b v ->
    cofix_body_val G ρ' (ty, bd) v.

(** [Vm.apply_switch]: running the code of a match on a constructor value;
    the dispatch of [eval_case_int] and [eval_case_block]. *)
Inductive run_switch (G : ctable) (ρ : env) (brs : lam_branches) : value -> value -> Prop :=
| rs_int n b w :
    nth_error (constant_branches brs) (int_tag n) = Some b ->
    eval G ρ b w ->
    run_switch G ρ brs (Vint n) w
| rs_block tag vs ids b w :
    0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    eval G (List.rev vs ++ ρ) b w ->
    run_switch G ρ brs (Vblock tag vs) w.

(** A cofixpoint that has all the arguments its body abstracts: [apply]
    cannot give it one more ([apply_cofix]). *)
Definition cofix_sat (v : value) : Prop :=
  exists ρ defs i args, v = Vcofix ρ defs i args /\
    forall ty bd, nth_error defs i = Some (ty, bd) -> #|(decompose_Llam bd).1| <= #|args|.

Section Port.
Context {cf : checker_flags} (Σ : global_env_ext).
Local Abbreviation eval := (eval (ccode Σ)).
Local Abbreviation apply := (apply (ccode Σ)).
Local Abbreviation run_switch := (run_switch (ccode Σ)).
Local Abbreviation cofix_body_val := (cofix_body_val (ccode Σ)).

(** The reloc table of a match ([sw_annot.rtbl]): the tag and arity of each
    constructor of the matched inductive type, in declaration order. *)
Definition rtbl (ci : case_info) : list (nat * nat) :=
  match lookup_inductive Σ (ci_ind ci) with
  | Some (_, oib) => mapi (fun c a => (ctor_tag (cstr_arities oib) c, a)) (cstr_arities oib)
  | None => []
  end.

Inductive conv_val : conv_pb -> nat -> value -> value -> Prop :=
| cv_whd pb k v1 v2 :
    conv_whd pb k v1 v2 -> conv_val pb k v1 v2

with conv_whd : conv_pb -> nat -> value -> value -> Prop :=
| cw_prod pb k vd1 vc1 vd2 vc2 :
    conv_val Conv k vd1 vd2 -> conv_fun pb k vc1 vc2 ->
    conv_whd pb k (Vblock 0 [vd1; vc1]) (Vblock 0 [vd2; vc2])
| cw_fun pb k ρ1 n1 b1 ρ2 n2 b2 :
    conv_fun Conv k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2) ->
    conv_whd pb k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)
(** [Vconst i1, Vconst i2]: equal immediates (constant constructors or
    primitive integers) *)
| cw_int pb k i :
    conv_whd pb k (Vint i) (Vint i)
| cw_block pb k tag vs1 vs2 :
    0 < tag -> conv_args k vs1 vs2 ->
    conv_whd pb k (Vblock tag vs1) (Vblock tag vs2)
| cw_fix pb k ρ1 defs1 i args1 ρ2 defs2 args2 :
    conv_fix k ρ1 defs1 ρ2 defs2 -> conv_args k args1 args2 ->
    conv_whd pb k (Vfix ρ1 defs1 i args1) (Vfix ρ2 defs2 i args2)
| cw_cofix pb k ρ1 defs1 i args1 ρ2 defs2 args2 :
    conv_cofix k ρ1 defs1 ρ2 defs2 -> conv_args k args1 args2 ->
    conv_whd pb k (Vcofix ρ1 defs1 i args1) (Vcofix ρ2 defs2 i args2)
(** [Varray t1, Varray t2]: the same length, the elements, then the
    defaults *)
| cw_array pb k es1 d1 es2 d2 :
    conv_args k es1 es2 -> conv_val Conv k d1 d2 ->
    conv_whd pb k (Varr es1 d1) (Varr es2 d2)
| cw_accu pb k a1 args1 a2 args2 h1 stk1 h2 stk2 :
    whd_accu a1 args1 [] = (h1, stk1) -> whd_accu a2 args2 [] = (h2, stk2) ->
    conv_atom pb k h1 stk1 h2 stk2 ->
    conv_whd pb k (Vaccu a1 args1) (Vaccu a2 args2)
| cw_eta pb k v1 v2 w1 w2 :
    xorb (is_clos v1) (is_clos v2) ->
    apply v1 [fresh_var k] w1 -> apply v2 [fresh_var k] w2 ->
    conv_val Conv (S k) w1 w2 ->
    conv_whd pb k v1 v2
(** Deviation (see the header): a closure and a cofixpoint that has all
    its arguments, a pair typing excludes and on which [cw_eta] has no
    derivation ([apply] is stuck). *)
| cw_eta_cofix pb k v1 v2 :
    xorb (is_clos v1) (is_clos v2) -> cofix_sat v1 \/ cofix_sat v2 ->
    conv_whd pb k v1 v2

with conv_fun : conv_pb -> nat -> value -> value -> Prop :=
| cf_fun pb k ρ1 n1 b1 ρ2 n2 b2 w1 w2 :
    apply (Vclos ρ1 n1 b1) (fresh k (Nat.min n1 n2)) w1 ->
    apply (Vclos ρ2 n2 b2) (fresh k (Nat.min n1 n2)) w2 ->
    conv_val pb (k + Nat.min n1 n2) w1 w2 ->
    conv_fun pb k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)

(** [Vconv.conv_fix] (the same function [i] of both blocks is given by the
    rules that use it): [check_fix] (same number of functions, same
    recursive arguments), then [reduce_fix] on both sides (the types run in
    the environment of the block, the bodies closed over fresh variables
    for the functions, [fix_bodies]), then the types ([conv_vect conv_val])
    and the bodies at depth [k + #|defs1|] ([conv_vect conv_fun]: two
    closures are compared by [conv_val] only through [cw_fun], i.e.
    [conv_fun]). *)
with conv_fix : nat -> env -> list lfixdef -> env -> list lfixdef -> Prop :=
| cfix k ρ1 defs1 ρ2 defs2 vts1 vts2 :
    map lf_rarg defs1 = map lf_rarg defs2 ->
    Forall2 (fun d vt => eval ρ1 (lf_type d) vt) defs1 vts1 ->
    Forall2 (fun d vt => eval ρ2 (lf_type d) vt) defs2 vts2 ->
    conv_args k vts1 vts2 ->
    conv_args (k + #|defs1|) (fix_bodies k ρ1 defs1) (fix_bodies k ρ2 defs2) ->
    conv_fix k ρ1 defs1 ρ2 defs2

(** [Vconv.conv_cofix] (the same cofixpoint [i] of both blocks is given
    by [cw_cofix]): [check_cofix] (same number of cofixpoints), then
    [reduce_cofix] on both sides (the types run in the environment of the
    block, the bodies as [mk_cofix_body] gives them, [cofix_body_val]),
    then the types and the bodies at depth [k + #|defs1|], both by
    [conv_vect conv_val]. *)
with conv_cofix : nat -> env -> list (lambda * lambda) -> env -> list (lambda * lambda) -> Prop :=
| ccofix k ρ1 defs1 ρ2 defs2 vts1 vts2 vbs1 vbs2 :
    #|defs1| = #|defs2| ->
    Forall2 (fun d vt => eval ρ1 d.1 vt) defs1 vts1 ->
    Forall2 (fun d vt => eval ρ2 d.1 vt) defs2 vts2 ->
    conv_args k vts1 vts2 ->
    Forall2 (cofix_body_val (List.rev (fresh k #|defs1|) ++ ρ1)) defs1 vbs1 ->
    Forall2 (cofix_body_val (List.rev (fresh k #|defs2|) ++ ρ2)) defs2 vbs2 ->
    conv_args (k + #|defs1|) vbs1 vbs2 ->
    conv_cofix k ρ1 defs1 ρ2 defs2

with conv_atom : conv_pb -> nat -> atom -> list zipper -> atom -> list zipper -> Prop :=
| ca_ind pb k ind stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack k stk1 stk2 ->
    conv_atom pb k (Aind ind) stk1 (Aind ind) stk2
| ca_rel pb k l stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack k stk1 stk2 ->
    conv_atom pb k (Arel l) stk1 (Arel l) stk2
(** [Aid (ConstKey kn)]: the same constant ([equiv_id_key]) *)
| ca_const pb k kn stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack k stk1 stk2 ->
    conv_atom pb k (Aconst kn) stk1 (Aconst kn) stk2
| ca_sort pb k s1 s2 stk1 stk2 :
    compare_sort Σ pb s1 s2 ->
    conv_atom pb k (Asort s1) stk1 (Asort s2) stk2
(** [Aid (ConstKey kn)] of a universe-polymorphic constant, whose
    argument 0 is the instance: the instances are equal in the universe
    constraints ([convert_instances ~flex:false]), then the rest of the
    stack and the other arguments ([conv_arguments ~from:1]). *)
| ca_const_inst pb k kn u1 args1 stk1 u2 args2 stk2 :
    compare_stack (Zapp (Vuinst u1 :: args1) :: stk1) (Zapp (Vuinst u2 :: args2) :: stk2) ->
    cmp_universe_instance (compare_universe Σ Conv)
      (Instance.of_level_instance u1) (Instance.of_level_instance u2) ->
    conv_stack k stk1 stk2 -> conv_args k args1 args2 ->
    conv_atom pb k (Aconst kn) (Zapp (Vuinst u1 :: args1) :: stk1) (Aconst kn) (Zapp (Vuinst u2 :: args2) :: stk2)
(** [Aind ind] of a universe-polymorphic inductive type, as
    [ca_const_inst] ([Vconv.convert_inductives] of a non-cumulative
    inductive type, vconv.ml:129-152) *)
| ca_ind_inst pb k ind u1 args1 stk1 u2 args2 stk2 :
    compare_stack (Zapp (Vuinst u1 :: args1) :: stk1) (Zapp (Vuinst u2 :: args2) :: stk2) ->
    cmp_universe_instance (compare_universe Σ Conv)
      (Instance.of_level_instance u1) (Instance.of_level_instance u2) ->
    conv_stack k stk1 stk2 -> conv_args k args1 args2 ->
    conv_atom pb k (Aind ind) (Zapp (Vuinst u1 :: args1) :: stk1) (Aind ind) (Zapp (Vuinst u2 :: args2) :: stk2)

with conv_stack : nat -> list zipper -> list zipper -> Prop :=
| cs_nil k : conv_stack k [] []
| cs_app k args1 stk1 args2 stk2 :
    conv_args k args1 args2 -> conv_stack k stk1 stk2 ->
    conv_stack k (Zapp args1 :: stk1) (Zapp args2 :: stk2)
| cs_fix k ρ1 defs1 i args1 stk1 ρ2 defs2 args2 stk2 :
    conv_fix k ρ1 defs1 ρ2 defs2 -> conv_args k args1 args2 -> conv_stack k stk1 stk2 ->
    conv_stack k (Zfix ρ1 defs1 i args1 :: stk1) (Zfix ρ2 defs2 i args2 :: stk2)
| cs_switch k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 :
    rtbl ci1 = rtbl ci2 ->
    eval ρ1 pt1 vt1 -> eval ρ2 pt2 vt2 -> conv_val Conv k vt1 vt2 ->
    conv_branches k ρ1 brs1 ρ2 brs2 (rtbl ci1) ->
    conv_stack k stk1 stk2 ->
    conv_stack k (Zswitch ci1 ρ1 pt1 brs1 :: stk1) (Zswitch ci2 ρ2 pt2 brs2 :: stk2)
(** [Vconv.conv_stack]'s [Zproj]: the same index of projection *)
| cs_proj k n stk1 stk2 :
    conv_stack k stk1 stk2 ->
    conv_stack k (Zproj n :: stk1) (Zproj n :: stk2)

with conv_branches : nat -> env -> lam_branches -> env -> lam_branches ->
                     list (nat * nat) -> Prop :=
| cb_nil k ρ1 brs1 ρ2 brs2 : conv_branches k ρ1 brs1 ρ2 brs2 []
| cb_cons k ρ1 brs1 ρ2 brs2 tag a rt w1 w2 :
    run_switch ρ1 brs1 (branch_arg k tag a) w1 ->
    run_switch ρ2 brs2 (branch_arg k tag a) w2 ->
    conv_val Conv (k + a) w1 w2 ->
    conv_branches k ρ1 brs1 ρ2 brs2 rt ->
    conv_branches k ρ1 brs1 ρ2 brs2 ((tag, a) :: rt)

with conv_args : nat -> list value -> list value -> Prop :=
| cargs_nil k : conv_args k [] []
| cargs_cons k v1 v2 vs1 vs2 :
    conv_val Conv k v1 v2 -> conv_args k vs1 vs2 ->
    conv_args k (v1 :: vs1) (v2 :: vs2).

Scheme conv_val_mut := Induction for conv_val Sort Prop
  with conv_whd_mut := Induction for conv_whd Sort Prop
  with conv_fun_mut := Induction for conv_fun Sort Prop
  with conv_fix_mut := Induction for conv_fix Sort Prop
  with conv_cofix_mut := Induction for conv_cofix Sort Prop
  with conv_atom_mut := Induction for conv_atom Sort Prop
  with conv_stack_mut := Induction for conv_stack Sort Prop
  with conv_branches_mut := Induction for conv_branches Sort Prop
  with conv_args_mut := Induction for conv_args Sort Prop.
Combined Scheme conv_mut from conv_val_mut, conv_whd_mut, conv_fun_mut, conv_fix_mut,
  conv_cofix_mut, conv_atom_mut,
  conv_stack_mut, conv_branches_mut, conv_args_mut.

End Port.

(** ** Term-level stacks

    The terms denoted by the zippers: [F_app a] applies to [a],
    [F_case ci p brs] matches, [F_fix f args] is the argument of the
    fixpoint [f] after [args] (its recursive argument, [Zfix]). [zip t st]
    plugs [t] into [st], innermost frame first (the order of [vconv.ml]'s
    stacks). *)
Inductive frame : Type :=
| F_app (a : term)
| F_case (ci : case_info) (p : predicate term) (brs : list (branch term))
| F_fix (f : term) (args : list term)
| F_proj (p : projection).

Definition fill_frame (f : frame) (t : term) : term :=
  match f with
  | F_app a => tApp t a
  | F_case ci p brs => tCase ci p t brs
  | F_fix f args => mkApps f (args ++ [t])
  | F_proj p => tProj p t
  end.

Fixpoint zip (t : term) (st : list frame) : term :=
  match st with
  | [] => t
  | f :: st => zip (fill_frame f t) st
  end.

Lemma zip_app t st1 st2 : zip t (st1 ++ st2) = zip (zip t st1) st2.
Proof. by elim: st1 t => //= f st1 IH t; rw IH. Qed.

Lemma zip_apps t ts : zip t (map F_app ts) = mkApps t ts.
Proof. by elim: ts t => //= a ts IH t; rw IH. Qed.

(** A fixpoint frame is the application of the fixpoint to its arguments,
    the hole being the last one. *)
Lemma zip_fix t f ts st : zip t (F_fix f ts :: st) = zip f (map F_app ts ++ F_app t :: st).
Proof. by rw /= zip_app zip_apps /= mkApps_app. Qed.

(** The hole of a fixpoint frame is the recursive argument of the
    fixpoint ([da_fix]). *)
Definition hole_rec (st : list frame) : Prop :=
  match st with
  | F_fix f ts :: _ => exists m i d, f = tFix m i /\ nth_error m i = Some d /\ rarg d = #|ts|
  | _ => True
  end.

(** ** What the VM relies on *)

Section Inv.
Context {cf : checker_flags} (Σ : global_env_ext).

(** [Γ'] has the same length and the same let-bindings as [Γ]; only the
    types of assumptions may differ (reduction cannot tell them apart,
    [PCUICRedTypeIrrelevance]). *)
Definition ctx_lb (Γ' Γ : context) : Prop := ∥ All2_fold (fun _ _ => pres_let_bodies) Γ' Γ ∥.

Lemma ctx_lb_refl Γ : ctx_lb Γ Γ.
Proof. by constructor; elim: Γ => [|d Γ IH]; constructor => //; reflexivity. Qed.

(** Extended reduction does not depend on the types of the assumptions
    either ([context_pres_let_bodies_red] for [redp]). *)
Lemma red1p_pres_let_bodies Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' -> red1p Σ Γ t u -> red1p Σ Γ' t u.
Proof.
  move=> H h; elim: h Γ' H => {Γ t u} [Γ t u r|Γ t u p|Γ π t u _ IH] Γ' H.
  - by apply: red1p_red1; exact: context_pres_let_bodies_red1 H r.
  - exact: red1p_prim.
  - apply: red1p_ctx; apply: IH; apply: All2_fold_app H _.
    apply: All2_fold_refl => Δ [na [b|] ty]; rw /pres_let_bodies /=; [reflexivity | exact tt].
Qed.

Lemma redp_pres_let_bodies Γ Γ' t u :
  All2_fold (fun _ _ => pres_let_bodies) Γ Γ' -> Σ ;;; Γ |- t ⇝p* u -> Σ ;;; Γ' |- t ⇝p* u.
Proof.
  move=> H; elim=> [x y h|x|x y z _ IH1 _ IH2].
  - by apply: Relation.rt_step; exact: red1p_pres_let_bodies H h.
  - exact: Relation.rt_refl.
  - exact: Relation.rt_trans IH1 IH2.
Qed.

(** [t] is well typed (in PCUIC extended with the primitive rules,
    [RewTyping.typing_x]) in a context that differs from [Γ] only in the
    types of assumptions. Each side of a comparison is typed in its own context:
    under a binder the two sides may have different domains, which the VM
    does not compare. *)
Definition wt_in (Γ : context) (t : term) : Prop :=
  exists Γ', ctx_lb Γ' Γ /\ welltyped_x Σ Γ' t.

(** [t] is denoted by a closure: an abstraction or a partially applied
    constructor. *)
Definition clos_term (t : term) : Prop := exists ρ n b, denote Σ (Vclos ρ n b) t.

Definition conv_sq (Γ : context) (t u : term) : Prop := ∥ Σ ;;; Γ |- t =ηp u ∥.

(** The same for a conversion problem: [=η] for [Conv], [≤η] for [Cumul]
    ([pb_sq Conv] is [conv_sq]). *)
Definition pb_sq (pb : conv_pb) (Γ : context) (t u : term) : Prop := ∥ pbηp pb Σ Γ t u ∥.

(** [c1] and [c2] have the same rigid head (a variable, a sort, a
    constant, an inductive type or a constructor) under frames that are pairwise
    convertible: the arguments, and for matches the same annotation,
    universe instances equal in the constraints, convertible parameters, the same binder contexts up
    to names, convertible return types and branches. This is what the VM
    has established when it decomposes two stacks (accumulators, whose head
    atoms are variables, sorts, constants without compiled body and
    inductive types, and constructors), or
    the same function of two blocks of fixpoints with compared types and
    bodies ([sc_fix]: applied fixpoints, and fixpoints stuck on their
    recursive argument, whose frame [F_fix] is an application,
    [zip_fix]).
    Convertibility of [c1] and [c2] alone does not suffice: the frames of
    two convertible terms need not be comparable, e.g. for
    [match true with true => fun x : nat => 0 | false => fun x : nat => 0 end]
    and [match true with true => fun x : bool => 0 | false => fun x : bool => 0 end]
    (convertible by iota and eta, applied to [0] and [true]), or for
    [f true] and [f false] with [f := fun (b : bool) (y : if b then nat else bool) => 0]
    a let-bound variable (convertible by delta, beta and eta, applied to
    [0] and [true]). *)
Definition rigid_head (h : term) : Prop :=
  match h with tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ => True | _ => False end.

Inductive spine_conv (Γ : context) : term -> term -> Prop :=
| sc_head h : rigid_head h -> spine_conv Γ h h
| sc_app c1 c2 a1 a2 :
    spine_conv Γ c1 c2 -> conv_sq Γ a1 a2 -> spine_conv Γ (tApp c1 a1) (tApp c2 a2)
| sc_case ci1 ci2 p1 p2 c1 c2 brs1 brs2 :
    ci_ind ci2 = ci_ind ci1 -> ci_npar ci2 = ci_npar ci1 ->
    spine_conv Γ c1 c2 ->
    cmp_universe_instance (compare_universe Σ Conv) (puinst p1) (puinst p2) ->
    Forall2 (conv_sq Γ) (pparams p1) (pparams p2) ->
    ∥ eq_context_upto_names (pcontext p1) (pcontext p2) ∥ ->
    conv_sq (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
    Forall2 (fun br1 br2 => ∥ eq_context_upto_names (bcontext br1) (bcontext br2) ∥ /\
               conv_sq (Γ ,,, inst_case_branch_context p1 br1) (bbody br1) (bbody br2)) brs1 brs2 ->
    spine_conv Γ (tCase ci1 p1 c1 brs1) (tCase ci2 p2 c2 brs2)
(** two blocks of fixpoints whose types the VM has compared, and that are
    convertible ([conv_fix]): the head of an application of a fixpoint
    ([cw_fix]) or of a fixpoint stuck on its recursive argument ([Zfix],
    whose frame is the application of the fixpoint, [zip_fix]) *)
| sc_fix m1 m2 i :
    Forall2 (fun d1 d2 => conv_sq Γ (dtype d1) (dtype d2)) m1 m2 ->
    conv_sq Γ (tFix m1 i) (tFix m2 i) ->
    spine_conv Γ (tFix m1 i) (tFix m2 i)
(** two blocks of cofixpoints whose types the VM has compared, and that
    are convertible ([conv_cofix]): the head of an application of a
    cofixpoint ([cw_cofix]) *)
| sc_cofix m1 m2 i :
    Forall2 (fun d1 d2 => conv_sq Γ (dtype d1) (dtype d2)) m1 m2 ->
    conv_sq Γ (tCoFix m1 i) (tCoFix m2 i) ->
    spine_conv Γ (tCoFix m1 i) (tCoFix m2 i)
(** the same projection ([Zproj], once [frame_rel] has given the same
    projection for the same index) *)
| sc_proj p c1 c2 :
    spine_conv Γ c1 c2 -> spine_conv Γ (tProj p c1) (tProj p c2)
(** a universe-polymorphic constant, with instances equal in the
    constraints ([ca_const_inst]) *)
| sc_const kn u1 u2 :
    cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
    spine_conv Γ (tConst kn u1) (tConst kn u2)
(** a universe-polymorphic inductive type ([ca_ind_inst]) *)
| sc_ind ind u1 u2 :
    cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
    spine_conv Γ (tInd ind u1) (tInd ind u2)
(** a constructor of a universe-polymorphic inductive type, with
    instances equal in the constraints ([inv_ctor]) *)
| sc_ctor ind c u1 u2 :
    cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
    spine_conv Γ (tConstruct ind c u1) (tConstruct ind c u2).

Definition frame_rel (R : context -> term -> term -> Prop) (Γ : context) (f1 f2 : frame) : Prop :=
  match f1, f2 with
  | F_app a1, F_app a2 => R Γ a1 a2
  | F_case ci1 p1 brs1, F_case ci2 p2 brs2 =>
    cmp_universe_instance (compare_universe Σ Conv) (puinst p1) (puinst p2) /\
    Forall2 (conv_sq Γ) (pparams p1) (pparams p2) /\
    ∥ eq_context_upto_names (pcontext p1) (pcontext p2) ∥ /\
    (is_assumption_context (pcontext p1) ->
     forallb (fun br => is_assumption_context (bcontext br)) brs1 ->
     R (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) /\
     (conv_sq (Γ ,,, inst_case_predicate_context p1) (preturn p1) (preturn p2) ->
      ci_ind ci2 = ci_ind ci1 /\ ci_npar ci2 = ci_npar ci1 /\
      Forall2 (fun br1 br2 => ∥ eq_context_upto_names (bcontext br1) (bcontext br2) ∥ /\
                R (Γ ,,, inst_case_branch_context p1 br1) (bbody br1) (bbody br2)) brs1 brs2))
  (* the VM compares projections by index ([Zproj]): the same index is
     the same projection, of the same record type *)
  | F_proj p1, F_proj p2 => proj_arg p1 = proj_arg p2 -> p1 = p2
  (* fixpoint frames are related through [inv_fix] and [zip_fix]; frames
     of different kinds are never compared ([compare_stack]) *)
  | _, _ => True
  end.

(** Two blocks of fixpoints, as [Vconv.conv_fix] compares them once
    [check_fix] holds: the types first, then, once they are convertible,
    the bodies, in the context of
    the functions of the left-hand block (the VM runs the bodies under
    the same fresh variables for both blocks, [mk_fix_body]). *)
Definition fix_rel (R : context -> term -> term -> Prop) (Γ : context) (m1 m2 : mfixpoint term) : Prop :=
  #|m1| = #|m2| ->
  Forall2 (fun d1 d2 => R Γ (dtype d1) (dtype d2)) m1 m2 /\
  (Forall2 (fun d1 d2 => conv_sq Γ (dtype d1) (dtype d2)) m1 m2 ->
   Forall2 (fun d1 d2 => R (Γ ,,, fix_context m1) (dbody d1) (dbody d2)) m1 m2).

(** The bodies of two blocks of cofixpoints, as the VM runs them: each
    one eta-expanded along the products of its type
    ([Translate.eta_prod]: the code of the body of a cofixpoint is that of
    its expansion, [Translate.eta_expand_syn]), in the context of the
    cofixpoints of the left-hand block. *)
Definition cofix_eta_rel (R : context -> term -> term -> Prop) (Γ : context)
    (m1 m2 : mfixpoint term) : Prop :=
  Forall2 (fun d1 d2 => R (Γ ,,, fix_context m1)
             (eta_prod (lift0 #|m1| (dtype d1)) (dbody d1))
             (eta_prod (lift0 #|m2| (dtype d2)) (dbody d2))) m1 m2.

(** [vm_inv R]: [R Γ t1 t2] means "the VM may compare [t1] and [t2] in
    [Γ]". The intended instance is "[t1] and [t2] are well typed in [Γ] with
    convertible types (or are both types)"; each field is a property the VM
    relies on, true of that instance by the metatheory of PCUIC with eta
    (subject reduction, uniqueness of types, injectivity of products and
    inductive types, all up to eta), which MetaRocq does not provide; they
    are therefore hypotheses here, discharged for that instance in
    [VmInv.R_vm_vm_inv] (from the eta facts [VmInv.eta_meta]). *)
Record vm_inv (R : context -> term -> term -> Prop) : Prop := {
  (** compared terms are well scoped (from typing) *)
  inv_scope Γ t1 t2 :
    R Γ t1 t2 -> is_closed_context Γ /\ is_open_term Γ t1 /\ is_open_term Γ t2;
  (** each side is well typed, up to the types of the assumptions of [Γ]:
      this is what evaluation needs ([eval_sound]) *)
  inv_wt Γ t1 t2 : R Γ t1 t2 -> wt_in Γ t1 /\ wt_in Γ t2;
  (** subject reduction *)
  inv_red Γ t1 t2 t1' t2' :
    R Γ t1 t2 -> ∥ redp Σ Γ t1 t1' ∥ -> ∥ redp Σ Γ t2 t2' ∥ -> R Γ t1' t2';
  (** eta on the fly, [conv_fun]: when one side is a function, both have a
      product type, and both applied to a fresh variable of its domain are
      comparable *)
  inv_eta Γ t1 t2 :
    R Γ t1 t2 -> clos_term t1 \/ clos_term t2 ->
    exists na A, R (Γ ,, vass na A) (tApp (lift0 1 t1) (tRel 0)) (tApp (lift0 1 t2) (tRel 0));
  (** products: the domains are comparable, and once the domains are
      convertible, the codomains are comparable (the relevances of the
      binders are not compared: [=η] ignores them, as the kernel does;
      [P -> P] with [P : SProp] and [Prop -> P] have the same type but
      binders of different relevance) *)
  inv_prod Γ na1 A1 B1 na2 A2 B2 :
    R Γ (tProd na1 A1 B1) (tProd na2 A2 B2) ->
    R Γ A1 A2 /\
    (conv_sq Γ A1 A2 -> R (Γ ,, vass na1 A1) B1 B2);
  (** the codomain of a compared product does not reduce to a function (a
      term denoted by a closure): it is a type. [vconv.ml] passes [pb]
      under all the binders of the two codomain closures
      ([conv_fun env pb], [decompose_vfun2]), i.e. it compares for
      cumulativity the bodies of the closures applied to as many fresh
      variables as the smaller arity; cumulativity does not cross an
      abstraction, so this is sound only because a codomain, applied to
      its one variable, is never again a closure *)
  inv_prod_cod Γ na1 A1 B1 t2 c1 :
    R Γ (tProd na1 A1 B1) t2 -> ∥ redp Σ (Γ ,, vass na1 A1) B1 c1 ∥ -> ~ clos_term c1;
  (** constructors with the same tag and the same number of arguments are
      the same constructor of the same inductive type, with universe
      instances equal in the constraints and convertible parameters (the
      VM compares tags only; typing relates the instances, the inductive
      types being non-cumulative) *)
  inv_ctor Γ i1 c1 u1 pars1 ts1 i2 c2 u2 pars2 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
    R Γ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
    ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
    #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
    cstr_arity cd1 = #|ts1| -> cstr_arity cd2 = #|ts2| -> #|ts1| = #|ts2| ->
    i1 = i2 /\ c1 = c2 /\ cmp_universe_instance (compare_universe Σ Conv) u1 u2 /\
    Forall2 (conv_sq Γ) pars1 pars2;
  (** an integer literal and a constant constructor are never compared:
      the VM gives them the same immediates ([cw_int]), only their types
      ([int], an inductive type) tell them apart *)
  inv_int_ctor Γ i ind c u pars :
    R Γ (tInt i) (mkApps (tConstruct ind c u) pars) \/
    R Γ (mkApps (tConstruct ind c u) pars) (tInt i) -> False;
  (** array literals: the VM compares neither their universes nor their
      types ([cw_array]); typing makes the universes equal in the
      constraints and the types convertible ([array] is not cumulative),
      and the defaults and, at equal lengths, the elements comparable *)
  inv_array Γ u1 ty1 d1 l1 u2 ty2 d2 l2 :
    R Γ (arr_lit u1 ty1 d1 l1) (arr_lit u2 ty2 d2 l2) ->
    compare_universe Σ Conv u1 u2 /\ conv_sq Γ ty1 ty2 /\ R Γ d1 d2 /\
    (#|l1| = #|l2| -> Forall2 (R Γ) l1 l2);
  (** rigid terms (accumulators and constructors): once the parts below a
      frame are convertible, the frames are comparable: arguments, and for
      matches universe instances equal in the constraints and convertible
      parameters (the VM does not store them), the same binder contexts up to names,
      comparable return types, and, once the return types are convertible,
      the same inductive type and number of parameters and comparable
      branches (the VM compares them in that order; two matches of the
      same type may have branches of unrelated types; their relevances
      [ci_relevance] are not compared: [=η] ignores them, as the kernel
      does) *)
  inv_frame Γ c1 c2 f1 f2 o1 o2 :
    R Γ (zip c1 (f1 :: o1)) (zip c2 (f2 :: o2)) -> #|o1| = #|o2| ->
    spine_conv Γ c1 c2 -> conv_sq Γ c1 c2 -> frame_rel R Γ f1 f2;
  (** fixpoints, applied or stuck below other frames ([zip_fix]): the
      types and, once they are convertible, the bodies are comparable
      ([fix_rel]); the arguments are then comparable by [inv_frame]
      ([sc_fix]) *)
  inv_fix Γ m1 m2 i1 i2 ts1 ts2 o1 o2 :
    R Γ (zip (tFix m1 i1) (map F_app ts1 ++ o1)) (zip (tFix m2 i2) (map F_app ts2 ++ o2)) ->
    fix_rel R Γ m1 m2;
  (** cofixpoints, applied or not: as for fixpoints, the types and, once
      they are convertible, the bodies are comparable ([fix_rel], which
      does not depend on the kind of the block); the arguments are then comparable by [inv_frame]
      ([sc_cofix]). Moreover, convertible types that are sequences of
      products ending in an applied inductive type have the same number
      of products: PCUIC's conversion compares the [rarg] of cofixpoints,
      which Rocq's cofixpoints and the VM do not have, and which is that
      number in the fragment ([Translate.cofix_rarg_ok]). And, once the
      types are convertible, the eta-expansions of the bodies along
      their types, which are what the VM runs, are comparable
      ([cofix_eta_rel]: an expansion has the type of the body) *)
  inv_cofix Γ m1 m2 i1 i2 ts1 ts2 :
    R Γ (mkApps (tCoFix m1 i1) ts1) (mkApps (tCoFix m2 i2) ts2) ->
    fix_rel R Γ m1 m2 /\
    (Forall2 (fun d1 d2 => conv_sq Γ (dtype d1) (dtype d2)) m1 m2 ->
     Forall2 (fun d1 d2 => prod_ind (dtype d1) -> prod_ind (dtype d2) ->
                prod_arity (dtype d1) = prod_arity (dtype d2)) m1 m2) /\
    (#|m1| = #|m2| -> Forall2 (fun d1 d2 => conv_sq Γ (dtype d1) (dtype d2)) m1 m2 ->
     cofix_eta_rel R Γ m1 m2) }.

Lemma spine_conv_mkApps Γ c1 c2 ts1 ts2 :
  spine_conv Γ c1 c2 -> Forall2 (conv_sq Γ) ts1 ts2 ->
  spine_conv Γ (mkApps c1 ts1) (mkApps c2 ts2).
Proof.
  move=> + H; elim: H c1 c2 => //= a1 a2 ts1' ts2' Ha _ IH c1 c2 Hc.
  by apply: IH; constructor.
Qed.

End Inv.

(** ** Soundness *)

(** Substitution facts for going under binders. *)

(** Running a body under [j] fresh variables: the environment
    [rev (fresh k j) ++ ρ] denotes [rev (rels j) ++ map (lift0 j) σ], and
    the source term is lifted past the substitution. *)
Lemma subst_peel σ j k t :
  subst (List.rev (rels j) ++ map (lift0 j) σ) k (lift j (k + j + #|σ|) t) = subst σ (k + j) t.
Proof.
  rw subst_app_simpl List.length_rev length_rels.
  have := distr_lift_subst_rec t σ j (k + j) 0.
  rw !Nat.add_0_r => <-.
  exact: subst_ids_lift.
Qed.

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).
(** The table of compiled bodies of [Σ]: its bodies are code for the
    bodies of their constants ([ccode_sound]), its aliases unfold to the
    constants they name ([alias_ok], OptimizeCorrect.v), and the dummy
    argument of genlambda's erasure of unused parameters has a denotation
    ([masks_ok], Denote.v). *)
Context (Hcc : ccode_sound Σ) (Halias : alias_ok Σ (ccode Σ)) (Hmk : masks_ok Σ).
(** The table of primitive operations is well formed in [Σ]: evaluation
    is sound for the extended reduction [redp] ([eval_sound_otr]). *)
Context (HPT : prim_table_wf Σ).
(** The metatheory of PCUIC extended with the primitive rules (RewMeta.v). *)
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Context {CB : ctors_bounded Σ}.
Local Abbreviation lot := (lambda_of_term Σ (ccode Σ)).
Local Abbreviation eval := (eval (ccode Σ)).
Local Abbreviation eval_args := (eval_args (ccode Σ)).
Local Abbreviation apply := (apply (ccode Σ)).
Local Abbreviation run_switch := (run_switch (ccode Σ)).
Local Abbreviation den := (den Σ).
Local Abbreviation wt_in := (wt_in Σ).
Local Abbreviation conv_sq := (conv_sq Σ).
Local Abbreviation pb_sq := (pb_sq Σ).
Local Abbreviation spine_conv := (spine_conv Σ).

Definition ok (k : nat) (v : value) : bool := codeok v && levels_lt k v.

Lemma Forall2_den_reindex k vs ts :
  Forall2 (den k) vs ts <-> Forall2 (denote Σ) (map (reindex k) vs) ts.
Proof.
  split.
  - by elim=> //= *; constructor.
  - elim: vs ts => [|v vs IH] [|t ts] //= H; inversion H; subst; constructor; auto.
Qed.

Lemma ctx_lb_red Γ' Γ t u : ctx_lb Γ' Γ -> ∥ redp Σ Γ' t u ∥ -> ∥ redp Σ Γ t u ∥.
Proof. by move=> [H] [Hr]; constructor; exact: redp_pres_let_bodies H Hr. Qed.

Lemma ctx_lb_length Γ' Γ : ctx_lb Γ' Γ -> #|Γ'| = #|Γ|.
Proof. by move=> [H]; exact: All2_fold_length H. Qed.

Lemma ok_split k vs : forallb (ok k) vs = forallb codeok vs && forallb (levels_lt k) vs.
Proof. by elim: vs => //= v vs ->; rw /ok; case: (codeok v); case: (levels_lt k v); case: (forallb codeok vs). Qed.

(** ** Values built in a universe instance

    [ienv k ρ σ ι]: [ρ] denotes [σ] at depth [k] and ends with the
    instance [u] when [ι = Some u] (Denote.v's [inst_env]); the code run in
    [ρ] is that of terms instantiated by [ι] ([inst_term]), closed by [σ]
    ([iclosed], the closedness premises of [den_clos_inst] ...). *)
Definition ienv (k : nat) (ρ : env) (σ : list term) (ι : option (list Level.t)) : Prop :=
  match ι with
  | None => Forall2 (den k) ρ σ
  | Some u => exists ρ' σ1, ρ = ρ' ++ [Vuinst u] /\ Forall2 (den k) ρ' σ1 /\ isubst σ1 σ
  end.

(** [σ] closes the values [ρv] of the environment [ρv ++ inst_slot ι]
    ([ienv]). *)
Definition denv (k : nat) (ι : option (list Level.t)) (ρv : env) (σ : list term) : Prop :=
  if ι is Some _ then exists σ1, Forall2 (den k) ρv σ1 /\ isubst σ1 σ else Forall2 (den k) ρv σ.

Definition iclosed (ι : option (list Level.t)) (n : nat) (t : term) : bool :=
  if ι is Some _ then closedn n t else true.

(** Evaluation, at depth [k], of a translated term well typed up to the
    types of the assumptions. *)
Lemma eval_den Γ k ρ l v s σ :
  eval ρ l v -> otr Σ s l -> Forall2 (den k) ρ σ -> forallb (ok k) ρ ->
  closedL #|ρ| l -> wt_in Γ (subst σ 0 s) ->
  exists t', ∥ redp Σ Γ (subst σ 0 s) t' ∥ /\ den k v t' /\ ok k v.
Proof.
  move=> He El /Forall2_den_reindex Hρ Hok Hcl [Γ' [Hlb [T HT]]].
  have He' := eval_reindex k _ _ _ He.
  have [t' [Hr Hd]] := eval_sound_otr Σ wfΣ Γ' Hcc Hmk HPT _ _ _ _ _ _ He' El Hρ HT.
  exists t'; split; first exact: ctx_lb_red Hlb Hr.
  split => //.
  move: Hok; rw ok_split => /andP [Hc Hl].
  rw /ok (eval_levels k _ _ _ He Hl) andbT -(codeok_ren (fun l => k - S l)).
  apply: (eval_codeok _ _ _ (ccode_closed Σ wfΣ Hcc) (eval_wt_ar Σ wfΣ Γ' Hcc Hmk HPT _ _ _ _ _ He' El Hρ (iswelltyped_x HT))).
  - rw forallb_map; apply: forallb_impl_Forall Hc.
    by apply/Forall_forall => x _; rw /reindex codeok_ren.
  - by rw length_map.
Qed.

Lemma ienv_inst_env k ρ σ ι : ienv k ρ σ ι -> inst_env Σ (map (reindex k) ρ) σ ι.
Proof.
  case: ι => [u [ρ' [σ1 [-> [Hρ Hs]]]]|/Forall2_den_reindex] //.
  exists (map (reindex k) ρ'), σ1; rw map_app; split => //.
  by split; [exact/Forall2_den_reindex|].
Qed.

Lemma map_reindex_snoc k ρ ρ'' u :
  map (reindex k) ρ = ρ'' ++ [Vuinst u] -> exists ρ', ρ = ρ' ++ [Vuinst u] /\ map (reindex k) ρ' = ρ''.
Proof.
  elim: ρ ρ'' => [|v ρ IH] [|w ρ''] //=.
  - by case: ρ IH => [|? ?] //= _; case: v => //= ? [->]; exists [].
  - move=> [Ew /IH [ρ' [-> E]]]; exists (v :: ρ'); split => //=.
    by rw Ew E.
Qed.

Lemma ienv_of_den k ρ ρ'' σ1 σ u :
  map (reindex k) ρ = ρ'' ++ [Vuinst u] -> Forall2 (denote Σ) ρ'' σ1 -> isubst σ1 σ ->
  ienv k ρ σ (Some u).
Proof.
  move=> /map_reindex_snoc [ρ' [-> E]] H Hs; exists ρ', σ1; split => //; split => //.
  by apply/Forall2_den_reindex; rw E.
Qed.

(** [eval_den] for code run in the instance [ι]. *)
Lemma eval_den_inst Γ k ρ l v s σ ι :
  eval ρ l v -> otr Σ s l -> ienv k ρ σ ι -> forallb (ok k) ρ ->
  closedL #|ρ| l -> iclosed ι #|σ| s -> wt_in Γ (subst σ 0 (inst_term ι s)) ->
  exists t', ∥ redp Σ Γ (subst σ 0 (inst_term ι s)) t' ∥ /\ den k v t' /\ ok k v.
Proof.
  move=> He El /ienv_inst_env Hρ Hok Hcl Hic [Γ' [Hlb [T HT]]].
  have He' := eval_reindex k _ _ _ He.
  have Hic' : ι = None \/ closedn #|σ| s by move: Hic; case: (ι) => [?|] /=; [right|left].
  have [t' [Hr Hd]] := (eval_sound_inst_all Σ wfΣ Γ' Hcc Hmk HPT).1 _ _ _ He' ι s σ El Hρ Hic' (iswelltyped_x HT).
  exists t'; split; first exact: ctx_lb_red Hlb Hr.
  split => //.
  move: Hok; rw ok_split => /andP [Hc Hl].
  rw /ok (eval_levels k _ _ _ He Hl) andbT -(codeok_ren (fun l => k - S l)).
  apply: (eval_codeok _ _ _ (ccode_closed Σ wfΣ Hcc)
    ((eval_wt_ar_inst_all Σ wfΣ Γ' Hcc Hmk HPT).1 _ _ _ He' ι s σ El Hρ Hic' (iswelltyped_x HT))).
  - rw forallb_map; apply: forallb_impl_Forall Hc.
    by apply/Forall_forall => x _; rw /reindex codeok_ren.
  - by rw length_map.
Qed.

Lemma iclosed_closedn ι n t : iclosed ι n t -> ι = None \/ closedn n t.
Proof. by case: ι => [?|] /=; [right|left]. Qed.

Lemma iclosed_lift ι n k t : iclosed ι k t -> iclosed ι k (lift n k t).
Proof. by case: ι => //= _ Hc; rw lift_closed. Qed.

Lemma otr_lift_ienv k ρ σ ι j m s b :
  ienv k ρ σ ι -> closedL (m + #|ρ|) b -> otr Σ s b -> iclosed ι (m + #|σ|) s ->
  otr Σ (lift j (m + #|σ|) s) b.
Proof.
  case: ι => [u|] /= Hρ Hb Hs Hc; first by rw lift_closed.
  by apply: otr_lift Hs; rw -(Forall2_length Hρ).
Qed.

(** Scoping. *)

Lemma red_open Γ t u :
  is_closed_context Γ -> is_open_term Γ t -> ∥ redp Σ Γ t u ∥ -> is_open_term Γ u.
Proof using wfΣ. by move=> HΓ Ht [Hr]; exact: (@redp_open _ _ Σ wfΣ _ _ _ HΓ Ht Hr). Qed.

Lemma open_lift1 (Γ : context) (d : context_decl) (t : term) :
  is_open_term Γ t -> is_open_term (Γ ,, d) (lift0 1 t).
Proof.
  move=> Ht; apply: on_free_vars_lift0.
  rw (_ : #|Γ ,, d| = 1 + #|Γ|) // -shiftnP_add.
Qed.

Lemma red_conv Γ t u :
  is_closed_context Γ -> is_open_term Γ t -> ∥ redp Σ Γ t u ∥ -> conv_sq Γ t u.
Proof. by move=> HΓ Ht [Hr]; constructor; exact: (@redp_convSpecηp _ _ Σ wfΣ). Qed.

Lemma conv_trans Γ t u v :
  is_closed_context Γ -> is_open_term Γ u -> conv_sq Γ t u -> conv_sq Γ u v -> conv_sq Γ t v.
Proof. by move=> HΓ Hu [H1] [H2]; constructor; exact: convηp_trans H1 H2. Qed.

Lemma conv_sym Γ t u : conv_sq Γ t u -> conv_sq Γ u t.
Proof. by move=> [H]; constructor; exact: convηp_sym. Qed.

Lemma conv_refl Γ t : conv_sq Γ t t.
Proof. by constructor; exact: convSpecηp_refl. Qed.


Lemma conv_red_both Ξ t1 t2 c1 c2 :
  is_closed_context Ξ -> is_open_term Ξ t1 -> is_open_term Ξ t2 ->
  ∥ redp Σ Ξ t1 c1 ∥ -> ∥ redp Σ Ξ t2 c2 ∥ -> conv_sq Ξ c1 c2 -> conv_sq Ξ t1 t2.
Proof.
  move=> HΞ H1 H2 Hr1 Hr2 Hc.
  apply: (conv_trans _ _ c1 _ HΞ (red_open _ _ _ HΞ H1 Hr1)); first exact: red_conv.
  apply: (conv_trans _ _ c2 _ HΞ (red_open _ _ _ HΞ H2 Hr2)) => //.
  exact: conv_sym (red_conv _ _ _ HΞ H2 Hr2).
Qed.

(** Closing an eta step: if [c1] and [c2] applied to a fresh variable reduce
    to convertible terms, then [c1 =η c2]. *)
Lemma eta_close Ξ na A c1 c2 c1' c2' :
  is_closed_context (Ξ ,, vass na A) -> is_open_term Ξ c1 -> is_open_term Ξ c2 ->
  ∥ redp Σ (Ξ ,, vass na A) (tApp (lift0 1 c1) (tRel 0)) c1' ∥ ->
  ∥ redp Σ (Ξ ,, vass na A) (tApp (lift0 1 c2) (tRel 0)) c2' ∥ ->
  conv_sq (Ξ ,, vass na A) c1' c2' -> conv_sq Ξ c1 c2.
Proof.
  move=> HΓA H1 H2 Hr1 Hr2 H12.
  have [HΞ HA] := on_free_vars_ctx_snoc_impl HΓA.
  move: HA; rw /on_free_vars_decl /test_decl /= => HA.
  have Ho1 : is_open_term (Ξ ,, vass na A) (tApp (lift0 1 c1) (tRel 0)).
    by rw /= (open_lift1 Ξ (vass na A) c1 H1).
  have Ho2 : is_open_term (Ξ ,, vass na A) (tApp (lift0 1 c2) (tRel 0)).
    by rw /= (open_lift1 Ξ (vass na A) c2 H2).
  have Happ : conv_sq (Ξ ,, vass na A) (tApp (lift0 1 c1) (tRel 0)) (tApp (lift0 1 c2) (tRel 0)).
    apply: (conv_trans _ _ c1' _ HΓA (red_open _ _ _ HΓA Ho1 Hr1)); first exact: red_conv.
    apply: (conv_trans _ _ c2' _ HΓA (red_open _ _ _ HΓA Ho2 Hr2)) => //.
    exact: conv_sym (red_conv _ _ _ HΓA Ho2 Hr2).
  case: Happ => Happ.
  apply: (conv_trans _ _ (tLambda na A (tApp (lift0 1 c1) (tRel 0))) _ HΞ).
    by rw /= HA shiftnP_add (open_lift1 Ξ (vass na A) c1 H1).
    by constructor; apply: convηp_sym; exact: convSpecηp_eta.
  apply: (conv_trans _ _ (tLambda na A (tApp (lift0 1 c2) (tRel 0))) _ HΞ).
    by rw /= HA shiftnP_add (open_lift1 Ξ (vass na A) c2 H2).
    by constructor; exact: convSpecηp_Lambda_bd.
  by constructor; exact: convSpecηp_eta.
Qed.

(** A term is eta-convertible with its expansion along a type
    ([Translate.eta_prod]; the eta rule of [=η] has no typing premise). *)
Lemma eta_prod_conv T : forall Γ t,
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ (eta_prod T t) ->
  conv_sq Γ (eta_prod T t) t.
Proof.
  elim: T; try (by move=> *; rw eta_prod_0 //; exact: conv_refl).
  move=> na A _ B IHB Γ t HΓ Ht; rw eta_prod_S /= => /andP [HA HX].
  rw shiftnP_add in HX.
  have HΓA : is_closed_context (Γ ,, vass na A).
    by rw on_free_vars_ctx_snoc HΓ /on_free_vars_decl /test_decl /=.
  have Ho : is_open_term (Γ ,, vass na A) (tApp (lift0 1 t) (tRel 0)).
    by rw /= (open_lift1 Γ (vass na A) t Ht).
  have [IH] := IHB (Γ ,, vass na A) _ HΓA Ho HX.
  apply: (conv_trans _ _ (tLambda na A (tApp (lift0 1 t) (tRel 0))) _ HΓ).
  - by rw /= HA shiftnP_add (open_lift1 Γ (vass na A) t Ht).
  - by constructor; exact: convSpecηp_Lambda_bd.
  - by constructor; exact: convSpecηp_eta.
Qed.

(** ** Applying values *)

Lemma eval_args_Lrels vs ρ : eval_args (List.rev vs ++ ρ) (Lrels #|vs|) vs.
Proof.
  elim: vs ρ => [|v vs IH] ρ /=; first by constructor.
  constructor.
  - by constructor; rw -app_assoc nth_error_app2 List.length_rev // Nat.sub_diag.
  - by rw -app_assoc; exact: IH.
Qed.

Lemma isApp_mkApps_ne h l t : mkApps h l = t -> ~~ isApp t -> h = t.
Proof. by move=> /mkApps_nisApp H /H []. Qed.

Lemma apply_nonnil f vs w : apply f vs w -> vs <> [].
Proof. by case=> // ρ n b [|x vs1] vs2 v1 v. Qed.

Lemma apply_den Γ k f vs w tf ts :
  apply f vs w -> den k f tf -> Forall2 (den k) vs ts -> ok k f -> forallb (ok k) vs ->
  wt_in Γ (mkApps tf ts) ->
  exists t', ∥ redp Σ Γ (mkApps tf ts) t' ∥ /\ den k w t' /\ ok k w.
Proof.
  move=> Ha Hf Hvs Hof Hovs Hwt.
  have Hne := apply_nonnil _ _ _ Ha.
  have Hlen := Forall2_length Hvs.
  have He : eval (List.rev vs ++ [f]) (Lapp (Lrel #|vs|) (Lrels #|vs|)) w.
    apply: eval_app (eval_args_Lrels vs [f]) _ Ha.
    by constructor; rw nth_error_app2 List.length_rev // Nat.sub_diag.
  have Hl : otr Σ (mkApps (tRel #|vs|) (rels #|vs|)) (Lapp (Lrel #|vs|) (Lrels #|vs|)).
    apply: o_app; [by case: (vs) Hne | exact: o_rel | exact: Forall2_otr_rels].
  have Hσ : Forall2 (den k) (List.rev vs ++ [f]) (List.rev ts ++ [tf]).
    by apply: Forall2_app; [exact: Forall2_rev | constructor].
  have Es : subst (List.rev ts ++ [tf]) 0 (mkApps (tRel #|vs|) (rels #|vs|)) = mkApps tf ts.
    rw subst_mkApps Hlen (subst_rels ts [tf]) /= Nat.sub_0_r nth_error_app2 List.length_rev //.
    by rw Nat.sub_diag /= lift0_p.
  have := eval_den Γ k _ _ _ _ _ He Hl Hσ _ _.
  rw Es; apply => //.
  - by rw forallb_app forallb_rev Hovs /= Hof.
  - rw /= length_app List.length_rev /=.
    apply/andP; split; first by apply/Nat.ltb_spec0; lia.
    by apply: closedL_Lrels; lia.
Qed.

(** ** Fresh variables *)

Lemma den_fresh k j : Forall2 (den (k + j)) (fresh k j) (rels j).
Proof.
  elim: j k => [|j IH] k /=; first by constructor.
  constructor.
  - rw /den /reindex /= (_ : k + S j - S k = j); first lia.
    by apply: (den_accu _ _ [] _ []) => //; constructor.
  - by rw (_ : k + S j = S k + j); [lia | exact: IH].
Qed.

Lemma ok_fresh K k j : k + j <= K -> forallb (ok K) (fresh k j).
Proof.
  elim: j k => [|j IH] k //= H.
  have -> : forallb (ok K) (fresh (S k) j) by apply: IH; lia.
  by rw andbT /ok /= andbT; apply/Nat.ltb_spec0; lia.
Qed.

Lemma length_fresh k j : #|fresh k j| = j.
Proof. by elim: j k => //= j IH k; rw IH. Qed.

Lemma fresh_snoc k j : fresh k (S j) = fresh k j ++ [fresh_var (k + j)].
Proof.
  elim: j k => [|j IH] k; first by rw /= Nat.add_0_r.
  rw -[fresh k (S (S j))]/(fresh_var k :: fresh (S k) (S j)) IH.
  by rw /= Nat.add_succ_r.
Qed.

Lemma ok_mono k k' v : k <= k' -> ok k v -> ok k' v.
Proof. by move=> H /andP [Hc Hl]; rw /ok Hc (levels_lt_mono _ _ _ H Hl). Qed.

Lemma forallb_ok_mono k k' vs : k <= k' -> forallb (ok k) vs -> forallb (ok k') vs.
Proof. by move=> H; elim: vs => //= v vs IH /andP [/(ok_mono _ _ _ H) -> /IH]. Qed.

Lemma den_lift_all k j vs ts :
  Forall2 (den k) vs ts -> forallb (ok k) vs -> Forall2 (den (k + j)) vs (map (lift0 j) ts).
Proof.
  elim=> //= v t vs' ts' Hd _ IH /andP [/andP [Hc Hl] Ho].
  by constructor; [exact: den_lift | exact: IH].
Qed.

Lemma ienv_fresh k j ρ σ ι : ienv k ρ σ ι -> forallb (ok k) ρ ->
  ienv (k + j) (List.rev (fresh k j) ++ ρ) (List.rev (rels j) ++ map (lift0 j) σ) ι.
Proof.
  case: ι => [u [ρ' [σ1 [-> [Hρ Hs]]]]|Hρ] Hoρ /=.
  - exists (List.rev (fresh k j) ++ ρ'), (List.rev (rels j) ++ map (lift0 j) σ1).
    rw app_assoc; split => //; split; last by apply: isubst_app; exact: isubst_map.
    apply: Forall2_app; first exact: Forall2_rev (den_fresh k j).
    by apply: den_lift_all Hρ _; move: Hoρ; rw forallb_app => /andP [].
  - apply: Forall2_app; first exact: Forall2_rev (den_fresh k j).
    exact: den_lift_all.
Qed.

Lemma denv_slot k ι ρv σ : denv k ι ρv σ -> ienv k (ρv ++ inst_slot ι) σ ι.
Proof. by case: ι => [u [σ1 [H Hs]]|H] /=; [exists ρv, σ1 | rw app_nil_r]. Qed.

Lemma denv_lift k j ι ρv σ : denv k ι ρv σ -> forallb (ok k) ρv -> denv (k + j) ι ρv (map (lift0 j) σ).
Proof.
  case: ι => [u [σ1 [H Hs]]|H] Ho /=; last exact: den_lift_all.
  by exists (map (lift0 j) σ1); split; [exact: den_lift_all | exact: isubst_map].
Qed.

Lemma denv_fresh k j ι ρv σ : denv k ι ρv σ -> forallb (ok k) ρv ->
  denv (k + j) ι (List.rev (fresh k j) ++ ρv) (List.rev (rels j) ++ map (lift0 j) σ).
Proof.
  case: ι => [u [σ1 [H Hs]]|H] Ho /=.
  - exists (List.rev (rels j) ++ map (lift0 j) σ1); split; last by apply: isubst_app; exact: isubst_map.
    by apply: Forall2_app; [exact: Forall2_rev (den_fresh k j) | exact: den_lift_all].
  - by apply: Forall2_app; [exact: Forall2_rev (den_fresh k j) | exact: den_lift_all].
Qed.

Lemma ok_fresh_env k j ρ : forallb (ok k) ρ -> forallb (ok (k + j)) (List.rev (fresh k j) ++ ρ).
Proof.
  move=> Hoρ; rw forallb_app forallb_rev ok_fresh //.
  by apply: forallb_ok_mono Hoρ; lia.
Qed.

(** ** Going under one binder by eta *)

Lemma eta_step Ξ K v1 v2 w1 w2 c1 c2 :
  #|Ξ| = K -> den K v1 c1 -> den K v2 c2 -> ok K v1 -> ok K v2 ->
  R Ξ c1 c2 -> clos_term Σ c1 \/ clos_term Σ c2 ->
  apply v1 [fresh_var K] w1 -> apply v2 [fresh_var K] w2 ->
  (forall Ξ' c1' c2', #|Ξ'| = S K -> den (S K) w1 c1' -> den (S K) w2 c2' ->
     ok (S K) w1 -> ok (S K) w2 -> R Ξ' c1' c2' -> conv_sq Ξ' c1' c2') ->
  conv_sq Ξ c1 c2.
Proof.
  move=> HK Hd1 Hd2 Ho1 Ho2 HR12 Hcl Ha1 Ha2 IH.
  have [na [A HRA]] := inv_eta _ _ HR _ _ _ HR12 Hcl.
  have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HRA.
  have Hx : Forall2 (den (S K)) [fresh_var K] [tRel 0].
    by have := den_fresh K 1; rw Nat.add_1_r.
  have Hox : forallb (ok (S K)) [fresh_var K] by apply: (ok_fresh _ K 1); lia.
  have Hl1 : den (S K) v1 (lift0 1 c1).
    by rw -Nat.add_1_r; move: Ho1 => /andP [Hc Hl]; exact: den_lift.
  have Hl2 : den (S K) v2 (lift0 1 c2).
    by rw -Nat.add_1_r; move: Ho2 => /andP [Hc Hl]; exact: den_lift.
  have [c1' [Hr1 [Hd1' Hw1']]] :=
    apply_den (Ξ ,, vass na A) (S K) _ _ _ _ _ Ha1 Hl1 Hx (ok_mono K (S K) _ ltac:(lia) Ho1) Hox Hw1.
  have [c2' [Hr2 [Hd2' Hw2']]] :=
    apply_den (Ξ ,, vass na A) (S K) _ _ _ _ _ Ha2 Hl2 Hx (ok_mono K (S K) _ ltac:(lia) Ho2) Hox Hw2.
  have HR' := inv_red _ _ HR _ _ _ _ _ HRA Hr1 Hr2.
  have [HΓA _] := inv_scope _ _ HR _ _ _ HRA.
  have [_ [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
  apply: (eta_close Ξ na A c1 c2 c1' c2' HΓA Hs1 Hs2 Hr1 Hr2).
  by apply: IH => //=; rw HK.
Qed.

(** ** Peeling the binders of a closure whose source is known *)

Lemma peel_body Γ Δ k j ρ σ ι n b t w :
  #|Γ| = k -> #|Δ| = j -> 0 < j <= n ->
  ienv k ρ σ ι -> forallb (ok k) ρ -> closedL (n + #|ρ|) b ->
  otr Σ (mkApps (lift0 (n - j) t) (rels (n - j))) b -> lam_like Σ (n - j) t ->
  iclosed ι (j + #|σ|) t ->
  apply (Vclos ρ n b) (fresh k j) w ->
  (n = j -> wt_in (Γ ,,, Δ) (subst σ j (inst_term ι t))) ->
  exists c, ∥ redp Σ (Γ ,,, Δ) (subst σ j (inst_term ι t)) c ∥ /\ den (k + j) w c /\ ok (k + j) w.
Proof.
  move=> HΓ HΔ Hj Hρ Hoρ Hb Ht HL Hic Ha Hwt.
  have Hict : iclosed ι (n + #|σ|) (mkApps (lift0 (n - j) t) (rels (n - j))).
    case: (ι) Hic => //= _ Hc.
    by rw (_ : n + #|σ| = (n - j) + (j + #|σ|)); [lia | exact: closedn_lift_rels].
  have Es := otr_lift_ienv k ρ σ ι j n _ b Hρ Hb Ht Hict.
  rw lift_mkApps map_lift_rels in Es; first lia.
  rw (_ : n + #|σ| = j + #|σ| + (n - j)) in Es; first lia.
  rw -(permute_lift t j (j + #|σ|) (n - j) 0 (Nat.le_0_l _)) in Es.
  have Esub := subst_peel σ j 0 (inst_term ι t); rw /= -inst_term_lift in Esub.
  have Hρ' := ienv_fresh k j ρ σ ι Hρ Hoρ.
  have Hoρ' := ok_fresh_env k j ρ Hoρ.
  have Hic' := iclosed_lift ι j (j + #|σ|) t Hic.
  case/apply_clos_inv: Ha => [[_ [Hl He]]|[[_ [Hl ->]]|[vs1 [vs2 [v1 [E [_ [Hl1 [Hne _]]]]]]]]].
  - rw length_fresh in Hl; subst n.
    move: Es; rw Nat.sub_diag /= lift0_p => Es.
    have := eval_den_inst (Γ ,,, Δ) (k + j) _ _ _ (lift j (j + #|σ|) t) _ ι He Es Hρ' Hoρ' _ _ _.
    rw Esub; apply => //.
    + by rw length_app List.length_rev length_fresh.
    + by rw length_peel_env.
    + exact: Hwt.
  - rw length_fresh in Hl *.
    exists (subst σ j (inst_term ι t)); split; first by constructor; apply: redp_refl.
    split.
    + rw /den -Esub.
      apply: den_clos_gen; [exact: ienv_inst_env Hρ' | lia | exact: lam_like_lift HL | exact: Es |].
      by apply: iclosed_closedn; rw length_peel_env.
    + move: Hoρ'; rw ok_split => /andP [Hc Hl'].
      rw /ok /= Hc Hl' /= andbT.
      by apply: closedL_up Hb _; rw length_app List.length_rev length_fresh; lia.
  - move: (f_equal (@length _) E); rw length_app length_fresh Hl1.
    by case: (vs2) Hne => //= *; lia.
Qed.

(** ** The statement proved by induction on conversion derivations *)

(** [peel k j v v']: [v'] is [v] applied to [j] fresh variables (when
    [j > 0], [v] is a closure of arity at least [j]). *)
Definition peel (k j : nat) (v v' : value) : Prop :=
  (j = 0 /\ v' = v) \/
  (exists ρ n b, v = Vclos ρ n b /\ 0 < j <= n /\ apply v (fresh k j) v').

(** Soundness at depth [k], after peeling [j] binders off both sides (the
    return types of matches and the codomains of products are compared
    under their binders). *)
Definition sound_val (pb : conv_pb) (k : nat) (v1 v2 : value) : Prop :=
  forall j Ξ v1' v2' t1 t2, #|Ξ| = k + j ->
  peel k j v1 v1' -> peel k j v2 v2' -> ok k v1 -> ok k v2 ->
  ok (k + j) v1' -> ok (k + j) v2' ->
  den (k + j) v1' t1 -> den (k + j) v2' t2 ->
  R Ξ t1 t2 -> pb_sq pb Ξ t1 t2.

(** The statement for [conv_fun pb]: as [sound_val pb], except that for
    [Cumul] nothing is claimed while both peeled values are still closures.
    Cumulativity does not cross an abstraction ([cumul_Lambda] compares
    the bodies for conversion), so [conv_fun Cumul], which compares the
    bodies of two closures for cumulativity, is only sound once the
    closures are fully applied; it is used on the codomains of products
    ([cw_prod]), which are types and hence not abstractions. *)
Definition sound_fun (pb : conv_pb) (k : nat) (v1 v2 : value) : Prop :=
  forall j Ξ v1' v2' t1 t2, #|Ξ| = k + j ->
  peel k j v1 v1' -> peel k j v2 v2' -> ok k v1 -> ok k v2 ->
  ok (k + j) v1' -> ok (k + j) v2' ->
  den (k + j) v1' t1 -> den (k + j) v2' t2 ->
  R Ξ t1 t2 -> (pb = Cumul -> ~ (is_clos v1' /\ is_clos v2')) -> pb_sq pb Ξ t1 t2.

(** Two closures can be applied to as many fresh variables as the smaller
    arity (the re-entries of [decompose_vfun2] terminate). *)
Definition can_peel (k : nat) (v1 v2 : value) : Prop :=
  forall ρ1 n1 b1 ρ2 n2 b2, v1 = Vclos ρ1 n1 b1 -> v2 = Vclos ρ2 n2 b2 ->
  exists w1 w2, apply v1 (fresh k (Nat.min n1 n2)) w1 /\ apply v2 (fresh k (Nat.min n1 n2)) w2.

Definition P_val (pb : conv_pb) (k : nat) (v1 v2 : value) : Prop := can_peel k v1 v2 /\ sound_val pb k v1 v2.
Definition P_fun (pb : conv_pb) (k : nat) (v1 v2 : value) : Prop := can_peel k v1 v2 /\ sound_fun pb k v1 v2.

Lemma conv_pb_sq pb Γ t u : conv_sq Γ t u -> pb_sq pb Γ t u.
Proof. by move=> [H]; constructor; exact: convSpecηp_pbηp. Qed.

Lemma pb_red_both pb Ξ t1 t2 c1 c2 :
  is_closed_context Ξ -> is_open_term Ξ t1 -> is_open_term Ξ t2 ->
  ∥ redp Σ Ξ t1 c1 ∥ -> ∥ redp Σ Ξ t2 c2 ∥ -> pb_sq pb Ξ c1 c2 -> pb_sq pb Ξ t1 t2.
Proof.
  by move=> HΞ H1 H2 [Hr1] [Hr2] [Hc]; constructor; exact: (@pbηp_redp_both _ _ Σ wfΣ) Hr1 Hr2 Hc.
Qed.

Lemma P_val_conv pb k v1 v2 : P_val Conv k v1 v2 -> P_val pb k v1 v2.
Proof.
  move=> [Hp Hs]; split=> // j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2 Ho1 Ho2 Ho1' Ho2' Hd1 Hd2 HR12.
  by apply: conv_pb_sq; exact: (Hs j Ξ v1' v2' t1 t2).
Qed.

Lemma P_fun_val k v1 v2 : P_fun Conv k v1 v2 -> P_val Conv k v1 v2.
Proof.
  move=> [Hp Hs]; split=> // j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2 Ho1 Ho2 Ho1' Ho2' Hd1 Hd2 HR12.
  exact: (Hs j Ξ v1' v2' t1 t2).
Qed.

Lemma apply_step k j ρ n b w :
  apply (Vclos ρ n b) (fresh k (S j)) w -> j < n ->
  apply (Vclos (List.rev (fresh k j) ++ ρ) (n - j) b) [fresh_var (k + j)] w.
Proof.
  rw fresh_snoc => Ha Hj.
  case/apply_clos_inv: Ha => [[_ [Hl He]]|[[_ [Hl ->]]|[vs1 [vs2 [v1 [E [_ [Hl1 [Hne _]]]]]]]]].
  - rw length_app length_fresh /= in Hl.
    apply: apply_exact => //=; first lia.
    by move: He; rw List.rev_app_distr -app_assoc.
  - rw length_app length_fresh /= in Hl *.
    rw (_ : n - (j + 1) = n - j - 1); first lia.
    rw List.rev_app_distr -app_assoc.
    by apply: (apply_partial _ _ _ [fresh_var (k + j)]) => //=; lia.
  - move: (f_equal (@length _) E); rw !length_app length_fresh /= Hl1.
    by case: (vs2) Hne => //= *; lia.
Qed.

Lemma ok_partial k j ρ n b :
  ok k (Vclos ρ n b) -> j <= n -> ok (k + j) (Vclos (List.rev (fresh k j) ++ ρ) (n - j) b).
Proof.
  move=> /andP [/= /andP [Hc Hb] Hl] Hj.
  have Ho : forallb (ok (k + j)) (List.rev (fresh k j) ++ ρ).
    rw forallb_app forallb_rev ok_fresh //.
    by rw ok_split Hc /=; apply: forallb_impl_Forall Hl; apply/Forall_forall => x _;
      apply: levels_lt_mono; lia.
  move: Ho; rw ok_split => /andP [Hc' Hl'].
  rw /ok /= Hc' Hl' /= andbT.
  by apply: closedL_up Hb _; rw length_app List.length_rev length_fresh; lia.
Qed.

Lemma den_clos_term K ρ n b t : den K (Vclos ρ n b) t -> clos_term Σ t.
Proof. by rw /den /reindex /= => H; do 3 eexists; exact: H. Qed.

Lemma den_is_clos K v t : den K v t -> is_clos v -> clos_term Σ t.
Proof. by case: v => // ρ n b /den_clos_term. Qed.

(** [conv_fun]: from the comparison of the two closures applied to
    [min n1 n2] fresh variables, by eta steps. *)
Lemma fun_sound k ρ1 n1 b1 ρ2 n2 b2 w1 w2 :
  apply (Vclos ρ1 n1 b1) (fresh k (Nat.min n1 n2)) w1 ->
  apply (Vclos ρ2 n2 b2) (fresh k (Nat.min n1 n2)) w2 ->
  sound_val Conv (k + Nat.min n1 n2) w1 w2 ->
  sound_val Conv k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2).
Proof.
  set m := Nat.min n1 n2 => Ha1 Ha2 IH.
  have Hm : 0 < m.
    move: Ha1; rw /m; case: (Nat.min n1 n2) => [|m'] /= Ha; last lia.
    by have := apply_nonnil _ _ _ Ha.
  set V1 := fun j => if j <? m then Vclos (List.rev (fresh k j) ++ ρ1) (n1 - j) b1 else w1.
  set V2 := fun j => if j <? m then Vclos (List.rev (fresh k j) ++ ρ2) (n2 - j) b2 else w2.
  have Hok1 := ok_partial k _ ρ1 n1 b1.
  have Hok2 := ok_partial k _ ρ2 n2 b2.
  (* the claim, by descending induction on [j] *)
  have claim : forall d j Ξ c1 c2, m - j = d -> j <= m -> #|Ξ| = k + j ->
      ok (k + j) (V1 j) -> ok (k + j) (V2 j) ->
      den (k + j) (V1 j) c1 -> den (k + j) (V2 j) c2 -> R Ξ c1 c2 -> conv_sq Ξ c1 c2.
  { elim=> [|d IHd] j Ξ c1 c2 Hd Hj HΞ Ho1 Ho2 Hd1 Hd2 HR12.
    - have Ej : j = m by lia.
      move: Ho1 Ho2 Hd1 Hd2; rw /V1 /V2 Ej Nat.ltb_irrefl => Ho1 Ho2 Hd1 Hd2.
      subst j; apply: (IH 0 Ξ w1 w2); rw ?Nat.add_0_r //; try by left.
    - have Hjm : j < m by lia.
      move: Ho1 Ho2 Hd1 Hd2; rw /V1 /V2 (proj2 (Nat.ltb_lt _ _) Hjm) => Ho1 Ho2 Hd1 Hd2.
      have HA1 : apply (Vclos (List.rev (fresh k j) ++ ρ1) (n1 - j) b1) [fresh_var (k + j)] (V1 (S j)).
      { rw /V1; case: Nat.ltb_spec => H.
        - rw (_ : n1 - S j = n1 - j - 1); first lia.
          rw fresh_snoc List.rev_app_distr -app_assoc.
          by apply: (apply_partial _ _ _ [fresh_var (k + j)]) => //=; lia.
        - have Ej : S j = m by lia.
          by apply: apply_step; [rw Ej | lia]. }
      have HA2 : apply (Vclos (List.rev (fresh k j) ++ ρ2) (n2 - j) b2) [fresh_var (k + j)] (V2 (S j)).
      { rw /V2; case: Nat.ltb_spec => H.
        - rw (_ : n2 - S j = n2 - j - 1); first lia.
          rw fresh_snoc List.rev_app_distr -app_assoc.
          by apply: (apply_partial _ _ _ [fresh_var (k + j)]) => //=; lia.
        - have Ej : S j = m by lia.
          by apply: apply_step; [rw Ej | lia]. }
      apply: (eta_step Ξ (k + j) _ _ _ _ c1 c2 HΞ Hd1 Hd2 Ho1 Ho2 HR12 _ HA1 HA2).
        by left; exact: den_clos_term Hd1.
      move=> Ξ' c1' c2' HΞ' Hd1' Hd2' Ho1' Ho2' HR'.
      rw -Nat.add_succ_r in HΞ' Hd1' Hd2' Ho1' Ho2'.
      by apply: (IHd (S j)) => //; lia. }
  move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2 Ho1 Ho2 Ho1' Ho2' Hd1 Hd2 HR12.
  (* the peeled values are [V1 j], [V2 j] *)
  have [Hjm [E1 E2]] : j <= m /\ v1' = V1 j /\ v2' = V2 j.
  { case: Hp1 => [[Ej ->]|[ρ [n [b [[? ? ?] [Hj1 Ha1']]]]]]; subst.
    -  case: Hp2 => [[_ ->]|[ρ' [n' [b' [_ [Hj2 _]]]]]]; last lia.
      by rw /V1 /V2 (proj2 (Nat.ltb_lt _ _) Hm) /= !Nat.sub_0_r; split; [lia|].
    - case: Hp2 => [[Hj0 _]|[ρ' [n' [b' [[? ? ?] [Hj2 Ha2']]]]]]; subst; first lia.
      have Hjm : j <= m by rw /m; lia.
      split => //.
      rw /V1 /V2; case: Nat.ltb_spec => H.
      + case/apply_clos_inv: Ha1' => [[_ [Hl _]]|[[_ [_ ->]]|[vs1 [vs2 [v [E [_ [Hl1 [Hne _]]]]]]]]].
        * rw length_fresh in Hl; rw /m in H; lia.
        * case/apply_clos_inv: Ha2' => [[_ [Hl _]]|[[_ [_ ->]]|[vs1 [vs2 [v [E [_ [Hl1 [Hne _]]]]]]]]].
          -- rw length_fresh in Hl; rw /m in H; lia.
          -- by rw length_fresh.
          -- move: (f_equal (@length _) E); rw length_app length_fresh Hl1.
             by case: (vs2) Hne => //= *; lia.
        * move: (f_equal (@length _) E); rw length_app length_fresh Hl1.
          by case: (vs2) Hne => //= *; lia.
      + have Ej : j = m by lia.
        rw Ej in Ha1' Ha2'.
        by split; [exact: apply_det Ha1' Ha1 | exact: apply_det Ha2' Ha2]. }
  subst v1' v2'.
  exact: (claim (m - j) j Ξ t1 t2).
Qed.

(** [conv_fun pb]: for [Conv], [fun_sound]; for [Cumul], the claim is
    restricted to fully applied closures ([sound_fun]), where it is the
    comparison of the results. *)
Lemma fun_sound_pb pb k ρ1 n1 b1 ρ2 n2 b2 w1 w2 :
  apply (Vclos ρ1 n1 b1) (fresh k (Nat.min n1 n2)) w1 ->
  apply (Vclos ρ2 n2 b2) (fresh k (Nat.min n1 n2)) w2 ->
  sound_val pb (k + Nat.min n1 n2) w1 w2 ->
  sound_fun pb k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2).
Proof.
  case: pb => Ha1 Ha2 IH.
  - move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2 Ho1 Ho2 Ho1' Ho2' Hd1 Hd2 HR12 _.
    exact: (fun_sound _ _ _ _ _ _ _ _ _ Ha1 Ha2 IH j Ξ v1' v2' t1 t2).
  - move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2 Ho1 Ho2 Ho1' Ho2' Hd1 Hd2 HR12 /(_ erefl) Hnc.
    set m := Nat.min n1 n2 in Ha1 Ha2 IH.
    case: Hp1 => [[Ej E1]|[ρ [n [b [[? ? ?] [Hj1 Ha1']]]]]]; subst.
    + case: Hp2 => [[_ E2]|[ρ' [n' [b' [_ [Hj2 _]]]]]]; last lia.
      by case: Hnc; subst.
    + case: Hp2 => [[Hj0 _]|[ρ' [n' [b' [[? ? ?] [Hj2 Ha2']]]]]]; subst; first lia.
      have Hjm : j <= m by rw /m; lia.
      case: (Nat.eq_dec j m) => Ej.
      * subst j.
        have E1 : v1' = w1 by exact: apply_det Ha1' Ha1.
        have E2 : v2' = w2 by exact: apply_det Ha2' Ha2.
        subst v1' v2'.
        apply: (IH 0 Ξ w1 w2 t1 t2); rw ?Nat.add_0_r //; by left.
      * exfalso; apply: Hnc; split.
        -- case/apply_clos_inv: Ha1' => [[_ [Hl _]]|[[_ [_ ->]]|[vs1 [vs2 [v [E [_ [Hl1 [Hne _]]]]]]]]] //.
           ++ rw length_fresh in Hl; rw /m in Hjm Ej; lia.
           ++ move: (f_equal (@length _) E); rw length_app length_fresh Hl1.
              by case: (vs2) Hne => //= *; lia.
        -- case/apply_clos_inv: Ha2' => [[_ [Hl _]]|[[_ [_ ->]]|[vs1 [vs2 [v [E [_ [Hl1 [Hne _]]]]]]]]] //.
           ++ rw length_fresh in Hl; rw /m in Hjm Ej; lia.
           ++ move: (f_equal (@length _) E); rw length_app length_fresh Hl1.
              by case: (vs2) Hne => //= *; lia.
Qed.

(** ** Products, constructors, arguments *)

(** The codomain of a compared product is a type, and its reducts are not
    denoted by closures (abstractions and partially applied constructors
    have product types). *)
Lemma cod_not_clos Ξ na1 A1 B1 t2 c1 K w1 :
  R Ξ (tProd na1 A1 B1) t2 -> ∥ redp Σ (Ξ ,, vass na1 A1) B1 c1 ∥ ->
  den K w1 c1 -> is_clos w1 -> False.
Proof.
  move=> HR12 Hr Hd Hcl.
  exact: (inv_prod_cod _ _ HR _ _ _ _ _ _ HR12 Hr (den_is_clos _ _ _ Hd Hcl)).
Qed.

Lemma peel_nonclos k j v v' : peel k j v v' -> ~~ is_clos v -> j = 0 /\ v' = v.
Proof. by case=> // [[ρ [n [b [-> _]]]]]. Qed.

Lemma apply_fresh_le k j m ρ n b w :
  apply (Vclos ρ n b) (fresh k m) w -> 0 < j <= m -> m <= n ->
  exists v', apply (Vclos ρ n b) (fresh k j) v'.
Proof.
  move=> Ha Hj Hm; case: (Nat.lt_ge_cases j n) => H.
  - eexists; apply: apply_partial; last by rw length_fresh.
    by case: (j) Hj => //= *; lia.
  - have Ej : j = m by lia.
    by subst; exists w.
Qed.

Lemma peel_exists k j ρ1 n1 b1 ρ2 n2 b2 :
  can_peel k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2) -> 0 < j <= Nat.min n1 n2 ->
  exists v1' v2', apply (Vclos ρ1 n1 b1) (fresh k j) v1' /\ apply (Vclos ρ2 n2 b2) (fresh k j) v2'.
Proof.
  move=> /(_ _ _ _ _ _ _ erefl erefl) [w1 [w2 [Ha1 Ha2]]] Hj.
  have [v1' H1] := apply_fresh_le _ _ _ _ _ _ _ Ha1 Hj ltac:(lia).
  have [v2' H2] := apply_fresh_le _ _ _ _ _ _ _ Ha2 Hj ltac:(lia).
  by exists v1', v2'.
Qed.

Lemma ctor_tag_pos ind c mib oib cdecl tag :
  ctor_info Σ ind c mib oib cdecl tag -> cstr_arity cdecl <> 0 -> 0 < tag.
Proof.
  move=> /(ctor_info_inductive Σ) [_ [Hn ->]] Ha.
  by rw /ctor_tag (nth_map_arity _ _ _ Hn); case: Nat.eqb_spec => //; lia.
Qed.

Lemma open_zip_inner (Ξ : context) (c : term) (st : list frame) : is_open_term Ξ (zip c st) -> is_open_term Ξ c.
Proof.
  elim: st c => //= [[a|ci p brs|f ts|p]] st IH c /IH /=.
  - by case/andP.
  - by move=> /and5P [].
  - by rw on_free_vars_mkApps forallb_app /= => /andP [_ /andP [_ /andP []]].
  - done.
Qed.

Lemma Forall2_conv_All2 Ξ l1 l2 : Forall2 (conv_sq Ξ) l1 l2 -> ∥ All2 (convSpecηp Σ Ξ) l1 l2 ∥.
Proof. by elim=> [|x y l l' [Hxy] _ [IH]]; constructor; constructor. Qed.

Lemma mkApps_conv Ξ h1 h2 l1 l2 :
  is_closed_context Ξ -> is_open_term Ξ (mkApps h1 l1) -> is_open_term Ξ (mkApps h2 l2) ->
  conv_sq Ξ h1 h2 -> Forall2 (conv_sq Ξ) l1 l2 -> conv_sq Ξ (mkApps h1 l1) (mkApps h2 l2).
Proof.
  move=> HΞ + + + Hl; elim: Hl h1 h2 => //= x y l l' [Hxy] _ IH h1 h2 Ho1 Ho2 [Hh].
  apply: IH => //.
  have Ho1' : is_open_term Ξ (tApp h1 x).
    by apply: (open_zip_inner _ _ (map F_app l)); rw zip_apps.
  have Ho2' : is_open_term Ξ (tApp h2 y).
    by apply: (open_zip_inner _ _ (map F_app l')); rw zip_apps.
  by constructor; apply: convSpecηp_App.
Qed.

(** The arguments of an application, left to right. *)
Lemma args_sound Ξ k vs1 vs2 ts1 ts2 c1 c2 o1 o2 :
  Forall2 (P_val Conv k) vs1 vs2 -> #|Ξ| = k ->
  Forall2 (den k) vs1 ts1 -> Forall2 (den k) vs2 ts2 ->
  forallb (ok k) vs1 -> forallb (ok k) vs2 ->
  spine_conv Ξ c1 c2 -> conv_sq Ξ c1 c2 -> #|o1| = #|o2| ->
  R Ξ (zip c1 (map F_app ts1 ++ o1)) (zip c2 (map F_app ts2 ++ o2)) ->
  conv_sq Ξ (mkApps c1 ts1) (mkApps c2 ts2) /\ spine_conv Ξ (mkApps c1 ts1) (mkApps c2 ts2).
Proof.
  move=> HP HΞ; elim: HP ts1 ts2 c1 c2 => [|v1 v2 vs1' vs2' [_ Hs] HP' IH] ts1 ts2 c1 c2 Hd1 Hd2.
  - by inversion Hd1; inversion Hd2; move=> *.
  - inversion Hd1 as [|? t1 ? ts1' Ht1 Hts1]; inversion Hd2 as [|? t2 ? ts2' Ht2 Hts2]; subst.
    move=> /= /andP [Ho1 Hos1] /andP [Ho2 Hos2] Hrg Hc Ho HR12.
    have Hlen : #|map F_app ts1' ++ o1| = #|map F_app ts2' ++ o2|.
      by rw !length_app !length_map -(Forall2_length Hts1) -(Forall2_length Hts2)
           (Forall2_length HP') Ho.
    have HRa := inv_frame _ _ HR Ξ c1 c2 (F_app t1) (F_app t2) _ _ HR12 Hlen Hrg Hc; rw /= in HRa.
    have Hta : conv_sq Ξ t1 t2.
      apply: (Hs 0 Ξ v1 v2) => //; rw ?Nat.add_0_r //; by left.
    have Hrt : spine_conv Ξ (tApp c1 t1) (tApp c2 t2) by constructor.
    apply: (IH ts1' ts2' (tApp c1 t1) (tApp c2 t2)) => //.
    have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
    rw zip_app in Hs1; rw zip_app in Hs2.
    have := open_zip_inner _ _ _ Hs1; rw /= zip_apps /= => Hs1'.
    have := open_zip_inner _ _ _ Hs2; rw /= zip_apps /= => Hs2'.
    have Ho1' : is_open_term Ξ (tApp c1 t1).
      by apply: (open_zip_inner _ _ (map F_app ts1')); rw zip_apps.
    have Ho2' : is_open_term Ξ (tApp c2 t2).
      by apply: (open_zip_inner _ _ (map F_app ts2')); rw zip_apps.
    case: Hc => Hc; case: Hta => Hta.
    by constructor; apply: convSpecηp_App.
Qed.

(** Constructors and inductive types with instances equal in the
    constraints are convertible ([cumul_Construct], [cumul_Ind]: equality
    is the strongest variance, [cmp_instance_opt_variance]). *)
Lemma ctor_inst_conv Γ i c u1 u2 :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  conv_sq Γ (tConstruct i c u1) (tConstruct i c u2).
Proof.
  move=> Hu; constructor; apply: convηp_eta; apply: convη_spec.
  apply: (cumul_Construct _ _ _ _ _ _ _ [] []); last by constructor.
  by rw /cumul_Construct_univ /cmp_global_instance_gen; apply: cmp_instance_opt_variance.
Qed.

Lemma ind_inst_conv Γ i u1 u2 :
  cmp_universe_instance (compare_universe Σ Conv) u1 u2 ->
  conv_sq Γ (tInd i u1) (tInd i u2).
Proof.
  move=> Hu; constructor; apply: convηp_eta; apply: convη_spec.
  apply: (cumul_Ind _ _ _ _ _ _ [] []); last by constructor.
  by rw /cumul_Ind_univ /cmp_global_instance_gen; apply: cmp_instance_opt_variance.
Qed.

Lemma ctor_sound Ξ k i1 c1 u1 pars1 vs1 i2 c2 u2 pars2 vs2 ts1 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag :
  Forall2 (P_val Conv k) vs1 vs2 -> #|Ξ| = k ->
  ctor_info Σ i1 c1 mib1 oib1 cd1 tag -> ctor_info Σ i2 c2 mib2 oib2 cd2 tag ->
  #|pars1| = ind_npars mib1 -> #|pars2| = ind_npars mib2 ->
  cstr_arity cd1 = #|vs1| -> cstr_arity cd2 = #|vs2| ->
  Forall2 (den k) vs1 ts1 -> Forall2 (den k) vs2 ts2 ->
  forallb (ok k) vs1 -> forallb (ok k) vs2 ->
  R Ξ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)) ->
  conv_sq Ξ (mkApps (tConstruct i1 c1 u1) (pars1 ++ ts1)) (mkApps (tConstruct i2 c2 u2) (pars2 ++ ts2)).
Proof.
  move=> HP HΞ Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 Hd1 Hd2 Ho1 Ho2 HR12.
  have Hl1 := Forall2_length Hd1; have Hl2 := Forall2_length Hd2.
  have Hl := Forall2_length HP.
  have [E1 [E2 [E3 Hpars]]] := inv_ctor _ _ HR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR12 Hi1 Hi2 Hp1 Hp2
    ltac:(by rw Ha1 Hl1) ltac:(by rw Ha2 Hl2) ltac:(by rw -Hl1 -Hl2).
  subst i2 c2.
  have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
  rw !mkApps_app in Hs1 Hs2 HR12 *.
  have Ho1' : is_open_term Ξ (mkApps (tConstruct i1 c1 u1) pars1).
    by apply: (open_zip_inner _ _ (map F_app ts1)); rw zip_apps.
  have Ho2' : is_open_term Ξ (mkApps (tConstruct i1 c1 u2) pars2).
    by apply: (open_zip_inner _ _ (map F_app ts2)); rw zip_apps.
  have Hrg : spine_conv Ξ (mkApps (tConstruct i1 c1 u1) pars1) (mkApps (tConstruct i1 c1 u2) pars2).
    by apply: spine_conv_mkApps => //; constructor.
  apply: (proj1 (args_sound Ξ k vs1 vs2 ts1 ts2 _ _ [] [] _ _ _ _ _ _ Hrg _ _ _)) => //.
  - exact: mkApps_conv (ctor_inst_conv _ _ _ _ _ E3) Hpars.
  - by rw !app_nil_r !zip_apps.
Qed.

Lemma can_peel_nonclos k v1 v2 : ~~ is_clos v1 -> can_peel k v1 v2.
Proof. by move=> H ρ1 n1 b1 ρ2 n2 b2 E; rw E in H. Qed.

Lemma ok_block k tag vs : ok k (Vblock tag vs) = forallb (ok k) vs.
Proof. by rw /ok /= ok_split. Qed.

(** Two equal immediates: the same constant constructor (the tags are
    equal, [ctor_info_int_tag]), or the same literal ([den_uint]); a
    literal and a constructor are not compared ([inv_int_ctor]). *)
Lemma int_sound k i : P_val Conv k (Vint i) (Vint i).
Proof.
  split; first exact: can_peel_nonclos.
  move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2.
  case/peel_nonclos: Hp1 => // Ej ->; subst j; case/peel_nonclos: Hp2 => // _ ->.
  rw Nat.add_0_r in HΞ * => _ _ _ _ Hd1 Hd2 HR12.
  rw /den /reindex /= in Hd1 Hd2; move: HΞ HR12.
  inversion Hd1 as [| i1 c1 u1 pars1 mib1 oib1 cd1 tag1 Hi1 Hp1 Ha1 | | | | | | i1' | | | | | | | |]; subst;
  inversion Hd2 as [| i2 c2 u2 pars2 mib2 oib2 cd2 tag2 Hi2 Hp2 Ha2 | | | | | | i2' | | | | | | | |]; subst => HΞ HR12.
  - have Et : tag1 = tag2.
      rw -(ctor_info_int_tag Σ _ _ _ _ _ _ Hi1) -(ctor_info_int_tag Σ _ _ _ _ _ _ Hi2).
      by match goal with E : tag_int _ = tag_int _ |- _ => rw E end.
    subst tag2.
    have := ctor_sound Ξ k i1 c1 u1 pars1 [] i2 c2 u2 pars2 [] [] [] _ _ _ _ _ _ tag1
      (Forall2_nil _) HΞ Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 (Forall2_nil _) (Forall2_nil _) erefl erefl.
    by rw !app_nil_r; apply.
  - by case: (inv_int_ctor _ _ HR _ _ _ _ _ _ (or_intror HR12)).
  - by case: (inv_int_ctor _ _ HR _ _ _ _ _ _ (or_introl HR12)).
  - by constructor; exact: pbηp_refl.
Qed.

Lemma block_sound k tag vs1 vs2 :
  0 < tag -> Forall2 (P_val Conv k) vs1 vs2 -> P_val Conv k (Vblock tag vs1) (Vblock tag vs2).
Proof.
  move=> Htag HP; split; first exact: can_peel_nonclos.
  move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2.
  case/peel_nonclos: Hp1 => // Ej ->; subst j; case/peel_nonclos: Hp2 => // _ ->.
  rw Nat.add_0_r in HΞ *; rw ok_block ok_block => Ho1 Ho2 _ _ Hd1 Hd2 HR12.
  rw /den /reindex /= in Hd1 Hd2; move: HΞ.
  inversion Hd1 as [| | i1 c1 u1 pars1 ? ts1 mib1 oib1 cd1 ? Hi1 Hp1 Ha1 Hpos1 Hts1 | ? ? ? ? ? ? E1 | | | | | | | | | | | |]; subst;
    try by lia.
  inversion Hd2 as [| | i2 c2 u2 pars2 ? ts2 mib2 oib2 cd2 ? Hi2 Hp2 Ha2 Hpos2 Hts2 | ? ? ? ? ? ? E2 | | | | | | | | | | | |]; subst;
    try by lia.
  move=> HΞ; rw length_map in Ha1; rw length_map in Ha2.
  apply: (ctor_sound Ξ k i1 c1 u1 pars1 vs1 i2 c2 u2 pars2 vs2 ts1 ts2 mib1 oib1 cd1 mib2 oib2 cd2 tag
            HP HΞ Hi1 Hi2 Hp1 Hp2 Ha1 Ha2 _ _ Ho1 Ho2 HR12).
  all: by apply Forall2_den_reindex.
Qed.

Lemma den_prod_inv k vd vc T :
  den k (Vblock 0 [vd; vc]) T ->
  exists ρ n b na A σ ι B0, vc = Vclos ρ n b /\ T = tProd na A (subst σ 1 (inst_term ι B0)) /\
    den k vd A /\ ienv k ρ σ ι /\ 0 < n /\ lam_like Σ (n - 1) B0 /\
    otr Σ (mkApps (lift0 (n - 1) B0) (rels (n - 1))) b /\ iclosed ι (S #|σ|) B0.
Proof.
  rw /den /reindex /=.
  case: vc => [ρ n b|?|? ?|? ?|? ? ? ?|? ? ? ?|?|? ?] H; inversion H; subst;
    try (by exfalso; match goal with H : ctor_info _ _ _ _ _ _ _, Ha : cstr_arity _ = _ |- _ =>
      move: (ctor_tag_pos _ _ _ _ _ _ H); rw Ha /= => /(_ ltac:(lia)); lia end).
  - by exists ρ, n, b, na, A, σ, None, B0; do 3 (split => //); split; [exact/Forall2_den_reindex|].
  - match goal with E : _ ++ [Vuinst _] = _, Hρ : Forall2 _ _ ?s1, Hs : isubst ?s1 ?s |- _ =>
      exists ρ, n, b, na, A, s, (Some u), B0; do 3 (split => //); split; first exact: ienv_of_den (esym E) Hρ Hs end.
    by [].
Qed.

Lemma prod_sound pb k vd1 vc1 vd2 vc2 :
  P_val Conv k vd1 vd2 -> P_fun pb k vc1 vc2 -> P_val pb k (Vblock 0 [vd1; vc1]) (Vblock 0 [vd2; vc2]).
Proof.
  move=> [_ Hsd] [Hpc Hsc]; split; first exact: can_peel_nonclos.
  move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2.
  case/peel_nonclos: Hp1 => // Ej ->; subst j; case/peel_nonclos: Hp2 => // _ ->.
  rw Nat.add_0_r in HΞ *; rw ok_block ok_block /= !andbT => /andP [Hod1 Hoc1] /andP [Hod2 Hoc2] _ _ Hd1 Hd2 HR12.
  have [ρ1 [n1 [b1 [na1 [A1 [σ1 [ι1 [B01 [E1 [Et1 [HdA1 [Hρ1 [Hn1 [HL1 [Hb1 Hic1]]]]]]]]]]]]]]] :=
    den_prod_inv _ _ _ _ Hd1.
  have [ρ2 [n2 [b2 [na2 [A2 [σ2 [ι2 [B02 [E2 [Et2 [HdA2 [Hρ2 [Hn2 [HL2 [Hb2 Hic2]]]]]]]]]]]]]]] :=
    den_prod_inv _ _ _ _ Hd2.
  subst vc1 vc2 t1 t2.
  set BB1 := subst σ1 1 (inst_term ι1 B01) in HR12 *; set BB2 := subst σ2 1 (inst_term ι2 B02) in HR12 *.
  have [HRA HRB] := inv_prod _ _ HR _ _ _ _ _ _ _ HR12.
  have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
  (* domains *)
  have HcA : conv_sq Ξ _ _ := Hsd 0 Ξ vd1 vd2 _ _ ltac:(by rw Nat.add_0_r) ltac:(by left) ltac:(by left)
    Hod1 Hod2 ltac:(by rw Nat.add_0_r) ltac:(by rw Nat.add_0_r)
    ltac:(by rw Nat.add_0_r; exact: HdA1) ltac:(by rw Nat.add_0_r; exact: HdA2) HRA.
  have {}HRB := HRB HcA.
  (* codomains, under the binder of the left-hand side *)
  have [w1 [w2 [Ha1 Ha2]]] := peel_exists k 1 _ _ _ _ _ _ Hpc ltac:(lia).
  move: Hoc1 Hoc2 => /andP [/= /andP [Hcρ1 Hcb1] Hlρ1] /andP [/= /andP [Hcρ2 Hcb2] Hlρ2].
  have Hoρ1 : forallb (ok k) ρ1 by rw ok_split Hcρ1 Hlρ1.
  have Hoρ2 : forallb (ok k) ρ2 by rw ok_split Hcρ2 Hlρ2.
  have [HwB1 HwB2] := inv_wt _ _ HR _ _ _ HRB.
  match goal with |- pb_sq _ _ (tProd ?na1 _ _) _ =>
  have [c1 [Hr1 [Hc1 Hoc1]]] := peel_body Ξ [vass na1 _] k 1 ρ1 _ _ n1 b1 _ w1 HΞ erefl
    ltac:(lia) Hρ1 Hoρ1 Hcb1 Hb1 HL1 Hic1 Ha1 (fun _ => HwB1);
  have [c2 [Hr2 [Hc2 Hoc2]]] := peel_body Ξ [vass na1 _] k 1 ρ2 _ _ n2 b2 _ w2 HΞ erefl
    ltac:(lia) Hρ2 Hoρ2 Hcb2 Hb2 HL2 Hic2 Ha2 (fun _ => HwB2) end.
  have HRc := inv_red _ _ HR _ _ _ _ _ HRB Hr1 Hr2.
  have [HΞA [HsB1 HsB2]] := inv_scope _ _ HR _ _ _ HRB.
  have Hc12 : pb_sq pb (Ξ ,, vass na1 A1) c1 c2.
    apply: (Hsc 1 _ w1 w2 c1 c2 _ _ _ _ _ Hoc1 Hoc2 Hc1 Hc2 HRc
              (fun _ H => cod_not_clos _ _ _ _ _ _ _ _ HR12 Hr1 Hc1 (proj1 H))).
    all: try first [ by rw /= HΞ; lia
               | by right; eexists _, _, _; split; [reflexivity | split; [lia | eassumption]]
               | by rw /ok /= ?Hcρ1 ?Hcb1 ?Hlρ1 ?Hcρ2 ?Hcb2 ?Hlρ2 ].
  have HcB := pb_red_both _ _ _ _ _ _ HΞA HsB1 HsB2 Hr1 Hr2 Hc12.
  case: HcA => HcA; case: HcB => HcB.
  by constructor; apply: pbηp_Prod.
Qed.

(** ** Eta on the fly *)

Lemma eta_whd_sound k v1 v2 w1 w2 :
  xorb (is_clos v1) (is_clos v2) ->
  apply v1 [fresh_var k] w1 -> apply v2 [fresh_var k] w2 ->
  P_val Conv (S k) w1 w2 -> P_val Conv k v1 v2.
Proof.
  move=> Hx Ha1 Ha2 [_ Hs]; split.
    by move=> ρ1 n1 b1 ρ2 n2 b2 E1 E2; subst.
  move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2 Ho1 Ho2 Ho1' Ho2' Hd1 Hd2 HR12.
  have Ej : j = 0.
  { move: Hx; case C1: (is_clos v1) => /= Hx.
    - by case/peel_nonclos: Hp2.
    - by case/peel_nonclos: Hp1 => //; rw C1. }
  subst j.
  have E1 : v1' = v1 by case: Hp1 => [[_ ->]|[? [? [? [_ [H _]]]]]] //; lia.
  have E2 : v2' = v2 by case: Hp2 => [[_ ->]|[? [? [? [_ [H _]]]]]] //; lia.
  subst v1' v2'; rw Nat.add_0_r in HΞ Hd1 Hd2.
  apply: (eta_step Ξ k v1 v2 w1 w2 t1 t2 HΞ Hd1 Hd2 Ho1 Ho2 HR12 _ Ha1 Ha2).
  - move: Hx; case C1: (is_clos v1) => /= Hx.
    + by left; exact: den_is_clos Hd1 C1.
    + by right; apply: (den_is_clos _ v2) Hd2 _; move: Hx; case: (is_clos v2).
  - move=> Ξ' c1 c2 HΞ' Hc1 Hc2 Hoc1 Hoc2 HR'.
    apply: (Hs 0 Ξ' w1 w2) => //; rw ?Nat.add_0_r //; by left.
Qed.

(** ** Accumulators *)

Definition atom_den (k : nat) (a : atom) (h : term) : Prop :=
  denote_atom Σ (ren_atom (fun l => k - S l) a) h.

(** The frames denoted by a stack of zippers; the environment of a match
    or a fixpoint may end with an instance ([ienv], [da_switch_inst],
    [da_fix_inst]). *)
Inductive stack_den (k : nat) : list zipper -> list frame -> Prop :=
| sd_nil : stack_den k [] []
| sd_app args ts stk st :
    Forall2 (den k) args ts -> stack_den k stk st ->
    stack_den k (Zapp args :: stk) (map F_app ts ++ st)
| sd_switch ci ρ σ ι p tbrs mib oib lt ns lbs cs bs stk st :
    ienv k ρ σ ι ->
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) ->
    ci_npar ci = ind_npars mib ->
    is_assumption_context (pcontext p) -> otr Σ (preturn p) lt -> #|ns| = #|pcontext p| ->
    Forall2 (fun br lb => otr Σ (bbody br) lb) tbrs lbs ->
    lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs) ->
    (if ι is Some _ then test_predicate_k (fun _ => true) closedn #|σ| p &&
       test_branches_k p closedn #|σ| tbrs else true) ->
    stack_den k stk st ->
    stack_den k (Zswitch ci ρ (mkLlam ns lt) (mk_lam_branches cs bs) :: stk)
      (F_case ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)) :: st)
| sd_fix ρ σ ι mfix defs i d args ts stk st :
    ienv k ρ σ ι -> otr_defs Σ mfix defs -> Forall2 (den k) args ts ->
    nth_error defs i = Some d -> #|args| = lf_rarg d -> iclosed ι #|σ| (tFix mfix i) ->
    stack_den k stk st ->
    stack_den k (Zfix ρ defs i args :: stk) (F_fix (subst σ 0 (inst_term ι (tFix mfix i))) ts :: st)
| sd_proj p stk st :
    stack_den k stk st ->
    stack_den k (Zproj (proj_arg p) :: stk) (F_proj p :: st).

(** The head term and frames of an atom and its stack: the instance of a
    polymorphic constant or inductive type is its argument 0
    ([den_const_inst], [den_ind_inst]). *)
Inductive head_den (k : nat) : atom -> list zipper -> term -> list frame -> Prop :=
| hd_atom a stk h st : atom_den k a h -> stack_den k stk st -> head_den k a stk h st
| hd_const_inst kn u args stk ts st :
    Forall2 (den k) args ts -> stack_den k stk st ->
    head_den k (Aconst kn) (Zapp (Vuinst u :: args) :: stk)
      (tConst kn (Instance.of_level_instance u)) (map F_app ts ++ st)
| hd_ind_inst ind u args stk ts st :
    Forall2 (den k) args ts -> stack_den k stk st ->
    head_den k (Aind ind) (Zapp (Vuinst u :: args) :: stk)
      (tInd ind (Instance.of_level_instance u)) (map F_app ts ++ st).

Lemma stack_den_hole k stk st : stack_den k stk st -> hole_rec st.
Proof.
  elim=> //= [args ts stk' st' _ _ IH|ρ σ ι mfix defs i d args ts stk' st' Hρ Hd Hts Hi Hl _ _ _].
  - by case: ts => //= *.
  - have [dd [Hdd [Hr _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hi Hd.
    have Hr' : rarg dd = #|ts| by rw Hr -Hl (Forall2_length Hts).
    case: ι Hρ => [u|] _ /=.
    + eexists _, i, _; split; first reflexivity.
      by rw !nth_error_map Hdd.
    + eexists _, i, _; split; first reflexivity.
      by rw nth_error_map Hdd.
Qed.

Fixpoint stack_ok (k : nat) (stk : list zipper) : bool :=
  match stk with
  | [] => true
  | Zapp args :: stk => forallb (ok k) args && stack_ok k stk
  | Zfix ρ defs i args :: stk => ok k (Vfix ρ defs i args) && stack_ok k stk
  | Zswitch _ ρ pt brs :: stk =>
    forallb (ok k) ρ && closedL #|ρ| pt && closed_brs #|ρ| brs && stack_ok k stk
  | Zproj _ :: stk => stack_ok k stk
  end.

Definition whd_stmt k a args : Prop :=
  forall stk h stk' t st, whd_accu a args stk = (h, stk') ->
  den k (Vaccu a args) t -> ok k (Vaccu a args) -> stack_den k stk st -> stack_ok k stk ->
  exists th st', head_den k h stk' th st' /\ stack_ok k stk' /\ zip t st = zip th st'.

Lemma whd_accu_eq a args stk :
  whd_accu a args stk =
  match a with
  | Aswitch (Vaccu a' args') ci ρ pt brs => whd_accu a' args' (Zswitch ci ρ pt brs :: push_args args stk)
  | Afix (Vaccu a' args') ρ defs i fargs => whd_accu a' args' (Zfix ρ defs i fargs :: push_args args stk)
  | Aproj n (Vaccu a' args') => whd_accu a' args' (Zproj n :: push_args args stk)
  | Asort s => whd_sort s (push_args args stk)
  | _ => (a, push_args args stk)
  end.
Proof. by case: a => //= [[]|[]|? []]. Qed.

Lemma den_uinst k u t : den k (Vuinst u) t -> False.
Proof. by move=> H; inversion H. Qed.

Lemma stack_den_uinst k u args stk st : stack_den k (Zapp (Vuinst u :: args) :: stk) st -> False.
Proof.
  move=> H; inversion H as [|? ts ? ? Hts|  | |]; subst.
  inversion Hts; subst; apply: den_uinst; eassumption.
Qed.

Lemma push_args_den k args ts stk st :
  Forall2 (den k) args ts -> stack_den k stk st -> stack_den k (push_args args stk) (map F_app ts ++ st).
Proof. by case=> // *; constructor => //; constructor. Qed.

Lemma push_args_ok k args stk :
  forallb (ok k) args -> stack_ok k stk -> stack_ok k (push_args args stk).
Proof. by case: args => //= v vs Ha Hs; rw Ha Hs. Qed.

(** The denotation of an accumulator: an atom applied to arguments, or
    a sort, inductive type or constant applied to an instance. *)
Lemma whd_pre k a args t :
  den k (Vaccu a args) t ->
  (exists h0 ts, atom_den k a h0 /\ t = mkApps h0 ts /\ Forall2 (den k) args ts) \/
  (exists u args' ts, args = Vuinst u :: args' /\ Forall2 (den k) args' ts /\
     ((exists s, a = Asort s /\ t = mkApps (tSort (subst_instance (Instance.of_level_instance u) s)) ts) \/
      (exists ind, a = Aind ind /\ t = mkApps (tInd ind (Instance.of_level_instance u)) ts) \/
      (exists kn, a = Aconst kn /\ t = mkApps (tConst kn (Instance.of_level_instance u)) ts))).
Proof.
  rw /den /reindex /= => Hd.
  inversion Hd as [| | | |a0 ? h0 ts Ha Hts E1 E2| | | | | | | |s u args0 ts Hts E1 E2|ind u args0 ts Hts E1 E2|kn u args0 ts Hts E1 E2 |].
  - left; exists h0, ts; split => //; split => //; exact/Forall2_den_reindex.
  - right; clear Hd; case: args H => [|v args'] //= [Ev Ea].
    case: v Ev => //= ? [<-].
    exists u, args', ts; split => //; split; first by apply/Forall2_den_reindex; rw -Ea.
    by case: a E1 => //= ? [<-]; left; eexists.
  - right; clear Hd; case: args H => [|v args'] //= [Ev Ea].
    case: v Ev => //= ? [<-].
    exists u, args', ts; split => //; split; first by apply/Forall2_den_reindex; rw -Ea.
    by case: a E1 => //= ? [<-]; right; left; eexists.
  - right; clear Hd; case: args H => [|v args'] //= [Ev Ea].
    case: v Ev => //= ? [<-].
    exists u, args', ts; split => //; split; first by apply/Forall2_den_reindex; rw -Ea.
    by case: a E1 => //= ? [<-]; right; right; eexists.
Qed.

Lemma whd_accu_den k : forall a args, whd_stmt k a args.
Proof.
  have okargs a args : ok k (Vaccu a args) -> forallb (ok k) args.
    by rw /ok /= ok_split => /andP [/andP [_ ->] /andP [_ ->]].
  have simple a args : (forall a' args' ci ρ pt brs, a <> Aswitch (Vaccu a' args') ci ρ pt brs) ->
      (forall a' args' ρ defs i fargs, a <> Afix (Vaccu a' args') ρ defs i fargs) ->
      (forall a' args' n, a <> Aproj n (Vaccu a' args')) ->
      whd_stmt k a args.
  { move=> Hna Hnf Hnp stk h stk' t st Ew Hd Hok Hst Hsok.
    have Hoa := okargs _ _ Hok.
    move: Ew; have -> : whd_accu a args stk =
        match a with Asort s => whd_sort s (push_args args stk) | _ => (a, push_args args stk) end.
      rw whd_accu_eq.
      case: a Hna Hnf Hnp {Hd Hok} => // [[]|[]|? []] //= *;
        by exfalso; match goal with
          | H : forall _ _ _ _ _ _, _ <> _ |- _ => eapply H; reflexivity
          | H : forall _ _ _, _ <> _ |- _ => eapply H; reflexivity end.
    move=> Ew.
    case: (whd_pre _ _ _ _ Hd) => [[h0 [ts [Ha [-> Hts]]]]|[u [args' [ts [Eargs [Hts Hcase]]]]]].
    - have Hst1 := push_args_den _ _ _ _ _ Hts Hst.
      have Hsok1 := push_args_ok _ _ _ Hoa Hsok.
      have Hz : zip (mkApps h0 ts) st = zip h0 (map F_app ts ++ st) by rw zip_app zip_apps.
      case: a Ew Ha {Hna Hnf Hnp Hd Hok} => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs|n acc|kn] /= Ew Ha;
        try (move: Ew => /pair_equal_spec [<- <-]; exists h0, (map F_app ts ++ st); split => //; exact: hd_atom).
      move: Ew Hst1 Hsok1; case: (push_args args stk) => [|z stk0];
        first by case=> <- <- *; exists h0, (map F_app ts ++ st); split => //; exact: hd_atom.
      case: z => [[|v vs]|? ? ? ?|? ? ? ?|?];
        try by move=> /pair_equal_spec [<- <-] *; exists h0, (map F_app ts ++ st); split => //; exact: hd_atom.
      case: v => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u|? ?];
        try by move=> /pair_equal_spec [<- <-] *; exists h0, (map F_app ts ++ st); split => //; exact: hd_atom.
      by move=> _ /stack_den_uinst.
    - subst args; move: Hoa => /= Hoa'.
      have Hst1 := push_args_den _ _ _ _ _ Hts Hst.
      have Hsok1 := push_args_ok _ _ _ Hoa' Hsok.
      case: Hcase => [[s [Ea ->]]|[[ind [Ea ->]]|[kn [Ea ->]]]]; subst a; move: Ew => /= [<- <-].
      + exists (tSort (subst_instance (Instance.of_level_instance u) s)), (map F_app ts ++ st).
        split; first by apply: hd_atom => //; constructor.
        by split => //; rw zip_app zip_apps.
      + exists (tInd ind (Instance.of_level_instance u)), (map F_app ts ++ st).
        split; first exact: hd_ind_inst.
        by split; [rw /= Hoa' Hsok | rw zip_app zip_apps].
      + exists (tConst kn (Instance.of_level_instance u)), (map F_app ts ++ st).
        split; first exact: hd_const_inst.
        by split; [rw /= Hoa' Hsok | rw zip_app zip_apps]. }
  apply: (proj2 (value_atom_ind
    (fun v => forall a args, v = Vaccu a args -> whd_stmt k a args)
    (fun a => forall args, whd_stmt k a args) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) => //.
  - by move=> a vs Ha _ a' args [<- <-]; exact: Ha.
  - by move=> n args; apply: simple.
  - move=> acc ci ρ pt brs IHacc _ args.
    destruct acc as [ρ' n' b'|tag|tag vs|a' args'|ρ' defs' i' fargs'|ρ' defs' i' fargs'|uacc|? ?] eqn:Eacc;
      try by apply: simple.
    move=> stk h stk' t st Ew Hd Hok Hst Hsok.
    have Hoa := okargs _ _ Hok.
    case: (whd_pre _ _ _ _ Hd) => [[h0 [ts [Ha [-> Hts]]]]|[? [? [? [_ [_ [[? [? _]]|[[? [? _]]|[? [? _]]]]]]]]]] //.
    have Hst1 := push_args_den _ _ _ _ _ Hts Hst.
    have Hsok1 := push_args_ok _ _ _ Hoa Hsok.
    move: Ew; rw whd_accu_eq => Ew.
    move: Ha; rw /atom_den /= => Ha.
    move: Hok; rw /ok /= => /andP [/andP [/andP [/andP [/andP [Hcacc Hcρ] Hcpt] Hcbrs] _]
                             /andP [/andP [Hlacc Hlρ] _]].
    inversion Ha as [|? tacc ? ? σ p tbrs mib oib lt ns lbs cs bs Hacc Hρ Hi Hn Hass Hlt Hns Hlbs Hb
                    | | | | | |? tacc ? ? u σ1 σ p tbrs mib oib lt ns lbs cs bs Hacc Hρ Hs Hi Hn Hass Hlt Hns Hlbs Hb Hcp Hcb|];
      subst.
    + have Hρ' : Forall2 (den k) ρ σ by apply Forall2_den_reindex.
      have := IHacc a' args' erefl _ h stk' tacc
        (F_case ci (map_predicate_k id (subst σ) 0 (inst_pred None p))
           (map_branches_k (subst σ) id 0 (inst_brs None tbrs)) :: map F_app ts ++ st)
        Ew Hacc ltac:(by apply/andP; split; [exact: Hcacc | exact: Hlacc]) _ _.
      rw -zip_apps -zip_app; apply.
      * by apply: (sd_switch _ _ _ _ None _ _ mib oib lt ns lbs).
      * by rw /= Hsok1 ok_split Hcρ Hlρ Hcpt Hcbrs.
    + match goal with E : _ ++ [Vuinst _] = map _ ρ |- _ =>
        have Hρ' := ienv_of_den _ _ _ _ _ _ (esym E) Hρ Hs end.
      have := IHacc a' args' erefl _ h stk' tacc
        (F_case ci (map_predicate_k id (subst σ) 0 (inst_pred (Some u) p))
           (map_branches_k (subst σ) id 0 (inst_brs (Some u) tbrs)) :: map F_app ts ++ st)
        Ew Hacc ltac:(by apply/andP; split; [exact: Hcacc | exact: Hlacc]) _ _.
      rw -zip_apps -zip_app; apply.
      * apply: (sd_switch _ _ _ _ (Some u) _ _ mib oib lt ns lbs) => //.
        by rw Hcp Hcb.
      * by rw /= Hsok1 ok_split Hcρ Hlρ Hcpt Hcbrs.
  - by move=> s args; apply: simple.
  - by move=> ind args; apply: simple.
  - (* a fixpoint stuck on an accumulator: the [Zfix] zipper *)
    move=> acc ρ defs i fargs IHacc _ _ args.
    destruct acc as [ρ' n' b'|tag|tag vs|a' args'|ρ' defs' i' fargs'|ρ' defs' i' fargs'|uacc|? ?] eqn:Eacc;
      try by apply: simple.
    move=> stk h stk' t st Ew Hd Hok Hst Hsok.
    have Hoa := okargs _ _ Hok.
    case: (whd_pre _ _ _ _ Hd) => [[h0 [ts [Ha [-> Hts]]]]|[? [? [? [_ [_ [[? [? _]]|[[? [? _]]|[? [? _]]]]]]]]]] //.
    have Hst1 := push_args_den _ _ _ _ _ Hts Hst.
    have Hsok1 := push_args_ok _ _ _ Hoa Hsok.
    move: Ew; rw whd_accu_eq => Ew.
    move: Ha; rw /atom_den /= => Ha.
    move: Hok; rw /ok /= => /andP [/andP [/andP [/andP [/andP [Hcacc Hcρ] Hcd] Hcf] _]
                             /andP [/andP [/andP [Hlacc Hlρ] Hlf] _]].
    inversion Ha as [| | | |? tacc ? σ mfix ? ? ? tfs d Hacc Hρ Hdefs Hfs Hd' Hl| | | |
                     ? tacc ? u σ1 σ mfix ? ? ? tfs d Hacc Hρ Hs Hdefs Hfs Hd' Hl Hclf]; subst.
    + have Hρ' : Forall2 (den k) ρ σ by apply Forall2_den_reindex.
      have Hfs' : Forall2 (den k) fargs tfs by apply Forall2_den_reindex.
      have := IHacc a' args' erefl _ h stk' tacc
        (F_fix (subst σ 0 (inst_term None (tFix mfix i))) tfs :: map F_app ts ++ st)
        Ew Hacc ltac:(by apply/andP; split; [exact: Hcacc | exact: Hlacc]) _ _.
      rw -zip_apps -zip_app; apply.
      * apply: (sd_fix _ _ _ None _ _ _ d) => //.
        by move: Hl; rw length_map.
      * by rw /= Hsok1 /ok /= Hcρ Hcd Hcf Hlρ Hlf.
    + match goal with E : _ ++ [Vuinst _] = map _ ρ |- _ =>
        have Hρ' := ienv_of_den _ _ _ _ _ _ (esym E) Hρ Hs end.
      have Hfs' : Forall2 (den k) fargs tfs by apply Forall2_den_reindex.
      have := IHacc a' args' erefl _ h stk' tacc
        (F_fix (subst σ 0 (inst_term (Some u) (tFix mfix i))) tfs :: map F_app ts ++ st)
        Ew Hacc ltac:(by apply/andP; split; [exact: Hcacc | exact: Hlacc]) _ _.
      rw -zip_apps -zip_app; apply.
      * apply: (sd_fix _ _ _ (Some u) _ _ _ d) => //.
        by move: Hl; rw length_map.
      * by rw /= Hsok1 /ok /= Hcρ Hcd Hcf Hlρ Hlf.
  - (* a projection stuck on an accumulator: the [Zproj] zipper *)
    move=> n acc IHacc args.
    destruct acc as [ρ' n' b'|tag|tag vs|a' args'|ρ' defs' i' fargs'|ρ' defs' i' fargs'|uacc|? ?] eqn:Eacc;
      try by apply: simple.
    move=> stk h stk' t st Ew Hd Hok Hst Hsok.
    have Hoa := okargs _ _ Hok.
    case: (whd_pre _ _ _ _ Hd) => [[h0 [ts [Ha [-> Hts]]]]|[? [? [? [_ [_ [[? [? _]]|[[? [? _]]|[? [? _]]]]]]]]]] //.
    have Hst1 := push_args_den _ _ _ _ _ Hts Hst.
    have Hsok1 := push_args_ok _ _ _ Hoa Hsok.
    move: Ew; rw whd_accu_eq => Ew.
    move: Ha; rw /atom_den /= => Ha.
    inversion Ha as [| | | | |? tacc p Hacc| | |]; subst.
    move: Hok; rw /ok /= => /andP [/andP [Hcacc _] /andP [Hlacc _]].
    have := IHacc a' args' erefl _ h stk' tacc (F_proj p :: map F_app ts ++ st)
      Ew Hacc ltac:(by apply/andP; split; [exact: Hcacc | exact: Hlacc]) _ _.
    rw -zip_apps -zip_app; apply.
    + by constructor.
    + by rw /= Hsok1.
  - by move=> kn args; apply: simple.
Qed.

(** A sort is never applied nor matched in a well-typed term. *)
Lemma wt_zip_inner Γ c st : welltyped_x Σ Γ (zip c st) -> welltyped_x Σ Γ c.
Proof.
  elim: st c => //= [[a|ci p brs|f ts|p]] st IH c /IH.
  - by move/(welltyped_mkApps_inv Σ wfΣ Γ HPT c [a]) => [].
  - exact: (welltyped_case_scrut Σ wfΣ Γ HPT ci p c brs).
  - by rw /= mkApps_app => /(welltyped_mkApps_inv Σ wfΣ Γ HPT _ [c]) [_ /Forall_cons_iff []].
  - exact: (welltyped_proj_scrut Σ wfΣ Γ HPT p c).
Qed.

Lemma wt_zip_sort Γ s st : hole_rec st -> welltyped_x Σ Γ (zip (tSort s) st) -> st = [].
Proof.
  case: st => // f st /= Hh /wt_zip_inner [T HT]; exfalso.
  case: f Hh HT => [a|ci p brs|f ts|p] /= Hh HT.
  - have [na [A [B [Hf _ _]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HT.
    have [_ _ Hc] := rmb_inversion_Sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hf.
    exact: (rmb_sort_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hc).
  - have [mdecl [idecl [isdecl [indices [d _]]]]] := rmb_inversion_Case MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT HT.
    case: d => *.
    match goal with H : _ ;;; _ |-x tSort _ : mkApps (tInd _ _) _ |- _ =>
      have [_ _ Hc] := rmb_inversion_Sort MB Σ (wfΣ := wfΣ) _ _ _ HPT H end.
    exact: (rmb_sort_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hc).
  - (* the recursive argument of a fixpoint has an inductive type *)
    case: Hh => m [i [d [Ef [Hd Hr]]]]; subst f.
    have [A [Hf Hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HT.
    have [d' [_ Hd' Hty _ Hwf Hle]] := rmb_inversion_Fix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Hf.
    rw Hd in Hd'; case: Hd' => ?; subst d'.
    have Hist : isType_x Σ Γ (dtype d).
      by apply: isTypeRel_x_isType_x; exact: All_nth_error Hty Hd.
    have Hsp' := rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hsp Hist Hle.
    have := rmb_wf_fixpoint_spine MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hwf Hd Hist Hsp'.
    rw Hr nth_error_app2 // Nat.sub_diag /= => -[ind [u [indargs [Hs _]]]].
    have [_ _ Hc] := rmb_inversion_Sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hs.
    exact: (rmb_sort_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hc).
  - (* the argument of a projection has an inductive type *)
    have [u [mdecl [idecl [cdecl [pdecl [args [_ Hs _ _]]]]]]] := rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HT.
    have [_ _ Hc] := rmb_inversion_Sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hs.
    exact: (rmb_sort_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ HPT Hc).
Qed.

(** ** The statements for atoms, stacks and branches *)

Definition sound_atom (pb : conv_pb) (k : nat) (a1 : atom) (stk1 : list zipper) (a2 : atom) (stk2 : list zipper) : Prop :=
  forall Ξ h1 h2 st1 st2, #|Ξ| = k ->
  head_den k a1 stk1 h1 st1 -> head_den k a2 stk2 h2 st2 -> stack_ok k stk1 -> stack_ok k stk2 ->
  R Ξ (zip h1 st1) (zip h2 st2) -> pb_sq pb Ξ (zip h1 st1) (zip h2 st2).

Definition sound_stack (k : nat) (stk1 stk2 : list zipper) : Prop :=
  forall Ξ c1 c2 st1 st2 o1 o2, #|Ξ| = k ->
  stack_den k stk1 st1 -> stack_den k stk2 st2 -> stack_ok k stk1 -> stack_ok k stk2 ->
  spine_conv Ξ c1 c2 -> conv_sq Ξ c1 c2 -> #|o1| = #|o2| ->
  R Ξ (zip c1 (st1 ++ o1)) (zip c2 (st2 ++ o2)) -> conv_sq Ξ (zip c1 st1) (zip c2 st2).

Definition sound_branches (k : nat) (ρ1 : env) (brs1 : lam_branches) (ρ2 : env) (brs2 : lam_branches)
    (rt : list (nat * nat)) : Prop :=
  forall i tag a, nth_error rt i = Some (tag, a) ->
  exists w1 w2, run_switch ρ1 brs1 (branch_arg k tag a) w1 /\
    run_switch ρ2 brs2 (branch_arg k tag a) w2 /\ P_val Conv (k + a) w1 w2.

Lemma conv_args_len k vs1 vs2 : conv_args Σ k vs1 vs2 -> #|vs1| = #|vs2|.
Proof. by elim=> //= *; congr S. Qed.

Lemma conv_stack_len k stk1 stk2 st1 st2 :
  conv_stack Σ k stk1 stk2 -> stack_den k stk1 st1 -> stack_den k stk2 st2 -> #|st1| = #|st2|.
Proof.
  move=> H; elim: H st1 st2 => {k stk1 stk2}.
  - by move=> k st1 st2 H1 H2; inversion H1; inversion H2.
  - move=> k args1 stk1 args2 stk2 Ha _ IH st1 st2 H1 H2.
    inversion H1 as [|? ts1 ? st1' Hts1 Hst1| | |]; inversion H2 as [|? ts2 ? st2' Hts2 Hst2| | |]; subst.
    rw !length_app !length_map -(Forall2_length Hts1) -(Forall2_length Hts2) (conv_args_len _ _ _ Ha).
    by rw (IH _ _ Hst1 Hst2).
  - move=> k ρ1 defs1 i args1 stk1 ρ2 defs2 args2 stk2 _ _ _ IH st1 st2 H1 H2.
    inversion H1; subst; inversion H2; subst; rw /=; congr S; apply: IH; eassumption.
  - move=> k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 _ _ _ _ _ _ IH st1 st2 H1 H2.
    inversion H1; subst; inversion H2; subst; rw /=; congr S; apply: IH; eassumption.
  - move=> k n stk1 stk2 _ IH st1 st2 H1 H2.
    inversion H1; subst; inversion H2; subst; rw /=; congr S; apply: IH; eassumption.
Qed.

(** An instance is never compared, nor denotes a term. *)
Lemma conv_whd_uinst_l pb k u v : conv_whd Σ pb k (Vuinst u) v -> False.
Proof.
  move=> H; inversion H as [| | | | | | | |? ? ? ? ? ? Hx Ha|? ? ? ? Hx Hs]; subst.
  - by inversion Ha.
  - case: Hs => [[? [? [? [? [E _]]]]]|[? [? [? [? [E _]]]]]] //; subst.
    by move: Hx; rw /=.
Qed.

Lemma conv_whd_uinst_r pb k u v : conv_whd Σ pb k v (Vuinst u) -> False.
Proof.
  move=> H; inversion H as [| | | | | | | |? ? ? ? ? ? Hx Ha1 Ha2|? ? ? ? Hx Hs]; subst.
  - by inversion Ha2.
  - case: Hs => [[? [? [? [? [E _]]]]]|[? [? [? [? [E _]]]]]] //; subst.
    by move: Hx; rw /=.
Qed.

Lemma conv_stack_uinst_l k u args stk stk2 : conv_stack Σ k (Zapp (Vuinst u :: args) :: stk) stk2 -> False.
Proof.
  move=> H; inversion H as [|? ? ? ? ? Ha| | |]; subst.
  inversion Ha as [|? ? ? ? ? Hv]; subst; inversion Hv; subst; apply: conv_whd_uinst_l; eassumption.
Qed.

Lemma conv_stack_uinst_r k u args stk stk1 : conv_stack Σ k stk1 (Zapp (Vuinst u :: args) :: stk) -> False.
Proof.
  move=> H; inversion H as [|? ? ? ? ? Ha| | |]; subst.
  inversion Ha as [|? ? ? ? ? Hv]; subst; inversion Hv; subst; apply: conv_whd_uinst_r; eassumption.
Qed.

Lemma atom_sound_eq pb k a stk1 stk2 :
  (forall h, atom_den k a h -> forall h', atom_den k a h' -> h = h') ->
  (forall h, atom_den k a h -> rigid_head h) ->
  conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2 -> sound_atom pb k a stk1 a stk2.
Proof.
  move=> Heq Hrg Hcs Hs Ξ h1 h2 st1 st2 HΞ Hh1 Hh2 Ho1 Ho2 HR12.
  inversion Hh1 as [? ? ? ? Ha1 Hst1| |]; subst; try (exfalso; apply: conv_stack_uinst_l; eassumption).
  inversion Hh2 as [? ? ? ? Ha2 Hst2| |]; subst; try (exfalso; apply: conv_stack_uinst_r; eassumption).
  rw -(Heq _ Ha1 _ Ha2) in HR12 *.
  have Hr1 : spine_conv Ξ h1 h1 by constructor; exact: Hrg _ Ha1.
  apply: conv_pb_sq; apply: (Hs Ξ h1 h1 st1 st2 [] []) => //; first exact: conv_refl.
  by rw !app_nil_r.
Qed.

Lemma sort_sound pb k s1 s2 stk1 stk2 :
  compare_sort Σ pb s1 s2 -> sound_atom pb k (Asort s1) stk1 (Asort s2) stk2.
Proof.
  move=> Hs Ξ h1 h2 st1 st2 HΞ Hh1 Hh2 Ho1 Ho2 HR12.
  inversion Hh1 as [? ? ? ? Ha1 Hst1| |]; inversion Hh2 as [? ? ? ? Ha2 Hst2| |]; subst.
  inversion Ha1; inversion Ha2; subst.
  have [[Γ1 [_ Hw1]] [Γ2 [_ Hw2]]] := inv_wt _ _ HR _ _ _ HR12.
  rw (wt_zip_sort _ _ _ (stack_den_hole _ _ _ Hst1) Hw1) (wt_zip_sort _ _ _ (stack_den_hole _ _ _ Hst2) Hw2) /=.
  by constructor; exact: pbηp_Sort.
Qed.

Lemma stack_nil_sound k : sound_stack k [] [].
Proof.
  move=> Ξ c1 c2 st1 st2 o1 o2 _ H1 H2 _ _ _ Hc _ _.
  by inversion H1; inversion H2.
Qed.

Lemma stack_app_sound k args1 stk1 args2 stk2 :
  Forall2 (P_val Conv k) args1 args2 -> conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2 ->
  sound_stack k (Zapp args1 :: stk1) (Zapp args2 :: stk2).
Proof.
  move=> HP Hcs IH Ξ c1 c2 st1 st2 o1 o2 HΞ H1 H2 /= /andP [Hoa1 Hos1] /andP [Hoa2 Hos2] Hrg Hc Ho HR12.
  inversion H1 as [|? ts1 ? st1' Hts1 Hst1| | |]; inversion H2 as [|? ts2 ? st2' Hts2 Hst2| | |]; subst.
  have Hl := conv_stack_len _ _ _ _ _ Hcs Hst1 Hst2.
  rw -!app_assoc in HR12.
  have Happ := args_sound Ξ _ args1 args2 ts1 ts2 c1 c2 (st1' ++ o1) (st2' ++ o2) HP erefl Hts1 Hts2
    Hoa1 Hoa2 Hrg Hc ltac:(by rw !length_app Hl Ho) HR12.
  case: Happ => Happ Hrt.
  rw !zip_app !zip_apps.
  apply: (IH Ξ (mkApps c1 ts1) (mkApps c2 ts2) st1' st2' o1 o2) => //.
  by rw -!zip_apps -!zip_app.
Qed.

(** [ca_const_inst]: the instances are equal in the constraints
    ([cumul_Const], [sc_const]), then the arguments and the stack, as
    [stack_app_sound]. *)
Lemma const_inst_sound pb k kn u1 args1 stk1 u2 args2 stk2 :
  cmp_universe_instance (compare_universe Σ Conv) (Instance.of_level_instance u1) (Instance.of_level_instance u2) ->
  Forall2 (P_val Conv k) args1 args2 -> conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2 ->
  sound_atom pb k (Aconst kn) (Zapp (Vuinst u1 :: args1) :: stk1) (Aconst kn) (Zapp (Vuinst u2 :: args2) :: stk2).
Proof.
  move=> Hu HP Hcs IH Ξ h1 h2 st1 st2 HΞ Hh1 Hh2 /= /andP [Hoa1 Hos1] /andP [Hoa2 Hos2] HR12.
  inversion Hh1 as [? ? ? ? _ Hst|? ? ? ? ts1 st1' Hts1 Hst1|]; subst;
    first by case: (stack_den_uinst _ _ _ _ _ Hst).
  inversion Hh2 as [? ? ? ? _ Hst|? ? ? ? ts2 st2' Hts2 Hst2|]; subst;
    first by case: (stack_den_uinst _ _ _ _ _ Hst).
  have Hl := conv_stack_len _ _ _ _ _ Hcs Hst1 Hst2.
  set c1 := tConst kn (Instance.of_level_instance u1) in HR12 *.
  set c2 := tConst kn (Instance.of_level_instance u2) in HR12 *.
  have Hsc : spine_conv Ξ c1 c2 by constructor.
  have Hc : conv_sq Ξ c1 c2.
    by constructor; apply: convηp_eta; apply: convη_spec; apply: cumul_Const.
  have [Happ Hrt] := args_sound Ξ _ args1 args2 ts1 ts2 c1 c2 st1' st2' HP erefl Hts1 Hts2
    Hoa1 Hoa2 Hsc Hc Hl HR12.
  apply: conv_pb_sq; rw !zip_app !zip_apps.
  apply: (IH Ξ (mkApps c1 ts1) (mkApps c2 ts2) st1' st2' [] []) => //.
  by rw !app_nil_r -!zip_apps -!zip_app.
Qed.

(** [ca_ind_inst]: as [const_inst_sound] ([ind_inst_conv], [sc_ind]). *)
Lemma ind_inst_sound pb k ind u1 args1 stk1 u2 args2 stk2 :
  cmp_universe_instance (compare_universe Σ Conv) (Instance.of_level_instance u1) (Instance.of_level_instance u2) ->
  Forall2 (P_val Conv k) args1 args2 -> conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2 ->
  sound_atom pb k (Aind ind) (Zapp (Vuinst u1 :: args1) :: stk1) (Aind ind) (Zapp (Vuinst u2 :: args2) :: stk2).
Proof.
  move=> Hu HP Hcs IH Ξ h1 h2 st1 st2 HΞ Hh1 Hh2 /= /andP [Hoa1 Hos1] /andP [Hoa2 Hos2] HR12.
  inversion Hh1 as [? ? ? ? _ Hst| |? ? ? ? ts1 st1' Hts1 Hst1]; subst;
    first by case: (stack_den_uinst _ _ _ _ _ Hst).
  inversion Hh2 as [? ? ? ? _ Hst| |? ? ? ? ts2 st2' Hts2 Hst2]; subst;
    first by case: (stack_den_uinst _ _ _ _ _ Hst).
  have Hl := conv_stack_len _ _ _ _ _ Hcs Hst1 Hst2.
  set c1 := tInd ind (Instance.of_level_instance u1) in HR12 *.
  set c2 := tInd ind (Instance.of_level_instance u2) in HR12 *.
  have Hsc : spine_conv Ξ c1 c2 by constructor.
  have Hc : conv_sq Ξ c1 c2 by exact: ind_inst_conv.
  have [Happ Hrt] := args_sound Ξ _ args1 args2 ts1 ts2 c1 c2 st1' st2' HP erefl Hts1 Hts2
    Hoa1 Hoa2 Hsc Hc Hl HR12.
  apply: conv_pb_sq; rw !zip_app !zip_apps.
  apply: (IH Ξ (mkApps c1 ts1) (mkApps c2 ts2) st1' st2' [] []) => //.
  by rw !app_nil_r -!zip_apps -!zip_app.
Qed.

(** ** Projections *)

(** Two projections of the same index ([cs_proj]): [inv_frame] gives the
    same projection, of convertible arguments. *)
Lemma stack_proj_sound k n stk1 stk2 :
  conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2 ->
  sound_stack k (Zproj n :: stk1) (Zproj n :: stk2).
Proof.
  move=> Hcs IH Ξ c1 c2 st1 st2 o1 o2 HΞ H1 H2 /= Hos1 Hos2 Hrg Hc Ho HR12.
  inversion H1 as [| | | |p1 ? st1' Hst1 E1]; inversion H2 as [| | | |p2 ? st2' Hst2 E2]; subst.
  have Hl := conv_stack_len _ _ _ _ _ Hcs Hst1 Hst2.
  have Hfr := inv_frame _ _ HR Ξ c1 c2 (F_proj p1) (F_proj p2) (st1' ++ o1) (st2' ++ o2)
    HR12 ltac:(by rw !length_app Hl Ho) Hrg Hc.
  have Ep : p1 = p2 by apply: Hfr; congruence.
  subst p2.
  apply: (IH Ξ (tProj p1 c1) (tProj p1 c2) st1' st2' o1 o2) => //.
  - by constructor.
  - by case: Hc => Hc; constructor; apply: convSpecηp_Proj.
Qed.

(** ** Matches *)

Lemma eval_under Ξ' k j ρ σ ι b t w :
  #|Ξ'| = k + j -> ienv k ρ σ ι -> forallb (ok k) ρ -> closedL (j + #|ρ|) b ->
  otr Σ t b -> iclosed ι (j + #|σ|) t -> eval (List.rev (fresh k j) ++ ρ) b w ->
  wt_in Ξ' (subst σ j (inst_term ι t)) ->
  exists c, ∥ redp Σ Ξ' (subst σ j (inst_term ι t)) c ∥ /\ den (k + j) w c /\ ok (k + j) w.
Proof.
  move=> HΞ Hρ Hoρ Hb Et Hic He Hwt.
  have Es := otr_lift_ienv k ρ σ ι j j t b Hρ Hb Et Hic.
  have Esub := subst_peel σ j 0 (inst_term ι t); rw /= -inst_term_lift in Esub.
  have := eval_den_inst Ξ' (k + j) _ _ _ (lift j (j + #|σ|) t) _ ι He Es
    (ienv_fresh k j ρ σ ι Hρ Hoρ) (ok_fresh_env k j ρ Hoρ) _ _ _.
  rw Esub; apply => //.
  - by rw length_app List.length_rev length_fresh.
  - by rw length_peel_env; exact: iclosed_lift.
Qed.

Lemma pred_side_gen Ξ k ρ σ ι p ns lt vt Δ :
  #|Ξ| = k -> #|Δ| = #|pcontext p| -> ienv k ρ σ ι -> forallb (ok k) ρ ->
  closedL #|ρ| (mkLlam ns lt) ->
  otr Σ (preturn p) lt -> #|ns| = #|pcontext p| -> iclosed ι (#|pcontext p| + #|σ|) (preturn p) ->
  eval ρ (mkLlam ns lt) vt ->
  wt_in (Ξ ,,, Δ) (subst σ #|pcontext p| (inst_term ι (preturn p))) ->
  ok k vt /\
  ((#|pcontext p| = 0 /\ exists c, ∥ redp Σ (Ξ ,,, Δ) (subst σ 0 (inst_term ι (preturn p))) c ∥ /\ den k vt c) \/
   (exists n b, vt = Vclos ρ n b /\ 0 < #|pcontext p| <= n /\
     forall v', apply vt (fresh k #|pcontext p|) v' ->
       exists c, ∥ redp Σ (Ξ ,,, Δ) (subst σ #|pcontext p| (inst_term ι (preturn p))) c ∥ /\
         den (k + #|pcontext p|) v' c /\ ok (k + #|pcontext p|) v')).
Proof.
  move=> HΞ HΔ Hρ Hoρ Hcl Elt Hns Hic He Hwt.
  case: (Nat.eq_dec #|pcontext p| 0) => Hj.
  - have En : ns = [] by apply/length_zero_iff_nil; rw Hns.
    subst ns; rw /= in He Hcl; rw Hj /= in Hic.
    have [c [Hr [Hd Hok]]] := eval_den_inst (Ξ ,,, Δ) k ρ lt vt (preturn p) σ ι He Elt Hρ Hoρ Hcl Hic
      ltac:(by rw -Hj).
    by split => //; left; split => //; exists c.
  - have [ids [b [Ept' [Hle [Hpeel HL]]]]] : exists ids b, mkLlam ns lt = Llam ids b /\
        #|pcontext p| <= #|ids| /\
        otr Σ (mkApps (lift0 (#|ids| - #|pcontext p|) (preturn p)) (rels (#|ids| - #|pcontext p|))) b /\
        lam_like Σ (#|ids| - #|pcontext p|) (preturn p).
    { clear He Hcl; case: ns Hns => [|na ns'] Hns; first by simpl in Hns; lia.
      case: (Llam_dec lt) => [[ids' [b' Elt']]|Hnl].
      - subst lt; have [Hn' Hb'] := otr_Llam_inv _ _ _ _ Elt.
        exists ((na :: ns') ++ ids'), b'; split => //.
        rw length_app -Hns (_ : #|na :: ns'| + #|ids'| - #|na :: ns'| = #|ids'|); first lia.
        split; first lia.
        by split => //; exact: otr_Llam_like Elt.
      - exists (na :: ns'), lt; split; first exact: mkLlam_nonlam.
        rw -Hns Nat.sub_diag /= lift0_p; split => //; split => //; exact: ll_zero. }
    rw Ept' in He Hcl.
    move: HΞ; inversion He; subst => HΞ.
    have Hok : ok k (Vclos ρ #|ids| b).
      move: Hoρ Hcl; rw ok_split /ok /= => /andP [Hc Hl] Hcl.
      by rw Hc Hl /= andbT Nat.add_comm.
    split => //; right; exists #|ids|, b; split => //; split; first lia.
    move=> v' Ha.
    have Hcl' : closedL (#|ids| + #|ρ|) b by move: Hcl => /=; rw Nat.add_comm.
    apply: (peel_body Ξ Δ k #|pcontext p| ρ σ ι #|ids| b (preturn p) v' HΞ HΔ _ Hρ Hoρ Hcl' Hpeel HL Hic Ha) => //.
    lia.
Qed.

Lemma pred_side Ξ k ρ σ p ns lt vt Δ :
  #|Ξ| = k -> #|Δ| = #|pcontext p| -> Forall2 (den k) ρ σ -> forallb (ok k) ρ ->
  closedL #|ρ| (mkLlam ns lt) ->
  otr Σ (preturn p) lt -> #|ns| = #|pcontext p| -> eval ρ (mkLlam ns lt) vt ->
  wt_in (Ξ ,,, Δ) (subst σ #|pcontext p| (preturn p)) ->
  ok k vt /\
  ((#|pcontext p| = 0 /\ exists c, ∥ redp Σ (Ξ ,,, Δ) (subst σ 0 (preturn p)) c ∥ /\ den k vt c) \/
   (exists n b, vt = Vclos ρ n b /\ 0 < #|pcontext p| <= n /\
     forall v', apply vt (fresh k #|pcontext p|) v' ->
       exists c, ∥ redp Σ (Ξ ,,, Δ) (subst σ #|pcontext p| (preturn p)) c ∥ /\
         den (k + #|pcontext p|) v' c /\ ok (k + #|pcontext p|) v')).
Proof.
  move=> HΞ HΔ Hρ Hoρ Hcl Elt Hns.
  exact: (pred_side_gen Ξ k ρ σ None p ns lt vt Δ HΞ HΔ Hρ Hoρ Hcl Elt Hns erefl).
Qed.

Lemma lambda_of_branches_ctx ctors tbrs lbs cs bs :
  lambda_of_branches ctors tbrs lbs = Some (cs, bs) ->
  Forall2 (fun cd br => #|bcontext br| = cstr_arity cd /\ is_assumption_context (bcontext br)) ctors tbrs.
Proof.
  elim: ctors tbrs lbs cs bs => [|cd ctors IH] [|br brs] [|[lb|] lbs] cs bs //=.
  case: ifP => // /andP [Hass /Nat.eqb_spec Hlen].
  case E: (lambda_of_branches ctors brs lbs) => [[cs' bs']|] // _.
  by constructor; [split | exact: IH E].
Qed.

Lemma branch_side_gen Ξ' k ρ σ ι ctors tbrs lbs cs bs c cdecl br w :
  (Z.of_nat #|ctors| < 2 ^ 62)%Z ->
  lambda_of_branches ctors tbrs (map Some lbs) = Some (cs, bs) ->
  Forall2 (fun br lb => otr Σ (bbody br) lb) tbrs lbs ->
  nth_error ctors c = Some cdecl -> nth_error tbrs c = Some br ->
  run_switch ρ (mk_lam_branches cs bs)
    (branch_arg k (ctor_tag (map cstr_arity ctors) c) (cstr_arity cdecl)) w ->
  ienv k ρ σ ι -> forallb (ok k) ρ -> closed_brs #|ρ| (mk_lam_branches cs bs) ->
  #|Ξ'| = k + cstr_arity cdecl -> iclosed ι (cstr_arity cdecl + #|σ|) (bbody br) ->
  wt_in Ξ' (subst σ (cstr_arity cdecl) (inst_term ι (bbody br))) ->
  exists t', ∥ redp Σ Ξ' (subst σ (cstr_arity cdecl) (inst_term ι (bbody br))) t' ∥ /\
    den (k + cstr_arity cdecl) w t' /\ ok (k + cstr_arity cdecl) w.
Proof.
  move=> Hct Hb Hlbs Hc Hbr Hrs Hρ Hoρ /andP [Hclc Hclb] HΞ Hic Hwt.
  have Hotr lb : nth_error (map Some lbs) c = Some (Some lb) -> otr Σ (bbody br) lb.
    rw nth_error_map => E.
    have [lb' [E' Hb']] := Forall2_nth_error_Some c br Hlbs Hbr.
    by move: E; rw E' => -[<-].
  case: (Nat.eq_dec (cstr_arity cdecl) 0) => Ha.
  - have [br' [lb [Hbr' [Hlb [Hcs _]]]]] := branches_const _ _ _ _ _ _ _ Hb Hc Ha.
    move: Hbr'; rw Hbr => -[?]; subst br'.
    have Elb := Hotr _ Hlb.
    move: Hrs; rw /branch_arg Ha /= => Hrs.
    inversion Hrs as [n b0 ? Hnth He|]; subst.
    move: Hnth; rw ctor_tag_int_tag ?length_map //= Hcs => -[?]; subst b0.
    move: HΞ Hwt Hic; rw Ha Nat.add_0_r => HΞ Hwt Hic.
    apply: (eval_den_inst Ξ' k ρ lb w (bbody br) σ ι He Elb Hρ Hoρ _ Hic Hwt).
    have Hall := forallb_All _ _ Hclc.
    exact: (All_nth_error _ _ _ _ _ Hall Hcs).
  - have [br' [lb [Hbr' [Hlb [Hbs [Hass Hlen]]]]]] := branches_block _ _ _ _ _ _ _ Hb Hc Ha.
    move: Hbr'; rw Hbr => -[?]; subst br'.
    have Elb := Hotr _ Hlb.
    move: Hrs; rw /branch_arg (proj2 (Nat.eqb_neq _ _) Ha) => Hrs.
    inversion Hrs as [|tag vs ids b0 ? Htag Hnth He]; subst.
    move: Hnth; rw /= Hbs => -[? ?]; subst ids b0.
    apply: (eval_under Ξ' k _ ρ σ ι lb (bbody br) w HΞ Hρ Hoρ _ Elb Hic He Hwt).
    have Hall := forallb_All _ _ Hclb.
    move: (All_nth_error _ _ _ _ _ Hall Hbs) => /=.
    by rw List.length_rev length_map Hlen Nat.add_comm.
Qed.

Lemma branch_side Ξ' k ρ σ ctors tbrs lbs cs bs c cdecl br w :
  (Z.of_nat #|ctors| < 2 ^ 62)%Z ->
  lambda_of_branches ctors tbrs (map Some lbs) = Some (cs, bs) ->
  Forall2 (fun br lb => otr Σ (bbody br) lb) tbrs lbs ->
  nth_error ctors c = Some cdecl -> nth_error tbrs c = Some br ->
  run_switch ρ (mk_lam_branches cs bs)
    (branch_arg k (ctor_tag (map cstr_arity ctors) c) (cstr_arity cdecl)) w ->
  Forall2 (den k) ρ σ -> forallb (ok k) ρ -> closed_brs #|ρ| (mk_lam_branches cs bs) ->
  #|Ξ'| = k + cstr_arity cdecl ->
  wt_in Ξ' (subst σ (cstr_arity cdecl) (bbody br)) ->
  exists t', ∥ redp Σ Ξ' (subst σ (cstr_arity cdecl) (bbody br)) t' ∥ /\
    den (k + cstr_arity cdecl) w t' /\ ok (k + cstr_arity cdecl) w.
Proof.
  move=> Hct Hb Hlbs Hc Hbr Hrs Hρ Hoρ Hcl HΞ.
  exact: (branch_side_gen Ξ' k ρ σ None _ _ _ _ _ _ _ _ _ Hct Hb Hlbs Hc Hbr Hrs Hρ Hoρ Hcl HΞ).
Qed.

Definition set_pctx (p : predicate term) (pctx : context) : predicate term :=
  {| pparams := pparams p; puinst := puinst p; pcontext := pctx; preturn := preturn p |}.

Definition set_puinst (p : predicate term) (u : Instance.t) : predicate term :=
  {| pparams := pparams p; puinst := u; pcontext := pcontext p; preturn := preturn p |}.

Definition set_bctx (br : branch term) (bctx : context) : branch term :=
  {| bcontext := bctx; bbody := bbody br |}.

Lemma test_context_k_upto (f : nat -> term -> bool) n (Γ Δ : context) :
  eq_context_upto_names Γ Δ -> test_context_k f n Γ = test_context_k f n Δ.
Proof.
  elim=> //= d d' Γ' Δ' Hd HΓ ->.
  by rw (All2_length HΓ); case: Hd.
Qed.

Lemma open_case_upto (Ξ : context) ci (p : predicate term) c (brs : list (branch term)) (pctx : context) (bctxs : list context) :
  is_open_term Ξ (tCase ci p c brs) -> eq_context_upto_names (pcontext p) pctx ->
  All2 (fun br b => eq_context_upto_names (bcontext br) b) brs bctxs ->
  is_open_term Ξ (tCase ci (set_pctx p pctx) c (map2 set_bctx brs bctxs)).
Proof.
  move=> /= /and5P [Hpars Hret Hctx Hc Hbrs] Hp Hb.
  rw /= Hpars -(All2_length Hp) Hret -(test_context_k_upto _ _ _ _ Hp) Hctx Hc /=.
  elim: Hb Hbrs => //= br b brs' bctxs' Hbr _ IH /andP [/andP [H1 H2] H3].
  by rw -(test_context_k_upto _ _ _ _ Hbr) H1 -(All2_length Hbr) H2 IH.
Qed.

Lemma eq_context_upto_names_sym (Γ Δ : context) :
  eq_context_upto_names Γ Δ -> eq_context_upto_names Δ Γ.
Proof.
  elim=> [|d d' Γ' Δ' Hd _ IH]; constructor => //.
  destruct Hd as [na na' T H|na na' b T H]; constructor; by rw /eq_binder_annot in H *.
Qed.



Lemma iclosed_preturn ι n p brs :
  (if ι is Some _ then test_predicate_k (fun _ => true) closedn n p && test_branches_k p closedn n brs
   else true) -> iclosed ι (#|pcontext p| + n) (preturn p).
Proof. by case: ι => //= _ /andP [/andP [_ ->]]. Qed.

Lemma iclosed_bbody ι n p brs c br :
  (if ι is Some _ then test_predicate_k (fun _ => true) closedn n p && test_branches_k p closedn n brs
   else true) -> nth_error brs c = Some br -> iclosed ι (#|bcontext br| + n) (bbody br).
Proof.
  case: ι => //= _ /andP [_ H] E.
  by have /andP [_ ->] := All_nth_error _ _ _ _ _ (forallb_All _ _ H) E.
Qed.

(** The frame of a stuck match. *)
Lemma case_frame_sound Ξ k c1 c2 o1 o2 ci1 ρ1 σ1 ι1 p1 ns1 lt1 tbrs1 mib1 oib1 lbs1 cs1 bs1
    ci2 ρ2 σ2 ι2 p2 ns2 lt2 tbrs2 mib2 oib2 lbs2 cs2 bs2 vt1 vt2 :
  #|Ξ| = k ->
  ienv k ρ1 σ1 ι1 -> lookup_inductive Σ (ci_ind ci1) = Some (mib1, oib1) ->
  ci_npar ci1 = ind_npars mib1 -> is_assumption_context (pcontext p1) ->
  otr Σ (preturn p1) lt1 -> #|ns1| = #|pcontext p1| ->
  Forall2 (fun br lb => otr Σ (bbody br) lb) tbrs1 lbs1 ->
  lambda_of_branches (ind_ctors oib1) tbrs1 (map Some lbs1) = Some (cs1, bs1) ->
  (if ι1 is Some _ then test_predicate_k (fun _ => true) closedn #|σ1| p1 &&
     test_branches_k p1 closedn #|σ1| tbrs1 else true) ->
  ienv k ρ2 σ2 ι2 -> lookup_inductive Σ (ci_ind ci2) = Some (mib2, oib2) ->
  ci_npar ci2 = ind_npars mib2 -> otr Σ (preturn p2) lt2 -> #|ns2| = #|pcontext p2| ->
  Forall2 (fun br lb => otr Σ (bbody br) lb) tbrs2 lbs2 ->
  lambda_of_branches (ind_ctors oib2) tbrs2 (map Some lbs2) = Some (cs2, bs2) ->
  (if ι2 is Some _ then test_predicate_k (fun _ => true) closedn #|σ2| p2 &&
     test_branches_k p2 closedn #|σ2| tbrs2 else true) ->
  forallb (ok k) ρ1 -> closedL #|ρ1| (mkLlam ns1 lt1) -> closed_brs #|ρ1| (mk_lam_branches cs1 bs1) ->
  forallb (ok k) ρ2 -> closedL #|ρ2| (mkLlam ns2 lt2) -> closed_brs #|ρ2| (mk_lam_branches cs2 bs2) ->
  eval ρ1 (mkLlam ns1 lt1) vt1 -> eval ρ2 (mkLlam ns2 lt2) vt2 -> P_val Conv k vt1 vt2 ->
  sound_branches k ρ1 (mk_lam_branches cs1 bs1) ρ2 (mk_lam_branches cs2 bs2) (rtbl Σ ci1) ->
  spine_conv Ξ c1 c2 -> conv_sq Ξ c1 c2 -> #|o1| = #|o2| ->
  R Ξ (zip c1 (F_case ci1 (map_predicate_k id (subst σ1) 0 (inst_pred ι1 p1))
                 (map_branches_k (subst σ1) id 0 (inst_brs ι1 tbrs1)) :: o1))
      (zip c2 (F_case ci2 (map_predicate_k id (subst σ2) 0 (inst_pred ι2 p2))
                 (map_branches_k (subst σ2) id 0 (inst_brs ι2 tbrs2)) :: o2)) ->
  conv_sq Ξ (tCase ci1 (map_predicate_k id (subst σ1) 0 (inst_pred ι1 p1)) c1
               (map_branches_k (subst σ1) id 0 (inst_brs ι1 tbrs1)))
            (tCase ci2 (map_predicate_k id (subst σ2) 0 (inst_pred ι2 p2)) c2
               (map_branches_k (subst σ2) id 0 (inst_brs ι2 tbrs2))) /\
  spine_conv Ξ (tCase ci1 (map_predicate_k id (subst σ1) 0 (inst_pred ι1 p1)) c1
               (map_branches_k (subst σ1) id 0 (inst_brs ι1 tbrs1)))
            (tCase ci2 (map_predicate_k id (subst σ2) 0 (inst_pred ι2 p2)) c2
               (map_branches_k (subst σ2) id 0 (inst_brs ι2 tbrs2))).
Proof.
  move=> HΞ Hρ1 Hi1 Hn1 Hpa1 Hlt1 Hns1 Hlbs1 Hb1 Hic1 Hρ2 Hi2 Hn2 Hlt2 Hns2 Hlbs2 Hb2 Hic2
    Hoρ1 Hpt1 Hbr1 Hoρ2 Hpt2 Hbr2 He1 He2 [Hcp Hst] HPb Hrg Hc Ho HR12.
  set p1' := map_predicate_k id (subst σ1) 0 (inst_pred ι1 p1) in HR12 *.
  set p2' := map_predicate_k id (subst σ2) 0 (inst_pred ι2 p2) in HR12 *.
  set brs1' := map_branches_k (subst σ1) id 0 (inst_brs ι1 tbrs1) in HR12 *.
  set brs2' := map_branches_k (subst σ2) id 0 (inst_brs ι2 tbrs2) in HR12 *.
  have [Eu [Hpars [[Hpctx] Hbodies]]] :=
    inv_frame _ _ HR Ξ c1 c2 (F_case ci1 p1' brs1') (F_case ci2 p2' brs2') o1 o2 HR12 Ho Hrg Hc.
  have [HRret HRbrs] : R (Ξ ,,, inst_case_predicate_context p1') (preturn p1') (preturn p2') /\
    (conv_sq (Ξ ,,, inst_case_predicate_context p1') (preturn p1') (preturn p2') ->
     ci_ind ci2 = ci_ind ci1 /\ ci_npar ci2 = ci_npar ci1 /\
     Forall2 (fun br1 br2 => ∥ eq_context_upto_names (bcontext br1) (bcontext br2) ∥ /\
               R (Ξ ,,, inst_case_branch_context p1' br1) (bbody br1) (bbody br2)) brs1' brs2').
  { apply: Hbodies; first by rw /p1' /= inst_pred_pcontext.
    rw /brs1' forallb_map /=.
    apply: Forall_forallb; last by move=> br; exact: id.
    case: (ι1) => [u|] /=; [apply/Forall_map|];
      apply: (Forall2_Forall_right (lambda_of_branches_ctx _ _ _ _ _ Hb1)); by move=> cd br []. }
  have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
  have Ho1 : is_open_term Ξ (tCase ci1 p1' c1 brs1') := open_zip_inner _ _ o1 Hs1.
  have Ho2 : is_open_term Ξ (tCase ci2 p2' c2 brs2') := open_zip_inner _ _ o2 Hs2.
  (* return types *)
  have Hret : conv_sq (Ξ ,,, inst_case_predicate_context p1') (preturn p1') (preturn p2').
  { set Δ := inst_case_predicate_context p1'.
    have Hj1 : #|Δ| = #|pcontext p1| by rw /Δ inst_case_predicate_context_length /p1' /= inst_pred_pcontext.
    have Hj2 : #|pcontext p2| = #|pcontext p1|.
      by move: (All2_length Hpctx); rw /p1' /p2' /= !inst_pred_pcontext.
    have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HRret.
    have [HΞΔ [Hsr1 Hsr2]] := inv_scope _ _ HR _ _ _ HRret.
    move: Hw1 Hw2 Hsr1 Hsr2 HRret; rw /p1' /p2' /= !Nat.add_0_r !inst_pred_pcontext !inst_pred_preturn
      => Hw1 Hw2 Hsr1 Hsr2 HRret.
    have [Hovt1 Hside1] := pred_side_gen Ξ k ρ1 σ1 ι1 p1 ns1 lt1 vt1 Δ HΞ Hj1 Hρ1 Hoρ1 Hpt1 Hlt1 Hns1
      (iclosed_preturn _ _ _ _ Hic1) He1 Hw1.
    have [Hovt2 Hside2] := pred_side_gen Ξ k ρ2 σ2 ι2 p2 ns2 lt2 vt2 Δ HΞ ltac:(by rw Hj2) Hρ2 Hoρ2 Hpt2
      Hlt2 Hns2 (iclosed_preturn _ _ _ _ Hic2) He2 Hw2.
    have HΞΔl : #|Ξ ,,, Δ| = k + #|pcontext p1| by rw app_context_length Hj1 HΞ Nat.add_comm.
    case: Hside1 => [[Hz1 [c1' [Hr1 Hd1]]]|[n1 [b1 [Evt1 [Hn1' Hap1]]]]];
    case: Hside2 => [[Hz2 [c2' [Hr2 Hd2]]]|[n2 [b2 [Evt2 [Hn2' Hap2]]]]]; try lia.
    - rw Hz1 in Hr1 Hsr1 HRret HΞΔl; rw Hz2 in Hr2 Hsr2 HRret.
      rw Hz1 Hz2.
      apply: (conv_red_both _ _ _ c1' c2' HΞΔ Hsr1 Hsr2 Hr1 Hr2).
      apply: (Hst 0 (Ξ ,,, Δ) vt1 vt2) => //; rw ?Nat.add_0_r //; try by left.
      exact: inv_red _ _ HR _ _ _ _ _ HRret Hr1 Hr2.
    - subst vt1 vt2.
      have [v1' [v2' [Ha1 Ha2]]] := peel_exists k #|pcontext p1| _ _ _ _ _ _ Hcp ltac:(lia).
      have [c1' [Hr1 [Hd1 Hov1]]] := Hap1 v1' Ha1.
      rw Hj2 in Hap2 Hsr2 HRret *.
      have [c2' [Hr2 [Hd2 Hov2]]] := Hap2 v2' Ha2.
      apply: (conv_red_both _ _ _ c1' c2' HΞΔ Hsr1 Hsr2 Hr1 Hr2).
      apply: (Hst #|pcontext p1| (Ξ ,,, Δ) v1' v2') => //.
      + by right; exists ρ1, n1, b1; split => //; split => //; lia.
      + by right; exists ρ2, n2, b2; split => //; split => //; lia.
      + exact: inv_red _ _ HR _ _ _ _ _ HRret Hr1 Hr2. }
  (* the case annotations, then the branches *)
  have [Ei [En {}HRbrs]] := HRbrs Hret.
  move: Hi2; rw Ei Hi1 => -[? ?]; subst mib2 oib2.
  have Hctx1 := lambda_of_branches_ctx _ _ _ _ _ Hb1.
  have Hctx2 := lambda_of_branches_ctx _ _ _ _ _ Hb2.
  have Hbrs : forall n br1 br2, nth_error brs1' n = Some br1 -> nth_error brs2' n = Some br2 ->
      conv_sq (Ξ ,,, inst_case_branch_context p1' br1) (bbody br1) (bbody br2).
  { move=> n br1 br2; rw /brs1' /brs2' !nth_error_map.
    case E1': (nth_error (inst_brs ι1 tbrs1) n) => [b1'|] // [<-].
    case E2': (nth_error (inst_brs ι2 tbrs2) n) => [b2'|] // [<-].
    have [b1 [E1 [Ec1 Eb1]]] := inst_brs_nth_inv _ _ _ _ E1'.
    have [b2 [E2 [Ec2 Eb2]]] := inst_brs_nth_inv _ _ _ _ E2'.
    have [cdecl [Ec [Hl1 _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ E1 Hctx1.
    have [cdecl' [Ec' [Hl2 _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ E2 Hctx2.
    rw Ec in Ec'; case: Ec' => ?; subst cdecl'.
    have Hrt : nth_error (rtbl Σ ci1) n = Some (ctor_tag (cstr_arities oib1) n, cstr_arity cdecl).
      by rw /rtbl Hi1 nth_error_mapi /cstr_arities nth_error_map Ec.
    have [w1 [w2 [Hrs1 [Hrs2 [_ Hsw]]]]] := HPb _ _ _ Hrt.
    have [br1' [Ebr1' [_ HRb]]] : exists br, nth_error brs2' n = Some br /\
        ∥ eq_context_upto_names (bcontext (map_branch_k (subst σ1) id 0 b1')) (bcontext br) ∥ /\
        R (Ξ ,,, inst_case_branch_context p1' (map_branch_k (subst σ1) id 0 b1'))
          (bbody (map_branch_k (subst σ1) id 0 b1')) (bbody br).
      apply: (Forall2_nth_error_Some n _ HRbrs).
      by rw /brs1' nth_error_map E1'.
    move: Ebr1'; rw /brs2' nth_error_map E2' => -[?]; subst br1'.
    have [Hwb1 Hwb2] := inv_wt _ _ HR _ _ _ HRb.
    have [HΞb [Hsb1 Hsb2]] := inv_scope _ _ HR _ _ _ HRb.
    move: Hwb1 Hwb2 Hsb1 Hsb2 HRb; rw /= !Nat.add_0_r Ec1 Ec2 Eb1 Eb2 Hl1 Hl2 => Hwb1 Hwb2 Hsb1 Hsb2 HRb.
    set Ξ' := Ξ ,,, inst_case_branch_context p1' (map_branch_k (subst σ1) id 0 b1')
      in Hwb1 Hwb2 Hsb1 Hsb2 HRb HΞb *.
    have HΞ' : #|Ξ'| = k + cstr_arity cdecl.
      by rw /Ξ' app_context_length inst_case_branch_context_length /= Ec1 Hl1 HΞ Nat.add_comm.
    have Hc1 := iclosed_bbody _ _ _ _ _ _ Hic1 E1; rw Hl1 in Hc1.
    have Hc2 := iclosed_bbody _ _ _ _ _ _ Hic2 E2; rw Hl2 in Hc2.
    have [t1' [Hr1 [Hd1 Hov1]]] := branch_side_gen Ξ' k ρ1 σ1 ι1 _ _ _ _ _ _ _ _ w1 (CB _ _ _ Hi1)
      Hb1 Hlbs1 Ec E1 Hrs1 Hρ1 Hoρ1 Hbr1 HΞ' Hc1 Hwb1.
    have [t2' [Hr2 [Hd2 Hov2]]] := branch_side_gen Ξ' k ρ2 σ2 ι2 _ _ _ _ _ _ _ _ w2 (CB _ _ _ Hi1)
      Hb2 Hlbs2 Ec E2 Hrs2 Hρ2 Hoρ2 Hbr2 HΞ' Hc2 Hwb2.
    apply: (conv_red_both _ _ _ t1' t2' HΞb Hsb1 Hsb2 Hr1 Hr2).
    apply: (Hsw 0 Ξ' w1 w2) => //; rw ?Nat.add_0_r //; try by left.
    exact: inv_red _ _ HR _ _ _ _ _ HRb Hr1 Hr2. }
  (* the middle term: the right-hand side with the binder contexts of the left-hand side *)
  have Hlb : #|brs1'| = #|brs2'| by rw (Forall2_length HRbrs).
  have [Hbctx] : ∥ All2 (fun br b => eq_context_upto_names (bcontext br) b) brs2' (map bcontext brs1') ∥.
  { apply: All2_of_nth; first by rw length_map Hlb.
    move=> n x y Hx; rw nth_error_map.
    case Ey: (nth_error brs1' n) => [z|] //= [<-].
    have [x' [Ex' [[Hup] _]]] := Forall2_nth_error_Some n z HRbrs Ey.
    rw Ex' in Hx; case: Hx => <-.
    by constructor; exact: eq_context_upto_names_sym. }
  set p2'' := set_pctx (set_puinst p2' (puinst p1')) (pcontext p1').
  set brs2'' := map2 set_bctx brs2' (map bcontext brs1').
  have HoM : is_open_term Ξ (tCase ci1 p2'' c2 brs2'').
    exact: open_case_upto _ _ (set_puinst p2' (puinst p1')) _ _ _ _ Ho2
      (eq_context_upto_names_sym _ _ Hpctx) Hbctx.
  have [Hparams] := Forall2_conv_All2 _ _ _ Hpars.
  have [Hbrs_all] : ∥ All2 (fun br br' => bcontext br' = bcontext br ×
      Σ ;;; Ξ ,,, inst_case_branch_context p1' br |- bbody br =ηp bbody br') brs1' brs2'' ∥.
  { apply: All2_of_nth; first by rw /brs2'' length_map2_eq // length_map.
    move=> n x y Hx; rw /brs2''.
    case Ez: (nth_error brs2' n) => [z|]; last first.
      by move/nth_error_Some_length: Hx; move/nth_error_None: Ez; lia.
    rw (nth_error_map2 _ _ _ _ _ _ Ez (map_nth_error _ _ _ Hx)) => -[<-].
    have [Hb] := Hbrs n x z Hx Ez.
    by constructor; split. }
  have [Hcb] : ∥ All2 (fun br br' => eq_context_upto_names (bcontext br) (bcontext br') ×
      Σ ;;; Ξ ,,, inst_case_branch_context p2'' br ⊢ bbody br ≤s[Conv] bbody br') brs2'' brs2' ∥.
  { apply: All2_of_nth; first by rw /brs2'' length_map2_eq // length_map.
    move=> n x y Hx Ey.
    have [a [b [Ea [Eb Exy]]]] := nth_error_map2_inv set_bctx brs2' (map bcontext brs1') n x Hx.
    subst x.
    move: Ea; rw Ey => -[?]; subst a.
    move: Eb; rw nth_error_map; case Eb1: (nth_error brs1' n) => [br1|] //= [<-].
    have [y' [Ey' [[Hup] _]]] := Forall2_nth_error_Some n br1 HRbrs Eb1.
    move: Ey'; rw Ey => -[?]; subst y'.
    by constructor; split => //; apply: cumul_Refl. }
  split; last first.
  { apply: sc_case => //.
    apply: (Forall2_nth_impl _ _ _ _ HRbrs) => n br1 br2 E1 E2 [Hctx _].
    by split => //; exact: Hbrs E1 E2. }
  case: Hret => Hret; case: Hc => Hc.
  apply: (conv_trans _ _ (tCase ci1 p2'' c2 brs2'') _ HΞc HoM).
  { constructor; apply: convSpecηp_Case => //. }
  (* the relevance of the match, as [=η] allows ([relevance_Case]) *)
  apply: (conv_trans _ _ (tCase ci1 p2' c2 brs2') _ HΞc Ho2); last first.
  { by constructor; apply: convηp_eta; apply: convη_rel; constructor. }
  - constructor; apply: convηp_eta; apply: convη_spec; apply: cumul_Case.
    + split; first by apply: All2_refl => x; apply: cumul_Refl.
      split; first exact: Eu.
      split; first exact: Hpctx.
      exact: cumul_Refl.
    + exact: cumul_Refl.
    + exact: Hcb.
Qed.


Lemma stack_switch_sound k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 :
  eval ρ1 pt1 vt1 -> eval ρ2 pt2 vt2 -> P_val Conv k vt1 vt2 ->
  sound_branches k ρ1 brs1 ρ2 brs2 (rtbl Σ ci1) ->
  conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2 ->
  sound_stack k (Zswitch ci1 ρ1 pt1 brs1 :: stk1) (Zswitch ci2 ρ2 pt2 brs2 :: stk2).
Proof.
  move=> He1 He2 HPt HPb Hcs IH Ξ c1 c2 st1 st2 o1 o2 HΞ H1 H2 Ho1 Ho2 Hrg Hc Ho HR12.
  inversion H1 as [| |? ? σ1 ι1 p1 tbrs1 mib1 oib1 lt1 ns1 lbs1 cs1 bs1 ? st1' Hρ1 Hi1 Hn1 Hpa1 Hlt1 Hns1 Hlbs1 Hb1 Hcl1 Hst1| |]; subst.
  inversion H2 as [| |? ? σ2 ι2 p2 tbrs2 mib2 oib2 lt2 ns2 lbs2 cs2 bs2 ? st2' Hρ2 Hi2 Hn2 _ Hlt2 Hns2 Hlbs2 Hb2 Hcl2 Hst2| |]; subst.
  move: Ho1 Ho2 => /= /andP [/andP [/andP [Hoρ1 Hpt1] Hbr1] Hos1] /andP [/andP [/andP [Hoρ2 Hpt2] Hbr2] Hos2].
  have Hl := conv_stack_len _ _ _ _ _ Hcs Hst1 Hst2.
  have Hcase := case_frame_sound Ξ _ c1 c2 (st1' ++ o1) (st2' ++ o2) ci1 ρ1 σ1 ι1 p1 ns1 lt1 tbrs1 mib1 oib1 lbs1 cs1 bs1
    ci2 ρ2 σ2 ι2 p2 ns2 lt2 tbrs2 mib2 oib2 lbs2 cs2 bs2 vt1 vt2 erefl Hρ1 Hi1 Hn1 Hpa1 Hlt1 Hns1 Hlbs1 Hb1 Hcl1
    Hρ2 Hi2 Hn2 Hlt2 Hns2 Hlbs2 Hb2 Hcl2
    Hoρ1 Hpt1 Hbr1 Hoρ2 Hpt2 Hbr2 He1 He2 HPt HPb Hrg Hc ltac:(by rw !length_app Hl Ho) HR12.
  case: Hcase => Hcase Hrt.
  rw /=.
  by apply: (IH Ξ _ _ st1' st2' o1 o2).
Qed.

(** ** Fixpoints

    [conv_fix] ([fix_sound]): [inv_fix] gives [fix_rel] on the
    substituted blocks; the types are evaluated ([eval_den]) and compared
    ([P_val] of the types), then the bodies, closures over fresh variables
    for the functions ([fix_body_den]: the function [j] is the level
    [k + j], i.e. [tRel (n - 1 - j)] at depth [k + n], the variable of
    [fix_context]), compared at depth [k + n] in [Ξ ,,, fix_context m1]
    (their arity is positive: [conv_fun] applies them to [min] fresh
    variables, so a body without a leading lambda has no derivation, as
    the VM's [decompose_vfun2] fails); the blocks are then convertible by
    [convSpecη_Fix] after renaming the binders of the right-hand block
    ([conv_rename_defs], a [convη_rel] step). An applied fixpoint ([fix_app_sound]) and a
    fixpoint stuck on its recursive argument ([stack_fix_sound]) are then
    compared as applications below the fixpoint head ([sc_fix],
    [args_sound]). *)

(** The block of a fixpoint substituted by [σ]. *)
Definition msub (σ : list term) (mfix : mfixpoint term) : mfixpoint term :=
  map (map_def (subst σ 0) (subst σ (#|mfix| + 0))) mfix.

Lemma subst_tFix σ mfix i : subst σ 0 (tFix mfix i) = tFix (msub σ mfix) i.
Proof. by []. Qed.

Lemma subst_tCoFix σ mfix i : subst σ 0 (tCoFix mfix i) = tCoFix (msub σ mfix) i.
Proof. by []. Qed.

Lemma length_msub σ mfix : #|msub σ mfix| = #|mfix|.
Proof. exact: length_map. Qed.

Lemma nth_error_msub_inst_mfix σ ι mfix j dd : nth_error mfix j = Some dd ->
  exists d', nth_error (msub σ (inst_mfix ι mfix)) j = Some d' /\
    dtype d' = subst σ 0 (inst_term ι (dtype dd)) /\ dbody d' = subst σ #|mfix| (inst_term ι (dbody dd)).
Proof.
move=> Hdd; case: ι => [u|] /=; rw /msub ?nth_error_map Hdd /=; eexists; split; try reflexivity.
all: by rw ?length_map Nat.add_0_r.
Qed.

Lemma ok_Vfix k ρ defs i args :
  ok k (Vfix ρ defs i args) = forallb (ok k) ρ && closed_defs #|ρ| defs && forallb (ok k) args.
Proof.
  rw /ok /= !ok_split.
  by case: (forallb codeok ρ); case: (closed_defs _ _); case: (forallb codeok args);
    case: (forallb (levels_lt k) ρ); case: (forallb (levels_lt k) args).
Qed.

Lemma ok_Vcofix k ρ defs i args :
  ok k (Vcofix ρ defs i args) =
  forallb (ok k) ρ && closed_cofix_defs #|ρ| defs && forallb (ok k) args.
Proof.
  rw /ok /= !ok_split.
  by case: (forallb codeok ρ); case: (closed_cofix_defs _ _); case: (forallb codeok args);
    case: (forallb (levels_lt k) ρ); case: (forallb (levels_lt k) args).
Qed.

(** The body of a function of a block, closed over fresh variables for the
    functions of the block ([fix_bodies], [mk_fix_body]), denotes the body
    of the substituted fixpoint, in the context of the functions. *)
Lemma fix_body_den_gen k n ρ σ ι t l ids b :
  ienv k ρ σ ι -> forallb (ok k) ρ -> closedL (#|ρ| + n) l ->
  otr Σ t l -> iclosed ι (n + #|σ|) t -> decompose_Llam l = (ids, b) -> 0 < #|ids| ->
  den (k + n) (Vclos (List.rev (fresh k n) ++ ρ) #|ids| b) (subst σ n (inst_term ι t)) /\
  ok (k + n) (Vclos (List.rev (fresh k n) ++ ρ) #|ids| b).
Proof.
  move=> Hρ Hoρ Hl Ht Hic Hdec Hm.
  have Hb := otr_decompose_inv Σ _ _ _ _ Ht Hdec.
  have Hcb : closedL (#|ρ| + n + #|ids|) b := closedL_decompose _ _ _ _ Hl Hdec.
  have Hcb' : closedL (n + #|ids| + #|ρ|) b by rw (_ : n + #|ids| + #|ρ| = #|ρ| + n + #|ids|) //; lia.
  have Hict : iclosed ι (n + #|ids| + #|σ|) (mkApps (lift0 #|ids| t) (rels #|ids|)).
    case: (ι) Hic => //= _ Hc.
    by rw (_ : n + #|ids| + #|σ| = #|ids| + (n + #|σ|)); [lia | exact: closedn_lift_rels].
  have Es := otr_lift_ienv k ρ σ ι n _ _ _ Hρ Hcb' Hb Hict.
  rw (_ : n + #|ids| + #|σ| = n + #|σ| + #|ids|) in Es; first lia.
  rw lift_mkApps map_lift_rels in Es; first lia.
  rw -(permute_lift t n (n + #|σ|) #|ids| 0 (Nat.le_0_l _)) in Es.
  have Esub := subst_peel σ n 0 (inst_term ι t); rw /= -inst_term_lift in Esub.
  have Hρ' := ienv_fresh k n ρ σ ι Hρ Hoρ.
  have Hoρ' := ok_fresh_env k n ρ Hoρ.
  split.
  - rw /den -Esub.
    apply: den_clos_gen; [exact: ienv_inst_env Hρ' | exact: Hm | | exact: Es |].
    + exact: lam_like_lift (otr_decompose_like _ _ _ _ _ Ht Hdec).
    + by apply: iclosed_closedn; rw length_peel_env; exact: iclosed_lift.
  - move: Hoρ'; rw ok_split => /andP [Hc Hl'].
    rw /ok /= Hc Hl' /= andbT.
    by apply: closedL_up Hcb _; rw length_app List.length_rev length_fresh; lia.
Qed.

Lemma fix_body_den k n ρ σ t l ids b :
  Forall2 (den k) ρ σ -> forallb (ok k) ρ -> closedL (#|ρ| + n) l ->
  otr Σ t l -> decompose_Llam l = (ids, b) -> 0 < #|ids| ->
  den (k + n) (Vclos (List.rev (fresh k n) ++ ρ) #|ids| b) (subst σ n t) /\
  ok (k + n) (Vclos (List.rev (fresh k n) ++ ρ) #|ids| b).
Proof.
  move=> Hρ Hoρ Hl Ht; exact: (fix_body_den_gen k n ρ σ None t l ids b Hρ Hoρ Hl Ht erefl).
Qed.

(** The binder names of [m1] on the block [m2]. *)
Fixpoint rename_defs (m1 m2 : mfixpoint term) : mfixpoint term :=
  match m1, m2 with
  | d1 :: m1, d2 :: m2 =>
    {| dname := dname d1; dtype := dtype d2; dbody := dbody d2; rarg := rarg d2 |} :: rename_defs m1 m2
  | _, _ => []
  end.

Lemma length_rename_defs m1 m2 : #|m1| = #|m2| -> #|rename_defs m1 m2| = #|m2|.
Proof. by elim: m1 m2 => [|d1 m1 IH] [|d2 m2] //= [/IH ->]. Qed.

Lemma nth_rename_defs m1 m2 j d1 d2 :
  nth_error m1 j = Some d1 -> nth_error m2 j = Some d2 ->
  nth_error (rename_defs m1 m2) j =
  Some {| dname := dname d1; dtype := dtype d2; dbody := dbody d2; rarg := rarg d2 |}.
Proof.
  elim: m1 m2 j => [|x m1 IH] [|y m2] [|j] //=; first by move=> [->] [->].
  exact: IH.
Qed.

Lemma open_rename_defs (Ξ : context) m1 m2 i :
  #|m1| = #|m2| -> is_open_term Ξ (tFix m2 i) -> is_open_term Ξ (tFix (rename_defs m1 m2) i).
Proof.
  move=> Hl; rw /= (length_rename_defs _ _ Hl).
  move: (shiftnP #|m2| _) => Q.
  by elim: m1 m2 {Hl} => [|d1 m1 IH] [|d2 m2] //= /andP [Hd /IH ->]; rw andbT.
Qed.

(** Changing the binder annotations of a block ([relevance_Fix]). *)
Lemma conv_rename_defs (Ξ : context) m1 m2 i :
  #|m1| = #|m2| -> conv_sq Ξ (tFix (rename_defs m1 m2) i) (tFix m2 i).
Proof.
  move=> H; constructor; apply: convηp_eta; apply: convη_sym; apply: convη_rel.
  apply: relevance_Fix.
  by elim: m1 m2 H => [|d1 m1 IH] [|d2 m2] //= [/IH H]; constructor.
Qed.

(** The statement for [conv_fix]: blocks closed by environments that
    denote [σ1], [σ2] and compared as the VM may compare them have
    convertible types, and the functions [i] are convertible. *)
Definition sound_fix_at (k : nat) (ρ1 : env) (defs1 : list lfixdef) (ρ2 : env) (defs2 : list lfixdef)
    (Ξ : context) (σ1 σ2 : list term) (ι1 ι2 : option (list Level.t)) (mfix1 mfix2 : mfixpoint term) (i : nat)
    : Prop :=
  #|Ξ| = k ->
  ienv k ρ1 σ1 ι1 -> ienv k ρ2 σ2 ι2 ->
  iclosed ι1 #|σ1| (tFix mfix1 i) -> iclosed ι2 #|σ2| (tFix mfix2 i) ->
  otr_defs Σ mfix1 defs1 -> otr_defs Σ mfix2 defs2 ->
  forallb (ok k) ρ1 -> forallb (ok k) ρ2 -> closed_defs #|ρ1| defs1 -> closed_defs #|ρ2| defs2 ->
  is_closed_context Ξ ->
  is_open_term Ξ (tFix (msub σ1 (inst_mfix ι1 mfix1)) i) -> is_open_term Ξ (tFix (msub σ2 (inst_mfix ι2 mfix2)) i) ->
  fix_rel Σ R Ξ (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2)) ->
  Forall2 (fun d1 d2 => conv_sq Ξ (dtype d1) (dtype d2)) (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2)) /\
  conv_sq Ξ (tFix (msub σ1 (inst_mfix ι1 mfix1)) i) (tFix (msub σ2 (inst_mfix ι2 mfix2)) i).

Definition sound_fix (k : nat) (ρ1 : env) (defs1 : list lfixdef) (ρ2 : env) (defs2 : list lfixdef) : Prop :=
  forall Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i, sound_fix_at k ρ1 defs1 ρ2 defs2 Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i.

Lemma nth_fix_bodies k ρ defs j d :
  nth_error defs j = Some d ->
  nth_error (fix_bodies k ρ defs) j = Some (fix_body_val (List.rev (fresh k #|defs|) ++ ρ) d).
Proof. by move=> H; rw /fix_bodies nth_error_map H. Qed.

Lemma iclosed_fix_nth ι k mfix i j d : iclosed ι k (tFix mfix i) -> nth_error mfix j = Some d ->
  iclosed ι k (dtype d) && iclosed ι (#|mfix| + k) (dbody d).
Proof. by case: ι => //= _ H E; exact: All_nth_error _ _ _ _ _ (forallb_All _ _ H) E. Qed.

Lemma iclosed_cofix_nth ι k mfix i j d : iclosed ι k (tCoFix mfix i) -> nth_error mfix j = Some d ->
  iclosed ι k (dtype d) && iclosed ι (#|mfix| + k) (dbody d).
Proof. by case: ι => //= _ H E; exact: All_nth_error _ _ _ _ _ (forallb_All _ _ H) E. Qed.

Lemma fix_sound k ρ1 defs1 ρ2 defs2 vts1 vts2 :
  map lf_rarg defs1 = map lf_rarg defs2 ->
  Forall2 (fun d vt => eval ρ1 (lf_type d) vt) defs1 vts1 ->
  Forall2 (fun d vt => eval ρ2 (lf_type d) vt) defs2 vts2 ->
  Forall2 (P_val Conv k) vts1 vts2 ->
  Forall2 (P_val Conv (k + #|defs1|)) (fix_bodies k ρ1 defs1) (fix_bodies k ρ2 defs2) ->
  sound_fix k ρ1 defs1 ρ2 defs2.
Proof.
  move=> Hr Ht1 Ht2 HPt HPb Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i.
  move=> HΞ Hρ1 Hρ2 Hic1 Hic2 Hd1 Hd2 Ho1 Ho2 Hc1 Hc2 HΞc Hop1 Hop2 Hfr.
  set n := #|defs1|.
  have Hn2 : #|defs2| = n by rw /n -(length_map lf_rarg defs1) Hr length_map.
  have Hm1 : #|mfix1| = n := Forall2_length Hd1.
  have Hm2 : #|mfix2| = n by rw (Forall2_length Hd2).
  set m1 := msub σ1 (inst_mfix ι1 mfix1); set m2 := msub σ2 (inst_mfix ι2 mfix2).
  have Hlm : #|m1| = #|m2| by rw /m1 /m2 !length_msub !length_inst_mfix Hm1 Hm2.
  have [HRt Hbod] := Hfr Hlm.
  (* the j-th parts of both sides *)
  have parts : forall j x y, nth_error m1 j = Some x -> nth_error m2 j = Some y ->
      exists dd1 dd2 ld1 ld2, nth_error mfix1 j = Some dd1 /\ nth_error mfix2 j = Some dd2 /\
        nth_error defs1 j = Some ld1 /\ nth_error defs2 j = Some ld2 /\
        x = {| dname := dname dd1; dtype := subst σ1 0 (inst_term ι1 (dtype dd1));
               dbody := subst σ1 n (inst_term ι1 (dbody dd1)); rarg := rarg dd1 |} /\
        y = {| dname := dname dd2; dtype := subst σ2 0 (inst_term ι2 (dtype dd2));
               dbody := subst σ2 n (inst_term ι2 (dbody dd2)); rarg := rarg dd2 |} /\
        (rarg dd1 = lf_rarg ld1 /\ otr Σ (dtype dd1) (lf_type ld1) /\ otr Σ (dbody dd1) (lf_body ld1)) /\
        (rarg dd2 = lf_rarg ld2 /\ otr Σ (dtype dd2) (lf_type ld2) /\ otr Σ (dbody dd2) (lf_body ld2)).
  { move=> j x y; rw /m1 /m2 /msub !nth_error_map !length_inst_mfix Hm1 Hm2 !Nat.add_0_r.
    case E1': (nth_error (inst_mfix ι1 mfix1) j) => [dd1'|] //= [<-].
    case E2': (nth_error (inst_mfix ι2 mfix2) j) => [dd2'|] //= [<-].
    have [dd1 [E1 ->]] := nth_error_inst_mfix_inv _ _ _ _ E1'.
    have [dd2 [E2 ->]] := nth_error_inst_mfix_inv _ _ _ _ E2'.
    have [ld1 [El1 H1]] := Forall2_nth_error_Some _ _ Hd1 E1.
    have [ld2 [El2 H2]] := Forall2_nth_error_Some _ _ Hd2 E2.
    by exists dd1, dd2, ld1, ld2. }
  (* the types *)
  have Htypes : Forall2 (fun d1 d2 => conv_sq Ξ (dtype d1) (dtype d2)) m1 m2.
  { apply: (Forall2_nth_impl _ _ _ _ HRt) => j x y Ex Ey HR12.
    have [dd1 [dd2 [ld1 [ld2 [E1 [E2 [El1 [El2 [Ex' [Ey' [[_ [Hty1 _]] [_ [Hty2 _]]]]]]]]]]]]] :=
      parts _ _ _ Ex Ey.
    subst x y; rw /= in HR12 *.
    have [vt1 [Ev1 Hev1]] := Forall2_nth_error_Some _ _ Ht1 El1.
    have [vt2 [Ev2 Hev2]] := Forall2_nth_error_Some _ _ Ht2 El2.
    have [vt2' [Ev2' [_ HPv]]] := Forall2_nth_error_Some _ _ HPt Ev1.
    rw Ev2 in Ev2'; case: Ev2' => ?; subst vt2'.
    have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
    have [_ [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
    have /andP [Hct1 _] := iclosed_fix_nth _ _ _ _ _ _ Hic1 E1.
    have /andP [Hct2 _] := iclosed_fix_nth _ _ _ _ _ _ Hic2 E2.
    have [t1' [Hr1 [Hdt1 Hot1]]] := eval_den_inst Ξ k ρ1 _ _ _ σ1 ι1 Hev1 Hty1 Hρ1 Ho1
      (proj1 (closed_defs_nth _ _ _ _ Hc1 El1)) Hct1 Hw1.
    have [t2' [Hr2 [Hdt2 Hot2]]] := eval_den_inst Ξ k ρ2 _ _ _ σ2 ι2 Hev2 Hty2 Hρ2 Ho2
      (proj1 (closed_defs_nth _ _ _ _ Hc2 El2)) Hct2 Hw2.
    have HR' := inv_red _ _ HR _ _ _ _ _ HR12 Hr1 Hr2.
    apply: (conv_red_both _ _ _ _ _ HΞc Hs1 Hs2 Hr1 Hr2).
    apply: (HPv 0 Ξ vt1 vt2) => //; rw ?Nat.add_0_r //; by left. }
  split => //.
  have Hbods := Hbod Htypes.
  (* the bodies, under the functions of the left-hand block *)
  have Hbconv : Forall2 (fun d1 d2 => conv_sq (Ξ ,,, fix_context m1) (dbody d1) (dbody d2)) m1 m2.
  { apply: (Forall2_nth_impl _ _ _ _ Hbods) => j x y Ex Ey HR12.
    have [dd1 [dd2 [ld1 [ld2 [E1 [E2 [El1 [El2 [Ex' [Ey' [[_ [_ Hb1]] [_ [_ Hb2]]]]]]]]]]]]] :=
      parts _ _ _ Ex Ey.
    subst x y; rw /= in HR12 *.
    have Ef1 := nth_fix_bodies k ρ1 defs1 j ld1 El1.
    have Ef2 := nth_fix_bodies k ρ2 defs2 j ld2 El2.
    rw -/n Hn2 in Ef1 Ef2.
    case Edc1: (decompose_Llam (lf_body ld1)) => [ids1 b1].
    case Edc2: (decompose_Llam (lf_body ld2)) => [ids2 b2].
    move: Ef1 Ef2; rw /fix_body_val Edc1 Edc2 => Ef1 Ef2.
    have HPv : P_val Conv (k + n) (Vclos (List.rev (fresh k n) ++ ρ1) #|ids1| b1)
        (Vclos (List.rev (fresh k n) ++ ρ2) #|ids2| b2).
    { have [w [Ew HP]] := Forall2_nth_error_Some _ _ HPb Ef1.
      by move: Ew; rw Ef2 => -[Ew]; rw -Ew in HP. }
    (* the arities are positive: [decompose_vfun2] applies both to fresh variables *)
    have [w1 [w2 [Ha1 _]]] := HPv.1 _ _ _ _ _ _ erefl erefl.
    have Hmin : 0 < Nat.min #|ids1| #|ids2|.
    { move: (apply_nonnil _ _ _ Ha1).
      by case E: (Nat.min #|ids1| #|ids2|) => [|m] //= _; lia. }
    have /andP [_ Hcb1] := iclosed_fix_nth _ _ _ _ _ _ Hic1 E1; rw Hm1 in Hcb1.
    have /andP [_ Hcb2] := iclosed_fix_nth _ _ _ _ _ _ Hic2 E2; rw Hm2 in Hcb2.
    have [Hden1 Hok1] := fix_body_den_gen k n ρ1 σ1 ι1 _ _ _ _ Hρ1 Ho1
      (proj2 (closed_defs_nth _ _ _ _ Hc1 El1)) Hb1 Hcb1 Edc1 ltac:(lia).
    have Hc2' : closedL (#|ρ2| + n) (lf_body ld2) by rw -Hn2; exact: (proj2 (closed_defs_nth _ _ _ _ Hc2 El2)).
    have [Hden2 Hok2] := fix_body_den_gen k n ρ2 σ2 ι2 _ _ _ _ Hρ2 Ho2 Hc2' Hb2 Hcb2 Edc2 ltac:(lia).
    have H := HPv.2 0 (Ξ ,,, fix_context m1) _ _ _ _.
    rw !Nat.add_0_r in H.
    apply: (H _ _ _ _ _ (or_introl (conj erefl erefl)) (or_introl (conj erefl erefl)) Hok1 Hok2 Hok1 Hok2
              Hden1 Hden2 HR12).
    by rw length_app fix_context_length /m1 length_msub length_inst_mfix HΞ Hm1; lia. }
  (* the fixpoints: first the binder names of the left-hand block *)
  set m2' := rename_defs m1 m2.
  have Hop2' : is_open_term Ξ (tFix m2' i) by exact: open_rename_defs.
  apply: (conv_trans _ _ (tFix m2' i) _ HΞc Hop2'); last first.
  { exact: conv_rename_defs. }
  have [Hall] : ∥ All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
      Σ ;;; Ξ |- d.(dtype) =ηp d'.(dtype) &
      Σ ;;; Ξ ,,, fix_context m1 |- d.(dbody) =ηp d'.(dbody)]) m1 m2' ∥.
  { apply: All2_of_nth; first by rw length_rename_defs.
    move=> j x y' Ex Ey'.
    have [y Ey] : exists y, nth_error m2 j = Some y.
    { case E: (nth_error m2 j) => [y|]; first by exists y.
      by move/nth_error_None: E; have := nth_error_Some_length Ex; lia. }
    rw (nth_rename_defs _ _ _ _ _ Ex Ey) in Ey'; case: Ey' => <-.
    have [Ht] := Forall2_nth_error _ _ _ Htypes Ex Ey.
    have [Hb] := Forall2_nth_error _ _ _ Hbconv Ex Ey.
    have [dd1 [dd2 [ld1 [ld2 [E1 [E2 [El1 [El2 [Ex' [Ey' [[Hr1 _] [Hr2 _]]]]]]]]]]]] := parts _ _ _ Ex Ey.
    subst x y.
    constructor; split => //=.
    rw Hr1 Hr2.
    have := f_equal (fun l => nth_error l j) Hr; rw !nth_error_map El1 El2 /=.
    by case. }
  constructor; apply: convSpecηp_Fix => //.
Qed.

(** [cw_fix]: the fixpoints, then the arguments, below the fixpoint
    heads ([sc_fix]). *)
Lemma subst_inst_tFix σ ι mfix i : subst σ 0 (inst_term ι (tFix mfix i)) = tFix (msub σ (inst_mfix ι mfix)) i.
Proof. by case: ι. Qed.

Lemma subst_inst_tCoFix σ ι mfix i : subst σ 0 (inst_term ι (tCoFix mfix i)) = tCoFix (msub σ (inst_mfix ι mfix)) i.
Proof. by case: ι. Qed.

Lemma den_Vfix_inv k ρ defs i args t :
  den k (Vfix ρ defs i args) t ->
  exists σ ι mfix ts, ienv k ρ σ ι /\ iclosed ι #|σ| (tFix mfix i) /\ otr_defs Σ mfix defs /\
    Forall2 (den k) args ts /\ t = mkApps (tFix (msub σ (inst_mfix ι mfix)) i) ts.
Proof.
  rw /den /reindex /= => H.
  inversion H as [| | | | | ? σ mfix ? ? ? ts Hρ Hdf Hts | | | | ? u σ1 σ mfix ? ? ? ts Hρ Hs Hdf Hts Hcl E | | | | | |]; subst.
  - exists σ, None, mfix, ts; split; first exact/Forall2_den_reindex.
    by do 2 (split => //); split => //; exact/Forall2_den_reindex.
  - match goal with E : _ ++ [Vuinst _] = _, Hρ : Forall2 _ _ ?s1, Hs : isubst ?s1 _ |- _ =>
      exists σ, (Some u), mfix, ts; split; first exact: ienv_of_den (esym E) Hρ Hs end.
    by do 2 (split => //); split => //; exact/Forall2_den_reindex.
Qed.

Lemma den_Vcofix_inv k ρ defs i args t :
  den k (Vcofix ρ defs i args) t ->
  exists σ ι mfix ts, ienv k ρ σ ι /\ iclosed ι #|σ| (tCoFix mfix i) /\ otr_cofix_defs Σ mfix defs /\
    Forall2 (den k) args ts /\ t = mkApps (tCoFix (msub σ (inst_mfix ι mfix)) i) ts.
Proof.
  rw /den /reindex /= => H.
  inversion H as [| | | | | | ? σ mfix ? ? ? ts Hρ Hdf Hts | | | | | ? u σ1 σ mfix ? ? ? ts Hρ Hs Hdf Hts Hcl E | | | |]; subst.
  - exists σ, None, mfix, ts; split; first exact/Forall2_den_reindex.
    by do 2 (split => //); split => //; exact/Forall2_den_reindex.
  - match goal with E : _ ++ [Vuinst _] = _, Hρ : Forall2 _ _ ?s1, Hs : isubst ?s1 _ |- _ =>
      exists σ, (Some u), mfix, ts; split; first exact: ienv_of_den (esym E) Hρ Hs end.
    by do 2 (split => //); split => //; exact/Forall2_den_reindex.
Qed.

Lemma fix_app_sound k ρ1 defs1 i args1 ρ2 defs2 args2 Ξ t1 t2 :
  sound_fix k ρ1 defs1 ρ2 defs2 -> Forall2 (P_val Conv k) args1 args2 -> #|Ξ| = k ->
  ok k (Vfix ρ1 defs1 i args1) -> ok k (Vfix ρ2 defs2 i args2) ->
  den k (Vfix ρ1 defs1 i args1) t1 -> den k (Vfix ρ2 defs2 i args2) t2 ->
  R Ξ t1 t2 -> conv_sq Ξ t1 t2.
Proof.
  move=> Hsf HP HΞ; rw !ok_Vfix => /andP [/andP [Hoρ1 Hc1] Hoa1] /andP [/andP [Hoρ2 Hc2] Hoa2] Hd1 Hd2 HR12.
  have [σ1 [ι1 [mfix1 [ts1 [Hρ1 [Hcl1 [Hdf1 [Hts1 E1]]]]]]]] := den_Vfix_inv _ _ _ _ _ _ Hd1.
  have [σ2 [ι2 [mfix2 [ts2 [Hρ2 [Hcl2 [Hdf2 [Hts2 E2]]]]]]]] := den_Vfix_inv _ _ _ _ _ _ Hd2.
  subst t1 t2.
  have HR' : R Ξ (zip (tFix (msub σ1 (inst_mfix ι1 mfix1)) i) (map F_app ts1 ++ []))
                 (zip (tFix (msub σ2 (inst_mfix ι2 mfix2)) i) (map F_app ts2 ++ [])) by rw !app_nil_r !zip_apps.
  have Hfr := inv_fix _ _ HR _ _ _ _ _ _ _ _ _ HR'.
  have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR'.
  have [Ht Hc] := Hsf Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i HΞ Hρ1 Hρ2 Hcl1 Hcl2 Hdf1 Hdf2 Hoρ1 Hoρ2 Hc1 Hc2 HΞc
    (open_zip_inner _ _ _ Hs1) (open_zip_inner _ _ _ Hs2) Hfr.
  have Hsc : spine_conv Ξ (tFix (msub σ1 (inst_mfix ι1 mfix1)) i) (tFix (msub σ2 (inst_mfix ι2 mfix2)) i) by constructor.
  exact: (proj1 (args_sound Ξ _ args1 args2 ts1 ts2 _ _ [] [] HP HΞ Hts1 Hts2 Hoa1 Hoa2 Hsc Hc erefl HR')).
Qed.

(** The statement for [conv_cofix], as [sound_fix]: blocks of cofixpoints
    closed by environments that denote [σ1], [σ2] and compared as the VM
    may compare them have convertible types, and the cofixpoints [i] are
    convertible. *)
Definition sound_cofix_at (k : nat) (ρ1 : env) (defs1 : list (lambda * lambda)) (ρ2 : env) (defs2 : list (lambda * lambda))
    (Ξ : context) (σ1 σ2 : list term) (ι1 ι2 : option (list Level.t)) (mfix1 mfix2 : mfixpoint term) (i : nat)
    : Prop :=
  #|Ξ| = k ->
  ienv k ρ1 σ1 ι1 -> ienv k ρ2 σ2 ι2 ->
  iclosed ι1 #|σ1| (tCoFix mfix1 i) -> iclosed ι2 #|σ2| (tCoFix mfix2 i) ->
  otr_cofix_defs Σ mfix1 defs1 -> otr_cofix_defs Σ mfix2 defs2 ->
  forallb (ok k) ρ1 -> forallb (ok k) ρ2 ->
  closed_cofix_defs #|ρ1| defs1 -> closed_cofix_defs #|ρ2| defs2 ->
  is_closed_context Ξ ->
  is_open_term Ξ (tCoFix (msub σ1 (inst_mfix ι1 mfix1)) i) -> is_open_term Ξ (tCoFix (msub σ2 (inst_mfix ι2 mfix2)) i) ->
  fix_rel Σ R Ξ (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2)) ->
  (Forall2 (fun d1 d2 => conv_sq Ξ (dtype d1) (dtype d2)) (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2)) ->
   Forall2 (fun d1 d2 => prod_ind (dtype d1) -> prod_ind (dtype d2) ->
              prod_arity (dtype d1) = prod_arity (dtype d2)) (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2))) ->
  (#|msub σ1 (inst_mfix ι1 mfix1)| = #|msub σ2 (inst_mfix ι2 mfix2)| ->
   Forall2 (fun d1 d2 => conv_sq Ξ (dtype d1) (dtype d2)) (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2)) ->
   cofix_eta_rel R Ξ (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2))) ->
  Forall2 (fun d1 d2 => conv_sq Ξ (dtype d1) (dtype d2)) (msub σ1 (inst_mfix ι1 mfix1)) (msub σ2 (inst_mfix ι2 mfix2)) /\
  conv_sq Ξ (tCoFix (msub σ1 (inst_mfix ι1 mfix1)) i) (tCoFix (msub σ2 (inst_mfix ι2 mfix2)) i).

Definition sound_cofix (k : nat) (ρ1 : env) (defs1 : list (lambda * lambda)) (ρ2 : env) (defs2 : list (lambda * lambda)) : Prop :=
  forall Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i, sound_cofix_at k ρ1 defs1 ρ2 defs2 Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i.

(** The body of a cofixpoint of a block, as [mk_cofix_body] gives it
    ([cofix_body_val]: a closure for a body with parameters,
    [fix_body_den]; its value for a body without, [eval_under]), denotes a
    reduct of the body of the substituted cofixpoint, in the context of
    the cofixpoints of the block. *)
Lemma cofix_body_den_gen Ξ' k n ρ σ ι t d vb :
  #|Ξ'| = k + n -> ienv k ρ σ ι -> forallb (ok k) ρ -> closedL (#|ρ| + n) d.2 ->
  otr Σ t d.2 -> iclosed ι (n + #|σ|) t ->
  cofix_body_val (ccode Σ) (List.rev (fresh k n) ++ ρ) d vb ->
  wt_in Ξ' (subst σ n (inst_term ι t)) ->
  exists c, ∥ redp Σ Ξ' (subst σ n (inst_term ι t)) c ∥ /\ den (k + n) vb c /\ ok (k + n) vb.
Proof.
  move=> HΞ Hρ Hoρ Hcl Ht Hic Hv Hwt.
  inversion Hv as [ty bd ids b Hdec Hne|ty bd b v Hdec He]; subst; rw /= in Hcl Ht.
  - have Hm : 0 < #|ids| by case: (ids) Hne => //= *; lia.
    have [Hden Hok] := fix_body_den_gen k n ρ σ ι _ _ _ _ Hρ Hoρ Hcl Ht Hic Hdec Hm.
    by exists (subst σ n (inst_term ι t)); split; first by constructor; apply: redp_refl.
  - have Hb := otr_decompose_inv Σ _ _ _ _ Ht Hdec; rw /= lift0_p in Hb.
    have Hcb := closedL_decompose _ _ _ _ Hcl Hdec; rw /= Nat.add_0_r Nat.add_comm in Hcb.
    exact: (eval_under _ _ _ _ _ ι _ _ _ HΞ Hρ Hoρ Hcb Hb Hic He Hwt).
Qed.

Lemma cofix_body_den Ξ' k n ρ σ t d vb :
  #|Ξ'| = k + n -> Forall2 (den k) ρ σ -> forallb (ok k) ρ -> closedL (#|ρ| + n) d.2 ->
  otr Σ t d.2 -> cofix_body_val (ccode Σ) (List.rev (fresh k n) ++ ρ) d vb ->
  wt_in Ξ' (subst σ n t) ->
  exists c, ∥ redp Σ Ξ' (subst σ n t) c ∥ /\ den (k + n) vb c /\ ok (k + n) vb.
Proof.
  move=> HΞ Hρ Hoρ Hcl Ht.
  exact: (cofix_body_den_gen Ξ' k n ρ σ None t d vb HΞ Hρ Hoρ Hcl Ht erefl).
Qed.

(** Changing the binder annotations of a block of cofixpoints
    ([relevance_CoFix]). *)
Lemma conv_rename_cofix_defs (Ξ : context) m1 m2 i :
  #|m1| = #|m2| -> conv_sq Ξ (tCoFix (rename_defs m1 m2) i) (tCoFix m2 i).
Proof.
  move=> H; constructor; apply: convηp_eta; apply: convη_sym; apply: convη_rel.
  apply: relevance_CoFix.
  by elim: m1 m2 H => [|d1 m1 IH] [|d2 m2] //= [/IH H]; constructor.
Qed.

(** ** Eta on a cofixpoint that has all its arguments ([cw_eta_cofix])

    Typing excludes the pair: a cofixpoint of the fragment is applied to
    at most as many arguments as its type has products, and its body
    abstracts at least as many ([Otr.cofix_body_code]), so a cofixpoint
    with all the arguments of its body applied to one more is ill typed;
    [inv_eta] and [inv_wt] would make it well typed. *)

Lemma cofix_spine_type Γ mfix i d ts T :
  nth_error mfix i = Some d -> Σ ;;; Γ |-x mkApps (tCoFix mfix i) ts : T ->
  typing_spine_x Σ Γ (dtype d) ts T.
Proof.
move=> Hn Ht.
have [A [HF hsp]] := rmb_inversion_mkApps MB Σ (wfΣ := wfΣ) _ _ _ _ HPT Ht.
have [decl [Hg Hn' Hty Hbo Hwf Hc]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HF.
move: Hn'; rw Hn => -[E]; subst decl.
have HF' : Σ ;;; Γ |-x tCoFix mfix i : dtype d.
{ apply: (@typeg_CoFix _ cumulx) => //; exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT HF). }
exact: (rmb_typing_spine_strengthen MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT hsp (rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT HF') Hc).
Qed.

Lemma cofix_args_le Γ mfix i d ts T :
  nth_error mfix i = Some d -> prod_ind (dtype d) ->
  Σ ;;; Γ |-x mkApps (tCoFix mfix i) ts : T -> #|ts| <= prod_arity (dtype d).
Proof.
move=> Hn Hp Ht; have hsp := cofix_spine_type _ _ _ _ _ _ Hn Ht.
have [Δ [ind0 [u0 [args0 [E Hca]]]]] := prod_ind_split _ Hp.
case: (le_lt_dec #|ts| (prod_arity (dtype d))) => // Hgt.
move: hsp; rw E => hsp.
have [sub [na [A [B Hc]]]] := Canonical.typing_spine_over_prod Σ wfΣ (prim_env HPT) _ _ _ _ _ hsp ltac:(lia).
by move: Hc; rw subst_mkApps /= => /(rmb_ind_prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ HPT).
Qed.

(** A cofixpoint value applied to [ts] in a well-typed application: its
    body abstracts at least as many arguments as the value and [ts]
    have. *)
Lemma cofix_den_app_le Γ ρ defs i args t ts :
  denote Σ (Vcofix ρ defs i args) t -> welltyped_x Σ Γ (mkApps t ts) ->
  exists ty bd, nth_error defs i = Some (ty, bd) /\
    #|args| + #|ts| <= #|(decompose_Llam bd).1|.
Proof.
have Hia (U : Instance.t) x : is_ind_app (subst_instance U x) = is_ind_app x.
  by elim: x => //= f IHf.
have Hpi (U : Instance.t) x : prod_ind (subst_instance U x) = prod_ind x.
  by elim: x => //= *; rw ?Hia.
have Hpa (U : Instance.t) x : prod_arity (subst_instance U x) = prod_arity x.
  by elim: x => //= *; congr S.
move=> Hden.
inversion Hden as [| | | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs| | | |
                   ? u σ1 σ0 mfix ? ? ? ts0 Hρ Hs Hdefs Hargs Hcl| | | | |]; subst.
all: rw -mkApps_app; try change (subst_instance _ (tCoFix mfix i)) with (tCoFix (inst_mfix (Some u) mfix) i).
all: rw subst_tCoFix => -[T HT].
all: have [[Th HTh] _] := welltyped_mkApps_inv Σ wfΣ Γ HPT _ _ (iswelltyped_x HT).
all: have [decl [_ Hn _ _ _ _]] := rmb_inversion_CoFix MB Σ (wfΣ := wfΣ) _ _ _ _ HPT HTh.
all: move: Hn; rw /msub ?/inst_mfix nth_error_map ?nth_error_map; case Hdd: (nth_error mfix i) => [dd|] //= _.
- have [[ty bd] [Hnd [_ [Hbd /andP [Hpi0 _]]]]] := Forall2_nth_error_Some _ _ Hdefs Hdd.
  have [ns [x [/= Ebd [Hns _]]]] := Hbd.
  exists ty, bd; split => //.
  have Hn' : nth_error (msub σ0 mfix) i = Some (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0)) dd).
    by rw /msub nth_error_map Hdd.
  have := cofix_args_le _ _ _ _ _ _ Hn' (prod_ind_subst σ0 _ Hpi0) HT.
  have Hns' : #|ns| <= #|(decompose_Llam bd).1|.
  { rw Ebd; move: Ebd Hns => _ _; case: ns => [|a ns] /=; first lia.
    by case: x => * /=; rw ?length_app /=; lia. }
  by rw /= prod_arity_subst // -Hns length_app -(Forall2_length Hargs); lia.
- match goal with Hd : otr_cofix_defs _ _ defs, Ha : Forall2 _ args _ |- _ =>
    rename Hd into Hdefs; rename Ha into Hargs end.
  have [[ty bd] [Hnd [_ [Hbd /andP [Hpi0 _]]]]] := Forall2_nth_error_Some _ _ Hdefs Hdd.
  have [ns [x [/= Ebd [Hns _]]]] := Hbd.
  exists ty, bd; split => //.
  set U := Instance.of_level_instance u.
  set m := inst_mfix (Some u) mfix.
  set dd' := map_def (subst_instance U) (subst_instance U) dd.
  have Hn' : nth_error (msub σ m) i = Some (map_def (subst σ 0) (subst σ (#|m| + 0)) dd').
    by rw /msub /m /= !nth_error_map Hdd.
  have Hpi1 : prod_ind (dtype dd') by rw /= Hpi.
  have := cofix_args_le _ _ _ _ _ _ Hn' (prod_ind_subst σ _ Hpi1) HT.
  have Hns' : #|ns| <= #|(decompose_Llam bd).1|.
  { rw Ebd; move: Ebd Hns => _ _; case: ns => [|a ns] /=; first lia.
    by case: x => * /=; rw ?length_app /=; lia. }
  by rw /= prod_arity_subst // Hpa -Hns length_app -(Forall2_length Hargs); lia.
Qed.

(** A cofixpoint that has all its arguments, applied to one more, is ill
    typed. *)
Lemma cofix_sat_app_wt k v t Ξ' :
  cofix_sat v -> ok k v -> den k v t -> wt_in Ξ' (tApp (lift0 1 t) (tRel 0)) -> False.
Proof.
move=> [ρ [defs [i [args [-> Hsat]]]]] /andP [Hc Hl] Hd [Γ' [_ Hwt]].
have := den_lift Σ k 1 _ _ Hd Hc Hl; rw /den /reindex /= => Hd'.
have [ty [bd [Hn Hle]]] := cofix_den_app_le Γ' _ _ _ _ _ [tRel 0] Hd' Hwt.
by have := Hsat _ _ Hn; move: Hle; rw length_map /=; lia.
Qed.

(** [cw_eta_cofix] is sound: no comparable pair is denoted by such values. *)
Lemma eta_cofix_sound k v1 v2 :
  xorb (is_clos v1) (is_clos v2) -> cofix_sat v1 \/ cofix_sat v2 -> P_val Conv k v1 v2.
Proof.
  move=> Hx Hs; split.
    by move=> ρ1 n1 b1 ρ2 n2 b2 E1 E2; subst.
  move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2 Ho1 Ho2 Ho1' Ho2' Hd1 Hd2 HR12.
  have Ej : j = 0.
  { move: Hx; case C1: (is_clos v1) => /= Hx.
    - by case/peel_nonclos: Hp2.
    - by case/peel_nonclos: Hp1 => //; rw C1. }
  subst j.
  have E1 : v1' = v1 by case: Hp1 => [[_ ->]|[? [? [? [_ [H _]]]]]] //; lia.
  have E2 : v2' = v2 by case: Hp2 => [[_ ->]|[? [? [? [_ [H _]]]]]] //; lia.
  subst v1' v2'; rw Nat.add_0_r in HΞ Hd1 Hd2.
  have Hcl : clos_term Σ t1 \/ clos_term Σ t2.
  { move: Hx; case C1: (is_clos v1) => /= Hx.
    + by left; exact: den_is_clos Hd1 C1.
    + by right; apply: (den_is_clos _ v2) Hd2 _; move: Hx; case: (is_clos v2). }
  have [na [A HR']] := inv_eta _ _ HR _ _ _ HR12 Hcl.
  have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR'.
  case: Hs => Hs.
  - case: (cofix_sat_app_wt k v1 t1 _ Hs Ho1 Hd1 Hw1).
  - case: (cofix_sat_app_wt k v2 t2 _ Hs Ho2 Hd2 Hw2).
Qed.

(** The expansion of the body of a cofixpoint of the fragment commutes
    with the substitution of the block. *)
Lemma eta_prod_subst σ n T b : prod_ind T ->
  subst σ n (eta_prod (lift0 n T) b) = eta_prod (lift0 n (subst σ 0 T)) (subst σ n b).
Proof.
  move=> Hp; rw !PCUICSigmaCalculus.subst_inst eta_prod_inst; first by rw prod_ind_lift.
  rw liftn_inst; f_equal; apply: PCUICSigmaCalculus.inst_ext => i.
  exact: (PCUICSigmaCalculus.Upn_ext n _ _ (fun j => esym (PCUICSigmaCalculus.Upn_0 _ j)) i).
Qed.

(** [ccofix]: the types as in [fix_sound]; the bodies by [cofix_body_val]
    ([cofix_body_den]), which are those of the eta-expansions of the
    bodies along their types ([cofix_body_code_eta]; comparable by
    [inv_cofix], and eta-convertible with the bodies, [eta_prod_conv]);
    the [rarg]s are the numbers of products of the types
    ([Translate.cofix_rarg_ok]), equal for convertible types
    ([inv_cofix]); then [convSpecη_CoFix]. *)
Lemma cofix_sound k ρ1 defs1 ρ2 defs2 vts1 vts2 vbs1 vbs2 :
  #|defs1| = #|defs2| ->
  Forall2 (fun d vt => eval ρ1 d.1 vt) defs1 vts1 ->
  Forall2 (fun d vt => eval ρ2 d.1 vt) defs2 vts2 ->
  Forall2 (P_val Conv k) vts1 vts2 ->
  Forall2 (cofix_body_val (ccode Σ) (List.rev (fresh k #|defs1|) ++ ρ1)) defs1 vbs1 ->
  Forall2 (cofix_body_val (ccode Σ) (List.rev (fresh k #|defs2|) ++ ρ2)) defs2 vbs2 ->
  Forall2 (P_val Conv (k + #|defs1|)) vbs1 vbs2 ->
  sound_cofix k ρ1 defs1 ρ2 defs2.
Proof.
  move=> Hl Ht1 Ht2 HPt Hb1 Hb2 HPb Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i.
  move=> HΞ Hρ1 Hρ2 Hic1 Hic2 Hd1 Hd2 Ho1 Ho2 Hc1 Hc2 HΞc Hop1 Hop2 Hfr Har Heta.
  set n := #|defs1|.
  have Hn2 : #|defs2| = n by rw -Hl.
  have Hm1 : #|mfix1| = n := Forall2_length Hd1.
  have Hm2 : #|mfix2| = n by rw (Forall2_length Hd2).
  set m1 := msub σ1 (inst_mfix ι1 mfix1); set m2 := msub σ2 (inst_mfix ι2 mfix2).
  have Hlm : #|m1| = #|m2| by rw /m1 /m2 !length_msub !length_inst_mfix Hm1 Hm2.
  have [HRt Hbod] := Hfr Hlm.
  (* the j-th parts of both sides *)
  have parts : forall j x y, nth_error m1 j = Some x -> nth_error m2 j = Some y ->
      exists dd1 dd2 ld1 ld2, nth_error mfix1 j = Some dd1 /\ nth_error mfix2 j = Some dd2 /\
        nth_error defs1 j = Some ld1 /\ nth_error defs2 j = Some ld2 /\
        x = {| dname := dname dd1; dtype := subst σ1 0 (inst_term ι1 (dtype dd1));
               dbody := subst σ1 n (inst_term ι1 (dbody dd1)); rarg := rarg dd1 |} /\
        y = {| dname := dname dd2; dtype := subst σ2 0 (inst_term ι2 (dtype dd2));
               dbody := subst σ2 n (inst_term ι2 (dbody dd2)); rarg := rarg dd2 |} /\
        (otr Σ (dtype dd1) ld1.1 /\ cofix_body_code (otr Σ) dd1 ld1.2 /\ cofix_rarg_ok dd1) /\
        (otr Σ (dtype dd2) ld2.1 /\ cofix_body_code (otr Σ) dd2 ld2.2 /\ cofix_rarg_ok dd2).
  { move=> j x y; rw /m1 /m2 /msub !nth_error_map !length_inst_mfix Hm1 Hm2 !Nat.add_0_r.
    case E1': (nth_error (inst_mfix ι1 mfix1) j) => [dd1'|] //= [<-].
    case E2': (nth_error (inst_mfix ι2 mfix2) j) => [dd2'|] //= [<-].
    have [dd1 [E1 ->]] := nth_error_inst_mfix_inv _ _ _ _ E1'.
    have [dd2 [E2 ->]] := nth_error_inst_mfix_inv _ _ _ _ E2'.
    have [ld1 [El1 H1]] := Forall2_nth_error_Some _ _ Hd1 E1.
    have [ld2 [El2 H2]] := Forall2_nth_error_Some _ _ Hd2 E2.
    by exists dd1, dd2, ld1, ld2. }
  (* the types *)
  have Htypes : Forall2 (fun d1 d2 => conv_sq Ξ (dtype d1) (dtype d2)) m1 m2.
  { apply: (Forall2_nth_impl _ _ _ _ HRt) => j x y Ex Ey HR12.
    have [dd1 [dd2 [ld1 [ld2 [E1 [E2 [El1 [El2 [Ex' [Ey' [[Hty1 _] [Hty2 _]]]]]]]]]]]] :=
      parts _ _ _ Ex Ey.
    subst x y; rw /= in HR12 *.
    have [vt1 [Ev1 Hev1]] := Forall2_nth_error_Some _ _ Ht1 El1.
    have [vt2 [Ev2 Hev2]] := Forall2_nth_error_Some _ _ Ht2 El2.
    have [vt2' [Ev2' [_ HPv]]] := Forall2_nth_error_Some _ _ HPt Ev1.
    rw Ev2 in Ev2'; case: Ev2' => ?; subst vt2'.
    have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
    have [_ [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
    have /andP [Hct1 _] := iclosed_cofix_nth _ _ _ _ _ _ Hic1 E1.
    have /andP [Hct2 _] := iclosed_cofix_nth _ _ _ _ _ _ Hic2 E2.
    have [t1' [Hr1 [Hdt1 Hot1]]] := eval_den_inst Ξ k ρ1 _ _ _ σ1 ι1 Hev1 Hty1 Hρ1 Ho1
      (proj1 (closed_cofix_defs_nth _ _ _ _ Hc1 El1)) Hct1 Hw1.
    have [t2' [Hr2 [Hdt2 Hot2]]] := eval_den_inst Ξ k ρ2 _ _ _ σ2 ι2 Hev2 Hty2 Hρ2 Ho2
      (proj1 (closed_cofix_defs_nth _ _ _ _ Hc2 El2)) Hct2 Hw2.
    have HR' := inv_red _ _ HR _ _ _ _ _ HR12 Hr1 Hr2.
    apply: (conv_red_both _ _ _ _ _ HΞc Hs1 Hs2 Hr1 Hr2).
    apply: (HPv 0 Ξ vt1 vt2) => //; rw ?Nat.add_0_r //; by left. }
  split => //.
  have Hbods := Hbod Htypes.
  (* the bodies, under the cofixpoints of the left-hand block: the VM
     compares the codes of their eta-expansions *)
  have Hetas := Heta Hlm Htypes.
  have Hbconv : Forall2 (fun d1 d2 => conv_sq (Ξ ,,, fix_context m1) (dbody d1) (dbody d2)) m1 m2.
  { have Hboth : Forall2 (fun d1 d2 =>
        R (Ξ ,,, fix_context m1) (dbody d1) (dbody d2) /\
        R (Ξ ,,, fix_context m1) (eta_prod (lift0 #|m1| (dtype d1)) (dbody d1))
          (eta_prod (lift0 #|m2| (dtype d2)) (dbody d2))) m1 m2.
    { apply: Forall2_of_nth => // j x y Ex Ey; split.
      - exact: Forall2_nth_error _ _ _ Hbods Ex Ey.
      - exact: Forall2_nth_error _ _ _ Hetas Ex Ey. }
    apply: (Forall2_nth_impl _ _ _ _ Hboth) => j x y Ex Ey [HRb HR12].
    have [dd1 [dd2 [ld1 [ld2 [E1 [E2 [El1 [El2 [Ex' [Ey' [[_ [Hbd1 Hk1]] [_ [Hbd2 Hk2]]]]]]]]]]]]] :=
      parts _ _ _ Ex Ey.
    move: (Hk1) (Hk2) => /andP [Hp1 _] /andP [Hp2 _].
    have Hp1' : prod_ind (inst_term ι1 (dtype dd1)) by rw prod_ind_inst_term.
    have Hp2' : prod_ind (inst_term ι2 (dtype dd2)) by rw prod_ind_inst_term.
    have [HΞ'c [Hsb1 Hsb2]] := inv_scope _ _ HR _ _ _ HRb.
    subst x y; rw /= in HR12 Hsb1 Hsb2 *.
    rw /m1 /m2 !length_msub !length_inst_mfix Hm1 Hm2 -!eta_prod_subst // -!inst_term_lift
      -!inst_term_eta_prod in HR12.
    have Hot1 : otr Σ (eta_prod (lift0 n (dtype dd1)) (dbody dd1)) ld1.2.
      by apply: cofix_body_code_eta Hbd1; rw prod_arity_lift.
    have Hot2 : otr Σ (eta_prod (lift0 n (dtype dd2)) (dbody dd2)) ld2.2.
      by apply: cofix_body_code_eta Hbd2; rw prod_arity_lift.
    have [vb1 [Ev1 Hcb1]] := Forall2_nth_error_Some _ _ Hb1 El1.
    have [vb2 [Ev2 Hcb2]] := Forall2_nth_error_Some _ _ Hb2 El2.
    have [vb2' [Ev2' HPv]] := Forall2_nth_error_Some _ _ HPb Ev1.
    rw Ev2 in Ev2'; case: Ev2' => ?; subst vb2'.
    rw -/n in Hcb1 HPv; rw Hn2 in Hcb2.
    have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
    have [_ [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
    have HΞ' : #|Ξ ,,, fix_context m1| = k + n.
      by rw length_app fix_context_length /m1 length_msub length_inst_mfix HΞ Hm1; lia.
    have Hcl1 : closedL (#|ρ1| + n) ld1.2 := proj2 (closed_cofix_defs_nth _ _ _ _ Hc1 El1).
    have Hcl2 : closedL (#|ρ2| + n) ld2.2.
      by rw -Hn2; exact: (proj2 (closed_cofix_defs_nth _ _ _ _ Hc2 El2)).
    have Hic1' : iclosed ι1 (n + #|σ1|) (eta_prod (lift0 n (dtype dd1)) (dbody dd1)).
      have := iclosed_cofix_nth _ _ _ _ _ _ Hic1 E1; rw Hm1.
      case: (ι1) => //= _ /andP [HcT HcB]; apply: closedn_eta_prod => //.
      by rw Nat.add_comm; exact: PCUICClosed.closedn_lift.
    have Hic2' : iclosed ι2 (n + #|σ2|) (eta_prod (lift0 n (dtype dd2)) (dbody dd2)).
      have := iclosed_cofix_nth _ _ _ _ _ _ Hic2 E2; rw Hm2.
      case: (ι2) => //= _ /andP [HcT HcB]; apply: closedn_eta_prod => //.
      by rw Nat.add_comm; exact: PCUICClosed.closedn_lift.
    have [c1 [Hr1 [Hdn1 Hok1]]] := cofix_body_den_gen _ k n ρ1 σ1 ι1 _ _ _ HΞ' Hρ1 Ho1 Hcl1 Hot1 Hic1' Hcb1 Hw1.
    have [c2 [Hr2 [Hdn2 Hok2]]] := cofix_body_den_gen _ k n ρ2 σ2 ι2 _ _ _ HΞ' Hρ2 Ho2 Hcl2 Hot2 Hic2' Hcb2 Hw2.
    have HR' := inv_red _ _ HR _ _ _ _ _ HR12 Hr1 Hr2.
    have Hce : conv_sq (Ξ ,,, fix_context m1)
        (subst σ1 n (inst_term ι1 (eta_prod (lift0 n (dtype dd1)) (dbody dd1))))
        (subst σ2 n (inst_term ι2 (eta_prod (lift0 n (dtype dd2)) (dbody dd2)))).
    { apply: (conv_red_both _ _ _ _ _ HΞ'c Hs1 Hs2 Hr1 Hr2).
      have H := HPv.2 0 (Ξ ,,, fix_context m1) vb1 vb2 c1 c2.
      rw !Nat.add_0_r in H.
      exact: (H HΞ' (or_introl (conj erefl erefl)) (or_introl (conj erefl erefl))
                Hok1 Hok2 Hok1 Hok2 Hdn1 Hdn2 HR'). }
    (* back to the bodies, by eta *)
    move: Hce Hs1 Hs2; rw !inst_term_eta_prod !inst_term_lift !eta_prod_subst // => Hce Hs1 Hs2.
    apply: (conv_trans _ _ _ _ HΞ'c Hs1).
      by apply: conv_sym; apply: eta_prod_conv.
    apply: (conv_trans _ _ _ _ HΞ'c Hs2) => //.
    exact: eta_prod_conv. }
  (* the cofixpoints: first the binder names of the left-hand block *)
  set m2' := rename_defs m1 m2.
  have Hop2' : is_open_term Ξ (tCoFix m2' i) by exact: (open_rename_defs Ξ m1 m2 i Hlm Hop2).
  apply: (conv_trans _ _ (tCoFix m2' i) _ HΞc Hop2'); last first.
  { exact: conv_rename_cofix_defs. }
  have Hars := Har Htypes.
  have [Hall] : ∥ All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
      Σ ;;; Ξ |- d.(dtype) =ηp d'.(dtype) &
      Σ ;;; Ξ ,,, fix_context m1 |- d.(dbody) =ηp d'.(dbody)]) m1 m2' ∥.
  { apply: All2_of_nth; first by rw length_rename_defs.
    move=> j x y' Ex Ey'.
    have [y Ey] : exists y, nth_error m2 j = Some y.
    { case E: (nth_error m2 j) => [y|]; first by exists y.
      by move/nth_error_None: E; have := nth_error_Some_length Ex; lia. }
    rw (nth_rename_defs _ _ _ _ _ Ex Ey) in Ey'; case: Ey' => <-.
    have [Ht] := Forall2_nth_error _ _ _ Htypes Ex Ey.
    have [Hb] := Forall2_nth_error _ _ _ Hbconv Ex Ey.
    have Ha := Forall2_nth_error _ _ _ Hars Ex Ey.
    have [dd1 [dd2 [ld1 [ld2 [E1 [E2 [El1 [El2 [Ex' [Ey' [[_ [_ Hk1]] [_ [_ Hk2]]]]]]]]]]]]] :=
      parts _ _ _ Ex Ey.
    subst x y.
    constructor; split => //=.
    move: Hk1 Hk2 Ha => /andP [Hp1 /Nat.eqb_spec ->] /andP [Hp2 /Nat.eqb_spec ->] /=.
    rw !prod_arity_subst ?prod_ind_inst_term // !prod_arity_inst_term => Ha.
    by symmetry; apply: Ha; apply: prod_ind_subst; rw prod_ind_inst_term. }
  constructor; apply: convSpecηp_CoFix => //.
Qed.

(** [cw_cofix]: the cofixpoints, then the arguments, below the cofixpoint
    heads ([sc_cofix]). *)
Lemma cofix_app_sound k ρ1 defs1 i args1 ρ2 defs2 args2 Ξ t1 t2 :
  sound_cofix k ρ1 defs1 ρ2 defs2 -> Forall2 (P_val Conv k) args1 args2 -> #|Ξ| = k ->
  ok k (Vcofix ρ1 defs1 i args1) -> ok k (Vcofix ρ2 defs2 i args2) ->
  den k (Vcofix ρ1 defs1 i args1) t1 -> den k (Vcofix ρ2 defs2 i args2) t2 ->
  R Ξ t1 t2 -> conv_sq Ξ t1 t2.
Proof.
  move=> Hsf HP HΞ; rw !ok_Vcofix => /andP [/andP [Hoρ1 Hc1] Hoa1] /andP [/andP [Hoρ2 Hc2] Hoa2] Hd1 Hd2 HR12.
  have [σ1 [ι1 [mfix1 [ts1 [Hρ1 [Hcl1 [Hdf1 [Hts1 E1]]]]]]]] := den_Vcofix_inv _ _ _ _ _ _ Hd1.
  have [σ2 [ι2 [mfix2 [ts2 [Hρ2 [Hcl2 [Hdf2 [Hts2 E2]]]]]]]] := den_Vcofix_inv _ _ _ _ _ _ Hd2.
  subst t1 t2.
  have [Hfr [Har Heta]] := inv_cofix _ _ HR _ _ _ _ _ _ _ HR12.
  have HR' : R Ξ (zip (tCoFix (msub σ1 (inst_mfix ι1 mfix1)) i) (map F_app ts1 ++ []))
                 (zip (tCoFix (msub σ2 (inst_mfix ι2 mfix2)) i) (map F_app ts2 ++ [])) by rw !app_nil_r !zip_apps.
  have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR'.
  have [Ht Hc] := Hsf Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i HΞ Hρ1 Hρ2 Hcl1 Hcl2 Hdf1 Hdf2 Hoρ1 Hoρ2 Hc1 Hc2 HΞc
    (open_zip_inner _ _ _ Hs1) (open_zip_inner _ _ _ Hs2) Hfr Har Heta.
  have Hsc : spine_conv Ξ (tCoFix (msub σ1 (inst_mfix ι1 mfix1)) i) (tCoFix (msub σ2 (inst_mfix ι2 mfix2)) i) by constructor.
  exact: (proj1 (args_sound Ξ _ args1 args2 ts1 ts2 _ _ [] [] HP HΞ Hts1 Hts2 Hoa1 Hoa2 Hsc Hc erefl HR')).
Qed.

(** [cs_fix]: a fixpoint stuck on the recursive argument [c]: the
    fixpoints, then the arguments before [c], then [c] ([zip_fix]). *)
Lemma stack_fix_sound k ρ1 defs1 i args1 stk1 ρ2 defs2 args2 stk2 :
  sound_fix k ρ1 defs1 ρ2 defs2 -> Forall2 (P_val Conv k) args1 args2 ->
  conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2 ->
  sound_stack k (Zfix ρ1 defs1 i args1 :: stk1) (Zfix ρ2 defs2 i args2 :: stk2).
Proof.
  move=> Hsf HP Hcs IH Ξ c1 c2 st1 st2 o1 o2 HΞ H1 H2 Ho1 Ho2 Hrg Hc Ho HR12.
  inversion H1 as [| | |? σ1 ι1 mfix1 ? ? d1 ? ts1 ? st1' Hρ1 Hdf1 Hts1 Hi1 Hl1 Hcl1 Hst1|]; subst.
  inversion H2 as [| | |? σ2 ι2 mfix2 ? ? d2 ? ts2 ? st2' Hρ2 Hdf2 Hts2 Hi2 Hl2 Hcl2 Hst2|]; subst.
  move: Ho1 Ho2; rw /= !ok_Vfix => /andP [/andP [/andP [Hoρ1 Hc1] Hoa1] Hos1]
                                  /andP [/andP [/andP [Hoρ2 Hc2] Hoa2] Hos2].
  have Hl := conv_stack_len _ _ _ _ _ Hcs Hst1 Hst2.
  rw -!app_comm_cons !subst_inst_tFix !zip_fix in HR12.
  rw !subst_inst_tFix.
  set F1 := tFix (msub σ1 (inst_mfix ι1 mfix1)) i in HR12 *; set F2 := tFix (msub σ2 (inst_mfix ι2 mfix2)) i in HR12 *.
  have Hfr := inv_fix _ _ HR _ _ _ _ _ _ _ _ _ HR12.
  have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
  rw zip_app in Hs1; rw zip_app in Hs2.
  have HoF1 := open_zip_inner _ _ _ (open_zip_inner _ _ _ Hs1).
  have HoF2 := open_zip_inner _ _ _ (open_zip_inner _ _ _ Hs2).
  have [Ht Hcf] := Hsf Ξ σ1 σ2 ι1 ι2 mfix1 mfix2 i erefl Hρ1 Hρ2 Hcl1 Hcl2 Hdf1 Hdf2 Hoρ1 Hoρ2 Hc1 Hc2 HΞc HoF1 HoF2 Hfr.
  have Hsc : spine_conv Ξ F1 F2 by constructor.
  have [Happ Hsp] := args_sound Ξ _ args1 args2 ts1 ts2 F1 F2 (F_app c1 :: st1' ++ o1)
    (F_app c2 :: st2' ++ o2) HP erefl Hts1 Hts2 Hoa1 Hoa2 Hsc Hcf ltac:(by rw /= !length_app Hl Ho) HR12.
  (* the recursive argument *)
  move: Hs1 Hs2; rw /= !zip_apps => Hs1 Hs2.
  have Ho1' := open_zip_inner _ _ _ Hs1.
  have Ho2' := open_zip_inner _ _ _ Hs2.
  have Hc' : conv_sq Ξ (tApp (mkApps F1 ts1) c1) (tApp (mkApps F2 ts2) c2).
  { case: Happ => Happ; case: Hc => Hc.
    by constructor; apply: (convSpecηp_App Σ _ _ _ _ _ HΞc Ho1' Ho2' Happ Hc). }
  rw !mkApps_app /=.
  apply: (IH Ξ _ _ st1' st2' o1 o2) => //; first by constructor.
  have E : forall F ts c st, zip F (map F_app ts ++ F_app c :: st) = zip (tApp (mkApps F ts) c) st.
    by move=> *; rw zip_app zip_apps.
  by rw -!E.
Qed.

(** ** Soundness of the conversion test *)

Lemma ok_arr k es d : ok k (Varr es d) = forallb (ok k) es && ok k d.
Proof.
  rw /ok /= ok_split.
  by case: (forallb codeok es); case: (codeok d); case: (forallb (levels_lt k) es); case: (levels_lt k d).
Qed.

Lemma open_arr_lit P u ty d l :
  on_free_vars P (arr_lit u ty d l) = on_free_vars P ty && on_free_vars P d && forallb (on_free_vars P) l.
Proof.
  rw /arr_lit /= /Classes.apply_noConfusion /=.
  by case: (forallb _ l); case: (on_free_vars P d); case: (on_free_vars P ty).
Qed.

(** Congruence of [=ηp] on array literals. *)
Lemma convSpecηp_arr Γ u1 ty1 d1 l1 u2 ty2 d2 l2 :
  is_closed_context Γ -> is_open_term Γ (arr_lit u1 ty1 d1 l1) -> is_open_term Γ (arr_lit u2 ty2 d2 l2) ->
  compare_universe Σ Conv u1 u2 -> Σ ;;; Γ |- ty1 =ηp ty2 -> Σ ;;; Γ |- d1 =ηp d2 ->
  All2 (convSpecηp Σ Γ) l1 l2 ->
  Σ ;;; Γ |- arr_lit u1 ty1 d1 l1 =ηp arr_lit u2 ty2 d2 l2.
Proof.
  move=> hΓ o1 o2 hu hty hd hl.
  have op u ty d l : is_open_term Γ (arr_lit u ty d l) =
      is_open_term Γ ty && is_open_term Γ d && forallb (is_open_term Γ) l by exact: open_arr_lit.
  move: o1 o2; rw !op => /andP[/andP[ot1 od1] ol1] /andP[/andP[ot2 od2] ol2].
  apply: (convηp_trans _ _ _ (arr_lit u2 ty1 d1 l1) _ hΓ); first by rw op ot1 od1 ol1.
  { apply: convηp_eta; apply: convη_spec; apply: cumul_Prim; constructor => //=; try exact: cumul_Refl.
    apply: All2_refl => ?; exact: cumul_Refl. }
  apply: (convηp_trans _ _ _ (arr_lit u2 ty2 d1 l1) _ hΓ); first by rw op ot2 od1 ol1.
  { exact: (convSpecηp_fill Σ Γ (PrimArray_ty u2 l1 d1) _ _ hty). }
  apply: (convηp_trans _ _ _ (arr_lit u2 ty2 d2 l1) _ hΓ); first by rw op ot2 od2 ol1.
  { exact: (convSpecηp_fill Σ Γ (PrimArray_def u2 l1 ty2) _ _ hd). }
  apply: (convSpecηp_list Σ Γ (fun m => arr_lit u2 ty2 d2 m) _ (is_open_term Γ) _ _ hΓ _ ol1 ol2 hl).
  - by move=> m _ hm; rw op ot2 od2 hm.
  - move=> l1' l1'' x x' l3 _ hx _.
    exact: (convSpecηp_fill Σ Γ (PrimArray_val u2 l1'' l3 d2 ty2) _ _ hx).
Qed.

Lemma array_sound pb k es1 d1 es2 d2 :
  Forall2 (P_val Conv k) es1 es2 -> P_val Conv k d1 d2 ->
  P_val pb k (Varr es1 d1) (Varr es2 d2).
Proof.
  move=> HP [_ Hsd]; split; first exact: can_peel_nonclos.
  move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2.
  case/peel_nonclos: Hp1 => // Ej ->; subst j; case/peel_nonclos: Hp2 => // _ ->.
  rw Nat.add_0_r in HΞ *; rw !ok_arr => /andP [Hoe1 Hod1] /andP [Hoe2 Hod2] _ _ Hd1 Hd2 HR12.
  have inv es d t : den k (Varr es d) t ->
      exists u ty td ts, t = arr_lit u ty td ts /\ Forall2 (den k) es ts /\ den k d td.
  { rw /den /reindex /= => H; inversion H; subst.
    do 4 eexists; split; first reflexivity.
    by split; [exact/Forall2_den_reindex|]. }
  have [u1 [ty1 [td1 [ts1 [Et1 [Hts1 Htd1]]]]]] := inv _ _ _ Hd1.
  have [u2 [ty2 [td2 [ts2 [Et2 [Hts2 Htd2]]]]]] := inv _ _ _ Hd2.
  subst t1 t2.
  have [Hu [[Hty] [HRd HRl]]] := inv_array _ _ HR _ _ _ _ _ _ _ _ _ HR12.
  have [HΞc [Hs1 Hs2]] := inv_scope _ _ HR _ _ _ HR12.
  have sound0 v1 v2 s1 s2 : sound_val Conv k v1 v2 -> ok k v1 -> ok k v2 ->
      den k v1 s1 -> den k v2 s2 -> R Ξ s1 s2 -> conv_sq Ξ s1 s2.
  { move=> Hs Ho1 Ho2 Hv1 Hv2 HRs.
    apply: (Hs 0 Ξ v1 v2 s1 s2); rw ?Nat.add_0_r //; by left. }
  have [Hcd] := sound0 _ _ _ _ Hsd Hod1 Hod2 Htd1 Htd2 HRd.
  have Hl : #|ts1| = #|ts2|
    by rw -(Forall2_length Hts1) -(Forall2_length Hts2); exact: Forall2_length HP.
  have [Hcl] : ∥ All2 (convSpecηp Σ Ξ) ts1 ts2 ∥.
  { move: (HRl Hl) Hts1 Hts2 Hoe1 Hoe2; clear -sound0 HP.
    elim: HP ts1 ts2 => [|e1 e2 es1' es2' [_ He] _ IH] ts1 ts2 HRl Hts1 Hts2 /=.
    - by inversion Hts1; inversion Hts2; subst; do 2 constructor.
    - move=> /andP [Ho1 Hos1] /andP [Ho2 Hos2].
      inversion Hts1 as [|? t1' ? ts1' Ht1 Hts1']; inversion Hts2 as [|? t2' ? ts2' Ht2 Hts2']; subst.
      inversion HRl as [|? ? ? ? HRe HRl']; subst.
      have [Hce] := sound0 _ _ _ _ He Ho1 Ho2 Ht1 Ht2 HRe.
      have [Hcs] := IH _ _ HRl' Hts1' Hts2' Hos1 Hos2.
      by do 2 constructor. }
  by constructor; apply: convSpecηp_pbηp; exact: convSpecηp_arr.
Qed.

Theorem conv_sound_all :
  (forall pb k v1 v2, conv_val Σ pb k v1 v2 -> P_val pb k v1 v2) /\
  (forall pb k v1 v2, conv_whd Σ pb k v1 v2 -> P_val pb k v1 v2) /\
  (forall pb k v1 v2, conv_fun Σ pb k v1 v2 -> P_fun pb k v1 v2) /\
  (forall k ρ1 defs1 ρ2 defs2, conv_fix Σ k ρ1 defs1 ρ2 defs2 -> sound_fix k ρ1 defs1 ρ2 defs2) /\
  (forall k ρ1 defs1 ρ2 defs2, conv_cofix Σ k ρ1 defs1 ρ2 defs2 ->
     sound_cofix k ρ1 defs1 ρ2 defs2) /\
  (forall pb k a1 stk1 a2 stk2, conv_atom Σ pb k a1 stk1 a2 stk2 -> sound_atom pb k a1 stk1 a2 stk2) /\
  (forall k stk1 stk2, conv_stack Σ k stk1 stk2 -> sound_stack k stk1 stk2) /\
  (forall k ρ1 brs1 ρ2 brs2 rt, conv_branches Σ k ρ1 brs1 ρ2 brs2 rt ->
     sound_branches k ρ1 brs1 ρ2 brs2 rt) /\
  (forall k vs1 vs2, conv_args Σ k vs1 vs2 -> Forall2 (P_val Conv k) vs1 vs2).
Proof.
  apply: conv_mut.
  - by move=> pb k v1 v2 _.
  - by move=> pb k vd1 vc1 vd2 vc2 _ IHd _ IHc; exact: prod_sound.
  - by move=> pb k ρ1 n1 b1 ρ2 n2 b2 _ /P_fun_val; exact: P_val_conv.
  - by move=> pb k i; apply: P_val_conv; exact: int_sound.
  - by move=> pb k tag vs1 vs2 Htag _ IH; apply: P_val_conv; exact: block_sound.
  - move=> pb k ρ1 defs1 i args1 ρ2 defs2 args2 _ IHf _ IHa; apply: P_val_conv.
    split; first exact: can_peel_nonclos.
    move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2.
    case/peel_nonclos: Hp1 => // Ej ->; subst j; case/peel_nonclos: Hp2 => // _ ->.
    rw Nat.add_0_r in HΞ * => Ho1 Ho2 _ _ Hd1 Hd2 HR12.
    exact: fix_app_sound IHf IHa HΞ Ho1 Ho2 Hd1 Hd2 HR12.
  - move=> pb k ρ1 defs1 i args1 ρ2 defs2 args2 _ IHf _ IHa; apply: P_val_conv.
    split; first exact: can_peel_nonclos.
    move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2.
    case/peel_nonclos: Hp1 => // Ej ->; subst j; case/peel_nonclos: Hp2 => // _ ->.
    rw Nat.add_0_r in HΞ * => Ho1 Ho2 _ _ Hd1 Hd2 HR12.
    exact: cofix_app_sound IHf IHa HΞ Ho1 Ho2 Hd1 Hd2 HR12.
  - by move=> pb k es1 d1 es2 d2 _ IHa _ IHd; exact: array_sound.
  - move=> pb k a1 args1 a2 args2 h1 stk1 h2 stk2 E1 E2 Hca IH.
    split; first exact: can_peel_nonclos.
    move=> j Ξ v1' v2' t1 t2 HΞ Hp1 Hp2.
    case/peel_nonclos: Hp1 => // Ej ->; subst j; case/peel_nonclos: Hp2 => // _ ->.
    rw Nat.add_0_r in HΞ * => Ho1 Ho2 _ _ Hd1 Hd2 HR12.
    have [th1 [st1 [Ha1 [Hos1 Ez1]]]] :=
      whd_accu_den k a1 args1 [] _ _ _ [] E1 Hd1 Ho1 (sd_nil _) erefl.
    have [th2 [st2 [Ha2 [Hos2 Ez2]]]] :=
      whd_accu_den k a2 args2 [] _ _ _ [] E2 Hd2 Ho2 (sd_nil _) erefl.
    rw /= in Ez1 Ez2; rw Ez1 Ez2 in HR12 *.
    exact: IH.
  - by move=> pb k v1 v2 w1 w2 Hx Ha1 Ha2 _ IH; apply: P_val_conv; exact: eta_whd_sound IH.
  - by move=> pb k v1 v2 Hx Hs; apply: P_val_conv; exact: eta_cofix_sound.
  - move=> pb k ρ1 n1 b1 ρ2 n2 b2 w1 w2 Ha1 Ha2 _ [_ IH]; split.
      by move=> ? ? ? ? ? ? [? ? ?] [? ? ?]; subst; exists w1, w2.
    exact: fun_sound_pb IH.
  - move=> k ρ1 defs1 ρ2 defs2 vts1 vts2 Hr Ht1 Ht2 _ IHt _ IHb.
    exact: fix_sound Hr Ht1 Ht2 IHt IHb.
  - move=> k ρ1 defs1 ρ2 defs2 vts1 vts2 vbs1 vbs2 Hl Ht1 Ht2 _ IHt Hb1 Hb2 _ IHb.
    exact: cofix_sound Hl Ht1 Ht2 IHt Hb1 Hb2 IHb.
  - move=> pb k ind stk1 stk2 _ Hcs IH; apply: atom_sound_eq Hcs IH.
    + by move=> h H h' H'; inversion H; inversion H'.
    + by move=> h H; inversion H.
  - move=> pb k l stk1 stk2 _ Hcs IH; apply: atom_sound_eq Hcs IH.
    + by move=> h H h' H'; inversion H; inversion H'.
    + by move=> h H; inversion H.
  - move=> pb k kn stk1 stk2 _ Hcs IH; apply: atom_sound_eq Hcs IH.
    + by move=> h H h' H'; inversion H; inversion H'.
    + by move=> h H; inversion H.
  - by move=> pb k s1 s2 stk1 stk2 Hs; exact: sort_sound.
  - move=> pb k kn u1 args1 stk1 u2 args2 stk2 _ Hu Hcs IHs _ IHa.
    exact: const_inst_sound.
  - move=> pb k ind u1 args1 stk1 u2 args2 stk2 _ Hu Hcs IHs _ IHa.
    exact: ind_inst_sound.
  - by move=> k; exact: stack_nil_sound.
  - by move=> k args1 stk1 args2 stk2 _ IHa Hcs IHs; exact: stack_app_sound.
  - move=> k ρ1 defs1 i args1 stk1 ρ2 defs2 args2 stk2 _ IHf _ IHa Hcs IHs.
    exact: stack_fix_sound IHf IHa Hcs IHs.
  - move=> k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 _ He1 He2 _ IHt _ IHb Hcs IHs.
    exact: (stack_switch_sound k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 He1 He2 IHt IHb Hcs IHs).
  - by move=> k n stk1 stk2 Hcs IHs; exact: stack_proj_sound.
  - by move=> k ρ1 brs1 ρ2 brs2 [|i] tag a.
  - move=> k ρ1 brs1 ρ2 brs2 tag a rt w1 w2 Hr1 Hr2 _ IHw _ IHrt [|i] tag' a' /=.
    + by move=> [<- <-]; exists w1, w2.
    + exact: IHrt.
  - by move=> k; constructor.
  - by move=> k v1 v2 vs1 vs2 _ IH1 _ IH2; constructor.
Qed.

(** [conv_val_sound]: if [conv_val pb k v1 v2] (the VM's test for the
    problem [pb] succeeds at depth [k]), [v1] and [v2] denote [t1] and [t2]
    at depth [k], and [t1], [t2] are compared as the VM may compare them
    ([R], see [vm_inv]), then [t1 =η t2] for [Conv] and [t1 ≤η t2] for
    [Cumul] ([pbη]). [ok] is a scoping invariant of the values (the code of
    closures and matches is scoped by their environments, free variables
    are levels below [k]), which evaluation of well-typed terms establishes. *)
Theorem conv_val_sound pb k v1 v2 Ξ t1 t2 :
  conv_val Σ pb k v1 v2 -> #|Ξ| = k -> ok k v1 -> ok k v2 ->
  den k v1 t1 -> den k v2 t2 -> R Ξ t1 t2 -> ∥ pbηp pb Σ Ξ t1 t2 ∥.
Proof.
  move=> H HΞ Ho1 Ho2 Hd1 Hd2 HR12.
  apply: ((proj1 conv_sound_all _ _ _ _ H).2 0 Ξ v1 v2) => //; rw ?Nat.add_0_r //; by left.
Qed.

(** ** The term-level statement *)

(** The environment of the free variables of a context of length [k]:
    the [i]-th variable (de Bruijn index [i]) is the accumulator of the
    level [k - 1 - i], as [Vmsymtable.slot_for_fv] builds it
    ([val_of_rel (nb_rel env - i)], with 1-based [i]). *)
Definition rel_env (k : nat) : env := List.rev (fresh 0 k).

Lemma length_rel_env k : #|rel_env k| = k.
Proof. by rw /rel_env List.length_rev length_fresh. Qed.

Lemma cur_inst_rel_env k : cur_inst (rel_env k) = None.
Proof.
have Hf : forall j n v, In v (fresh j n) -> exists i, v = fresh_var i.
  move=> j n; elim: n j => [//|n IH] j v /= [<-|/IH //]; by exists j.
have : forall v, In v (rel_env k) -> exists i, v = fresh_var i.
  by move=> v /List.in_rev; rw List.rev_involutive; exact: Hf.
elim: (rel_env k) => [//|v l IH] H.
have [i ->] := H v (or_introl erefl).
case: l IH H => [//|w l] IH H /=; apply: IH => x Hx; apply: H; right; exact: Hx.
Qed.

Lemma levels_rel_env k : forallb (levels_lt k) (rel_env k).
Proof.
have := ok_fresh k 0 k (Nat.le_refl k).
by rw /rel_env forallb_rev ok_split => /andP [].
Qed.

Lemma eval_term Γ t l v :
  otr Σ t l -> eval (rel_env #|Γ|) l v -> wt_in Γ t -> is_open_term Γ t ->
  exists t', ∥ redp Σ Γ t t' ∥ /\ den #|Γ| v t' /\ ok #|Γ| v.
Proof.
  move=> El He Hwt Ho.
  have Hc := closedn_open _ _ Ho.
  have Ht : subst (List.rev (rels #|Γ|)) 0 t = t.
    by have := subst_ids_lift #|Γ| 0 t; rw /= (lift_closed _ _ _ Hc).
  have Hρ : Forall2 (den #|Γ|) (rel_env #|Γ|) (List.rev (rels #|Γ|)).
    by apply: Forall2_rev; exact: (den_fresh 0 #|Γ|).
  have := eval_den Γ #|Γ| _ _ _ t _ He El Hρ _ _ _.
  rw Ht; apply => //.
  - by rw /rel_env forallb_rev; apply: ok_fresh.
  - by rw /rel_env List.length_rev length_fresh; exact: otr_closedn Σ wfΣ _ _ _ El Hc.
Qed.

(** For any code of the terms ([otr]). *)
Theorem conv_term_sound_otr pb Γ t1 t2 l1 l2 v1 v2 :
  otr Σ t1 l1 -> otr Σ t2 l2 ->
  eval (rel_env #|Γ|) l1 v1 -> eval (rel_env #|Γ|) l2 v2 ->
  R Γ t1 t2 -> conv_val Σ pb #|Γ| v1 v2 ->
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
  move=> El1 El2 He1 He2 HR12 Hconv.
  have [HΓ [Ho1 Ho2]] := inv_scope _ _ HR _ _ _ HR12.
  have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
  have [t1' [Hr1 [Hd1 Hov1]]] := eval_term Γ t1 l1 v1 El1 He1 Hw1 Ho1.
  have [t2' [Hr2 [Hd2 Hov2]]] := eval_term Γ t2 l2 v2 El2 He2 Hw2 Ho2.
  apply: (pb_red_both pb _ _ _ t1' t2' HΓ Ho1 Ho2 Hr1 Hr2).
  apply: (conv_val_sound pb #|Γ| v1 v2) => //.
  exact: inv_red _ _ HR _ _ _ _ _ HR12 Hr1 Hr2.
Qed.

(** The L1 core of the main theorem, for the code the VM compares
    ([vm_lambda_of_term]: translation, pre-built values, [simplify],
    [remove_let]): two terms compiled and evaluated in the environment of
    the free variables of [Γ] give values that the conversion test
    accepts; if [t1] and [t2] are compared as the VM may compare them
    ([R Γ t1 t2]), then [t1 =η t2]. *)
Lemma wt_in_insts_ok Γ t : wt_in Γ t -> insts_ok Σ t.
Proof. by move=> [Γ' [_ [T HT]]]; exact: typing_x_insts_ok wfΣ _ _ _ HT. Qed.

Theorem conv_term_sound pb Γ t1 t2 l1 l2 v1 v2 :
  vm_lambda_of_term Σ (ccode Σ) t1 = Some l1 -> vm_lambda_of_term Σ (ccode Σ) t2 = Some l2 ->
  eval (rel_env #|Γ|) l1 v1 -> eval (rel_env #|Γ|) l2 v2 ->
  R Γ t1 t2 -> conv_val Σ pb #|Γ| v1 v2 ->
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
move=> E1 E2 He1 He2 HR12; have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
move: E1 E2 He1 He2 HR12.
move=> /(vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ _ Hw1)) E1.
move=> /(vm_lambda_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ _ Hw2)) E2.
exact: conv_term_sound_otr.
Qed.

(** The same for the unoptimised translation ([lambda_of_term]). *)
Corollary conv_term_sound_lot pb Γ t1 t2 l1 l2 v1 v2 :
  lot t1 = Some l1 -> lot t2 = Some l2 ->
  eval (rel_env #|Γ|) l1 v1 -> eval (rel_env #|Γ|) l2 v2 ->
  R Γ t1 t2 -> conv_val Σ pb #|Γ| v1 v2 ->
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
move=> E1 E2 He1 He2 HR12; have [Hw1 Hw2] := inv_wt _ _ HR _ _ _ HR12.
move: E1 E2 He1 He2 HR12.
move=> /(lot_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ _ Hw1)) E1.
move=> /(lot_otr _ _ Halias (fun _ _ _ H => H) _ _ (wt_in_insts_ok _ _ Hw2)) E2.
exact: conv_term_sound_otr.
Qed.

End Sound.

End PrimTable.
