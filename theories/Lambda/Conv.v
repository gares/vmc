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
      [RelKey] case of [Aid]) by level; sorts with [compare_sort Σ Conv],
      PCUIC's own comparison of sorts, ignoring the stacks, as
      [sort_cmp_universes] does.
    - [conv_stack] compares the zippers innermost first: arguments with
      [conv_args]; matches by [check_switch] (the tables of constructor tags
      and arities, [rtbl]), then the return types ([type_of_switch]: the
      return-type code is run in the switch's environment) with [conv_val],
      then the branches ([branch_of_switch]: for each constructor, in
      declaration order, the match is run on the constructor applied to
      fresh variables, [branch_arg], and the results are compared at depth
      [k + arity]).

    ** Deviations from vconv.ml (all documented in PLAN.md)

    - {b Physical equality.} [conv_val], [conv_fun] and [conv_arguments]
      first test [v1 == v2] (pointer equality) and answer "convertible"
      without looking further. L1 values have no identity, so the shortcut is
      not modelled. On the fragment it never changes the answer: the two
      sides are evaluated separately, so they can only share the
      accumulators of free variables and the global sorts and inductive
      types ([Const_sort], [Const_ind]), on which the full comparison also
      succeeds ([Arel]: equal levels; [Asort]: [compare_sort] is reflexive;
      [Aind]: equal names). Making this argument formal needs heap identity,
      i.e. the L1–L2 relation (M3).
    - {b Order of the fresh variables.} [decompose_vfun2] passes the fresh
      variables [k + m - 1, ..., k] in application order
      ([Vm.mkrel_vstack]); here they are [k, ..., k + m - 1] (the order of
      [branch_arg]). Both sides receive the same variables and levels are
      only tested for equality, so this is a consistent renaming of the
      fresh variables.
    - {b Universes.} Only conversion ([Conv]) is modelled: the [pb]
      (CONV/CUMUL) argument of [vconv.ml] is dropped, sorts are compared
      with [compare_sort Σ Conv] (= [eq_sort], checked against the
      constraints of [Σ]; the kernel's universe state and its
      [check]/[fail] callbacks are abstracted by this relation). Universe
      instances do not occur in L1 values (only monomorphic inductive
      types are translated), so the polymorphic branches of [conv_atom]
      ([convert_instances], [conv_arguments ~from:1]) are left out.
    - {b Out of the fragment} (M2): fixpoints, cofixpoints and projections
      ([Vfix], [Vcofix], [Zfix], [Zproj], [conv_fix], [conv_cofix]),
      constants and section variables ([Aid ConstKey/VarKey/EvarKey]),
      primitive integers, floats, strings and arrays. There are no such
      values in L1, so these cases are absent (values of those kinds would
      be non-convertible).

    ** Soundness

    [conv_val k v1 v2] does not imply [t1 =η t2] for arbitrary terms [t1],
    [t2] that [v1], [v2] denote: the VM relies on typing. For instance
    [Vint 0] denotes both [true] and [O] (a constructor is a tag), and
    [conv_whd] accepts [Vint 0] against [Vint 0]; a stuck match does not
    record the parameters of its inductive type; a closure does not record
    the domain of its abstraction. The VM is only run on two terms of the
    same type (up to conversion), and then these erased parts agree. The
    soundness theorem ([conv_val_sound]) therefore takes, as an explicit
    hypothesis, a relation [R Γ t1 t2] ("[t1] and [t2] are compared at
    compatible types in [Γ]") with the properties the VM relies on, collected
    in [vm_inv] and documented field by field. *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
  PCUICRedTypeIrrelevance.
From VMC.Spec Require Import ConvEta.
From VMC.Lambda Require Import Syntax Translate Eval Denote ConvLift.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** Weak head normal forms of accumulators ([Vmvalues.whd_accu]) *)

(** Zippers ([Vmvalues.zipper]): the arguments of an application, or a
    match ([vswitch]: annotation, environment, return-type code and
    branches). *)
Inductive zipper : Type :=
| Zapp (args : list value)
| Zswitch (ci : case_info) (ρ : env) (pt : lambda) (brs : lam_branches).

(** [whd_accu a args stk]: the accumulator [Vaccu a args] under the stack
    [stk] (innermost zipper first), decomposed into its head atom and its
    full stack. *)
Fixpoint whd_accu (a : atom) (args : list value) (stk : list zipper) : atom * list zipper :=
  let stk := match args with [] => stk | _ :: _ => Zapp args :: stk end in
  match a with
  | Aswitch (Vaccu a' args') ci ρ pt brs => whd_accu a' args' (Zswitch ci ρ pt brs :: stk)
  | _ => (a, stk)
  end.

Definition compare_zipper (z1 z2 : zipper) : bool :=
  match z1, z2 with
  | Zapp args1, Zapp args2 => #|args1| =? #|args2|
  | Zswitch _ _ _ _, Zswitch _ _ _ _ => true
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
Definition fresh (k n : nat) : list value := map (fun i => fresh_var (k + i)) (seq 0 n).

(** [Vmvalues.branch_arg]: constructor [tag] of arity [a] applied to fresh
    variables. *)
Definition branch_arg (k tag a : nat) : value :=
  if a =? 0 then Vint tag else Vblock tag (fresh k a).

(** [Vm.apply_switch]: running the code of a match on a constructor value;
    the dispatch of [eval_case_int] and [eval_case_block]. *)
Inductive run_switch (ρ : env) (brs : lam_branches) : value -> value -> Prop :=
| rs_int tag b w :
    nth_error (constant_branches brs) tag = Some b ->
    eval ρ b w ->
    run_switch ρ brs (Vint tag) w
| rs_block tag vs ids b w :
    0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    eval (List.rev vs ++ ρ) b w ->
    run_switch ρ brs (Vblock tag vs) w.

Section Port.
Context {cf : checker_flags} (Σ : global_env_ext).

(** The reloc table of a match ([sw_annot.rtbl]): the tag and arity of each
    constructor of the matched inductive type, in declaration order. *)
Definition rtbl (ci : case_info) : list (nat * nat) :=
  match lookup_inductive Σ (ci_ind ci) with
  | Some (_, oib) => mapi (fun c a => (ctor_tag (cstr_arities oib) c, a)) (cstr_arities oib)
  | None => []
  end.

Inductive conv_val : nat -> value -> value -> Prop :=
| cv_whd k v1 v2 :
    conv_whd k v1 v2 -> conv_val k v1 v2

with conv_whd : nat -> value -> value -> Prop :=
| cw_prod k vd1 vc1 vd2 vc2 :
    conv_val k vd1 vd2 -> conv_fun k vc1 vc2 ->
    conv_whd k (Vblock 0 [vd1; vc1]) (Vblock 0 [vd2; vc2])
| cw_fun k ρ1 n1 b1 ρ2 n2 b2 :
    conv_fun k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2) ->
    conv_whd k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)
| cw_const k tag :
    conv_whd k (Vint tag) (Vint tag)
| cw_block k tag vs1 vs2 :
    0 < tag -> conv_args k vs1 vs2 ->
    conv_whd k (Vblock tag vs1) (Vblock tag vs2)
| cw_accu k a1 args1 a2 args2 h1 stk1 h2 stk2 :
    whd_accu a1 args1 [] = (h1, stk1) -> whd_accu a2 args2 [] = (h2, stk2) ->
    conv_atom k h1 stk1 h2 stk2 ->
    conv_whd k (Vaccu a1 args1) (Vaccu a2 args2)
| cw_eta k v1 v2 w1 w2 :
    xorb (is_clos v1) (is_clos v2) ->
    apply v1 [fresh_var k] w1 -> apply v2 [fresh_var k] w2 ->
    conv_val (S k) w1 w2 ->
    conv_whd k v1 v2

with conv_fun : nat -> value -> value -> Prop :=
| cf_fun k ρ1 n1 b1 ρ2 n2 b2 w1 w2 :
    apply (Vclos ρ1 n1 b1) (fresh k (Nat.min n1 n2)) w1 ->
    apply (Vclos ρ2 n2 b2) (fresh k (Nat.min n1 n2)) w2 ->
    conv_val (k + Nat.min n1 n2) w1 w2 ->
    conv_fun k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)

with conv_atom : nat -> atom -> list zipper -> atom -> list zipper -> Prop :=
| ca_ind k ind stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack k stk1 stk2 ->
    conv_atom k (Aind ind) stk1 (Aind ind) stk2
| ca_rel k l stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack k stk1 stk2 ->
    conv_atom k (Arel l) stk1 (Arel l) stk2
| ca_sort k s1 s2 stk1 stk2 :
    compare_sort Σ Conv s1 s2 ->
    conv_atom k (Asort s1) stk1 (Asort s2) stk2

with conv_stack : nat -> list zipper -> list zipper -> Prop :=
| cs_nil k : conv_stack k [] []
| cs_app k args1 stk1 args2 stk2 :
    conv_args k args1 args2 -> conv_stack k stk1 stk2 ->
    conv_stack k (Zapp args1 :: stk1) (Zapp args2 :: stk2)
| cs_switch k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 :
    rtbl ci1 = rtbl ci2 ->
    eval ρ1 pt1 vt1 -> eval ρ2 pt2 vt2 -> conv_val k vt1 vt2 ->
    conv_branches k ρ1 brs1 ρ2 brs2 (rtbl ci1) ->
    conv_stack k stk1 stk2 ->
    conv_stack k (Zswitch ci1 ρ1 pt1 brs1 :: stk1) (Zswitch ci2 ρ2 pt2 brs2 :: stk2)

with conv_branches : nat -> env -> lam_branches -> env -> lam_branches ->
                     list (nat * nat) -> Prop :=
| cb_nil k ρ1 brs1 ρ2 brs2 : conv_branches k ρ1 brs1 ρ2 brs2 []
| cb_cons k ρ1 brs1 ρ2 brs2 tag a rt w1 w2 :
    run_switch ρ1 brs1 (branch_arg k tag a) w1 ->
    run_switch ρ2 brs2 (branch_arg k tag a) w2 ->
    conv_val (k + a) w1 w2 ->
    conv_branches k ρ1 brs1 ρ2 brs2 rt ->
    conv_branches k ρ1 brs1 ρ2 brs2 ((tag, a) :: rt)

with conv_args : nat -> list value -> list value -> Prop :=
| cargs_nil k : conv_args k [] []
| cargs_cons k v1 v2 vs1 vs2 :
    conv_val k v1 v2 -> conv_args k vs1 vs2 ->
    conv_args k (v1 :: vs1) (v2 :: vs2).

Scheme conv_val_mut := Induction for conv_val Sort Prop
  with conv_whd_mut := Induction for conv_whd Sort Prop
  with conv_fun_mut := Induction for conv_fun Sort Prop
  with conv_atom_mut := Induction for conv_atom Sort Prop
  with conv_stack_mut := Induction for conv_stack Sort Prop
  with conv_branches_mut := Induction for conv_branches Sort Prop
  with conv_args_mut := Induction for conv_args Sort Prop.

End Port.
