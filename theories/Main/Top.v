(** * The top theorem: VM conversion is sound

    This is the theorem to review. It restates
    [MainL3Typed.vm_conv_sound_l3_types] (the other theorems of Main/
    are steps towards it), with the hypotheses of each side grouped in
    the record [vm_ran] and each one documented.

    In words: let [t1] and [t2] be two types in [Γ] (of any sorts), and
    [pb] a conversion problem, [Conv] or [Cumul]. Run the VM on each one,
    as Rocq's [vm_conv] does: translate, compile, load, and run the
    verified C interpreter until it returns a word. If the conversion test
    for [pb] on the two returned words answers yes, then [t1] and [t2] are
    related in MetaRocq extended with eta and with the reduction of the
    primitive operations on integers and arrays: [pbηp pb]
    (Spec/PrimRed.v), that is
    [=ηp] (convertible, Spec/ConvEta.v, with [⇝p*] steps) for [Conv],
    [≤ηp] (cumulativity, Spec/CumulEta.v) for [Cumul]. These relations do
    not compare relevance annotations (of binders, and [ci_relevance]),
    as Rocq's kernel does not (Spec/ConvEta.v, rule [convη_rel]): that
    convertible types have sorts of the same relevance would need a
    normalization argument. Which constants are
    primitive operations is the table [PT] ([prim_table]); the hypothesis
    [Hprims] says it agrees with [Σ]. This is the kernel's call:
    [Vconv.vm_conv CUMUL] on the inferred and the expected type of a
    [vm_cast] (kernel/typeops.ml).

    [vm_conv_sound_same_type] is the same theorem for two terms (not
    necessarily types) whose types are convertible.

    The C interpreter enters through its RefinedC specification
    ([rocq_interprete_slice] in c/src/vm_loop.c): if it returns, its
    postcondition gives an L3 run ([vr_run]) to a final state with the
    result ([vr_final]). [vr_run] is a run of the machine with the
    handlers of cofixpoints, primitive integers and primitive arrays
    ([ModelParrayStep.vm_step_pa], with the ghost table [clit] of the
    array literals of the code), the machine the C loop is verified
    against. The conversion test enters through its model on
    words ([ConvL3.conv3], the model of kernel/vconv.ml). Each time the
    test re-enters the machine, that re-entry is an L3 run too.

    ** Not part of this theorem

    - Calling the C loop needs its precondition [ModelParrayStep.vm_safe_pa].
      [Main.side_pre_pi] proves it for a loaded compiled program, from
      decidable static checks on the bytecode and L1 termination;
      VmSafeConv.v proves it at the re-entries of the conversion test.
    - The trusted base checked by scripts/assumptions.sh: MetaRocq's
      guard-condition axioms, functional extensionality, and the axioms of
      the primitive types (Rocq's [Uint63Axioms], used by the
      specification of the primitive integer operations, Spec/PrimOps.v;
      the array operations are specified on lists, Spec/ArrOps.v).
    - That the OCaml functions of [Parray] called by the array handlers
      compute the operations of Spec/ArrOps.v, and the memory of the
      array handles (Repr/ModelParray.v; README.theorems.md, "What is
      trusted").
    - The metatheory of PCUIC extended with the reduction of the
      primitive operations (Spec/RewMeta.v): MetaRocq's lemmas
      restated for the extended typing [typing_x]. They are proved from
      the conditions on the rules, [RewPrim.prim_rules_ok]
      (Spec/RewMetaProved.v: inversions, weakening, substitution,
      validity, the passage from the declarative to the reduction-based
      conversion, confluence consequences; subject reduction,
      [RewMetaSRAll.prim_rew_sr]), and from MetaRocq's guard axioms
      restated for [typing_x], the hypothesis
      [HRG : rew_guard prim_rules] (stability of the guard under
      instantiation, context cumulativity and a reduction step: the
      guard is abstract in MetaRocq, and its own axioms are stated for
      MetaRocq's typing and reduction). The proofs need the extended
      system because a reduct of a well-typed term by an integer
      operation is in general only typed there (Spec/PrimRed.v gives the
      counterexample). Beyond it, the models that this theorem takes
      as given, each tested against Rocq in tools/: the compiler (Compile/),
      the conversion test ([conv3]), and the loader (the hypotheses on
      [ge1], [ge2], [D] and [vr_side]).

    ** Two compiler environments

    Each side has its own compiler environment, [ge1] and [ge2]: it gives
    the values of the global constants, which contain positions in the code
    image, and the code of the constants comes after the code of the
    compared program, so these positions differ when the two programs have
    different sizes. No relation between [ge1] and [ge2] is assumed.

    It also gives the number [ge_makeaccu] of fragments [MAKEACCU n] at the
    end of the code image, the code of the variables that stand for the
    functions when two fixpoints are compared ([ConvL3.mk_fix_body3]). vm.ml
    allocates them during the comparison, at levels that the program does
    not bound; here they are in the image from the start, for the levels
    below [ge_makeaccu] ([Popstop.makeaccu_pos_at]). The theorem holds for
    any number; with a smaller one than the comparison needs, the
    hypothesis [Hconv] has no derivation. *)

From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From VMC.Spec Require Import ConvEta CumulEta EtaInv.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Emit Bytegen SimCompile Sim SimProgram.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Lambda Require Import Translate Optimize Denote Ctable CtableSound VmInv Conv.
From VMC.Main Require Import Slice Main ConvL3Read MainL3Typed.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved EtaDefs.
(* RewMetaSRAll.v loads [PCUICExpandLetsCorrectness], which redeclares hint
   databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From VMC.Spec Require Import RewMetaSRAll.
From VMC.Spec Require Import EtaInvFinal.
Set Warnings "already-declared-rewrite-hint-db".

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section VMConvTop.
Context {cf : checker_flags}.

(** ** One side: the VM ran on [t] and returned [r]

    [ge] is the compiler environment of the side (the values of the global
    constants, the reloc tables, ...).
    [R] holds the data of the side: the lambda code [rs_lam R] and the
    loader's choices (the atom keys [rs_ak R], the foreign words
    [rs_fw R], the position [rs_acc R] of the [accumulate] code, the
    global data [rs_gdp R], and where vm.ml's STOP fragments are).
    [σ0] is the C state before the call, [σ1] the state when it returns,
    and [r] the returned word. *)
Record vm_ran (Σ : global_env_ext) (ge : glob_env) (D : odec) (Γ : context) (t : term)
    (R : rside) (σ0 σ1 : Model.state) (r : Model.word) : Prop := {
  (** Translation: [t] is in the supported fragment (primitive
      integers and arrays, the 30 integer operations of
      [PrimOps.prim_op] and the six array operations of [ArrOps]; no
      floats or strings), and
      [rs_lam R] is the lambda code that the VM compiles for it (genlambda
      and its optimisation, Lambda/Translate.v), cofixpoints included.
      Constants are translated against the table [ccode Σ] of their
      compiled bodies. *)
  vr_trans : vm_lambda_of_term Σ (ccode Σ) t = Some (rs_lam R);
  (** The compiler's side conditions (Compile/SimCompile.v), a decidable
      check: constant tags are immediate, the sizes of a match fit the
      operands of SWITCH and the arities of its branches the operand of
      PUSHFIELDS, a block of fixpoints has fewer than [2 ^ 31]
      functions, a projection index is below [2 ^ 31], and variables are
      in scope (all the checks: README.theorems.md, "The checks on what
      is compiled"). *)
  vr_wf : wf_lam #|Γ| (rs_lam R);
  (** Loading: [σ0] represents the initial machine state (pc 0, its
      environment [envv], the store [sn_sto X] of cofixpoint cells, at
      the blocks [sn_m X]), the free variables of the code are the
      accumulators of the variables of [Γ], found in [envv] as
      [Vmsymtable.slot_for_fv] puts them, each cell of the store is a
      cofixpoint of the world [sn_W X] ([store_invW]), and the memory of
      [σ0] holds the global data of the program (constants,
      constructors, ...) at [rs_gdp R]. A fresh load has the empty
      snapshot [snap0] (no cell). *)
  vr_load : exists sp a envv x (X : snap),
    fv_loaded ge (rs_ak R) (sn_W X) (rs_lam R) (rel_env #|Γ|) envv /\
    store_invW ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) noslot
      (ccode Σ) (sn_W X) (sn_sto X) /\
    Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) σ0
      (Machine.mkState (Values.Cpos 0) sp a envv x (sn_sto X)) /\
    rgd ge R X (Model.st_heap σ0);
  (** The rest of the loader and of the OCaml side (ConvL3Read.side_ok):
      - the code image holds ACCUMULATE at [rs_acc R] (it ends with one,
        [Slice.compile_program_acc]) and vm.ml's STOP
        and POP n; STOP fragments ([Popstop.stop_pos_at],
        [Popstop.popstop_pos_at]), and its words are int32;
      - the decoder [D] of atom payloads reads what the loader wrote:
        a variable's key as its level, a constant's key as the constant,
        a level of a universe instance as that level ([so_level]);
      - the global-data slot of each constant holds the value of its
        compiled body ([const_slots]), whose field 1 is a value of the
        VM, not OCaml data ([const_gd_ok]). *)
  vr_side : side_ok ge D (ccode Σ) R;
  (** The C call returned: the postcondition of [rocq_interprete_slice]
      (c/src/vm_loop.c), with the ghost table of array literals
      [lit := clit] of the code, is an L3 run of the verified handlers and
      garbage collections from [σ0] to [σ1], where STOP returns [r]. *)
  vr_run : relations.rtc (ModelParrayStep.vm_step_pa (pg_code (rs_P ge R)) (Machine.clit (pg_code (rs_P ge R))) (rs_acc R) (rs_gdp R)) σ0 σ1;
  vr_final : Model.final (pg_code (rs_P ge R)) σ1 r;
  (** The code is compiled in the mode of the main program
      ([~uinstance:Global], vmbytegen.ml): the universe variables of the
      terms, those of the context of the comparison, are constants. *)
  vr_mode : ge_univ ge = Global }.

(** ** The theorem: two types, for a conversion problem [pb] *)

Theorem vm_conv_sound (Σ : global_env_ext) (ge1 ge2 : glob_env) (D : odec)
    (pb : conv_pb) Γ t1 t2 s1 s2 R1 R2 σ01 σ11 r1 σ02 σ12 r2
    (** The global environment is well formed. *)
    (HΣ : wf Σ)
    (** Genlambda erases the unused parameters of constants, putting the
        integer 0 in their place. Either no constant has an erased
        parameter, or [Σ] has a constant constructor of tag 0 (such as
        [O] or [true]) that the 0 stands for (Lambda/Denote.v). *)
    (Hmasks : masks_ok Σ)
    (** The inductive types of [Σ] have fewer than [2 ^ 62] constructors,
        so that constructor tags fit the VM's 63-bit immediates
        (Lambda/Denote.v). Every environment Rocq builds satisfies it:
        constructors are stored in an OCaml array (length below [2 ^ 54]
        on 64-bit), and a match on [2 ^ 24] constant constructors or more
        does not even compile (vmemitcodes.ml:525). *)
    (Hctors : ctors_bounded Σ)
    (** The constants of [Σ] have at most [2 ^ 62] universe variables, so
        that the instance of a universe-polymorphic constant is an OCaml
        array indexed by OCaml [int]s (Lambda/Ctable.v). Every environment
        Rocq builds satisfies it: instances are OCaml arrays (length below
        [2 ^ 54] on 64-bit). *)
    (Hunivs : univs_bounded Σ)
    (** No inductive type is cumulative: the VM ignores the universe
        instances of constructors and matches, and compares those of
        inductive types for equality (Lambda/VmInv.v). *)
    (Hnc : noncumul_inds Σ)
    (** Every primitive type registered in [Σ]'s retroknowledge that [Σ]
        declares is an axiom with the primitive invariants (no body, the
        universes and type of [int], [float], [string] or [array]), as
        Rocq's kernel ensures for [Primitive t := #...]; MetaRocq's [wf]
        does not constrain the retroknowledge. A registered type may be
        undeclared, as in the environments MetaRocq quotes: it is then
        neither typable nor unfoldable. It gives the inversion
        lemmas for conversion with eta and the rules of the primitive
        operations
        ([RewMeta.eta_inv_x], proved in Spec/EtaInvFinal.v). *)
    (Hpc : prim_consts_wf Σ)
    (** The compiler environment of each side uses [Σ]'s constructor
        tables (reloc tables) to compile matches. *)
    (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci)
    (** The table of primitive operations agrees with [Σ]: the constant
        [kn] with [pt_op kn = Some op] is declared [Primitive op] (no body,
        the type of [op]); if the table has an operation, [Σ] declares the
        primitive type [int]; and [pt_bool], [pt_cmp] are the inductives
        registered as [kernel.ind_bool], [kernel.ind_cmp], with their
        constructors in the order the C handlers build them (true, false;
        Eq, Lt, Gt). A table without operation agrees with any [Σ]. *)
    (Hprims : prim_table_wf Σ)
    (** MetaRocq's guard axioms, restated for the typing extended with
        the rules of the primitive operations (Spec/RewMeta.v):
        stability of the guard under instantiation, context cumulativity
        and a reduction step of the fixpoint. *)
    (HRG : rew_guard prim_rules)
    (** What the kernel checks before calling the VM: both terms are
        types (their sorts need not be related). *)
    (Hty1 : Σ ;;; Γ |- t1 : tSort s1) (Hty2 : Σ ;;; Γ |- t2 : tSort s2)
    (** The VM ran on each term and returned a word. *)
    (Hran1 : vm_ran Σ ge1 D Γ t1 R1 σ01 σ11 r1)
    (Hran2 : vm_ran Σ ge2 D Γ t2 R2 σ02 σ12 r2)
    (** The conversion test for the problem [pb] (vconv.ml, modelled on
        words by [ConvL3.conv3]; sorts are compared by PCUIC's
        [compare_sort Σ pb]) accepts the two returned words, in the two
        heaps the runs ended with, at [#|Γ|] free variables. *)
    (Hconv : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
               (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have Heta := eta_inv_x_prim MB Σ (wfΣ := HΣ) Hprims Hpc.
case: R1 Hran1 Hconv => l1 ak1 acc1 fw1 gdp1 stop1 popstop1
  [/= Htr1 Hwf1 [sp1 [a1 [envv1 [x1 [X1 [Hfv1 [Hsto1 [Hld1 Hgd1]]]]]]]] Hs1 Hrun1 Hfin1 Hmd1]
  Hconv.
case: R2 Hran2 Hconv => l2 ak2 acc2 fw2 gdp2 stop2 popstop2
  [/= Htr2 Hwf2 [sp2 [a2 [envv2 [x2 [X2 [Hfv2 [Hsto2 [Hld2 Hgd2]]]]]]]] Hs2 Hrun2 Hfin2 Hmd2]
  Hconv.
have GG1 : ge_global ge1 := Build_ge_global _ Hmd1.
have GG2 : ge_global ge2 := Build_ge_global _ Hmd2.
exact: (vm_conv_sound_l3_types Σ HΣ Hmasks Hprims (MB := MB) (SR := prim_rew_sr MB) (CB := Hctors) (UB := Hunivs) ge1 ge2 D Hnc Heta pb Γ t1 t2 s1 s2 l1 l2
  ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 (sn_W X1) (sn_sto X1) (sn_m X1) σ01 σ11 r1
  ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 (sn_W X2) (sn_sto X2) (sn_m X2) σ02 σ12 r2
  Hty1 Hty2 Htr1 Htr2 Hwf1 Hwf2 Hfv1 Hfv2 Hs1 Hs2 Hrtbl1 Hrtbl2 Hsto1 Hsto2 Hld1 Hld2 Hgd1 Hgd2
  Hrun1 Hfin1 Hrun2 Hfin2 Hconv).
Qed.

(** ** The same for two terms with convertible types *)

Theorem vm_conv_sound_same_type (Σ : global_env_ext) (ge1 ge2 : glob_env) (D : odec)
    (pb : conv_pb) Γ t1 t2 T1 T2 R1 R2 σ01 σ11 r1 σ02 σ12 r2
    (** The global environment is well formed. *)
    (HΣ : wf Σ)
    (** Genlambda erases the unused parameters of constants, putting the
        integer 0 in their place. Either no constant has an erased
        parameter, or [Σ] has a constant constructor of tag 0 (such as
        [O] or [true]) that the 0 stands for (Lambda/Denote.v). *)
    (Hmasks : masks_ok Σ)
    (** The inductive types of [Σ] have fewer than [2 ^ 62] constructors,
        so that constructor tags fit the VM's 63-bit immediates
        (Lambda/Denote.v). Every environment Rocq builds satisfies it:
        constructors are stored in an OCaml array (length below [2 ^ 54]
        on 64-bit), and a match on [2 ^ 24] constant constructors or more
        does not even compile (vmemitcodes.ml:525). *)
    (Hctors : ctors_bounded Σ)
    (** The constants of [Σ] have at most [2 ^ 62] universe variables, so
        that the instance of a universe-polymorphic constant is an OCaml
        array indexed by OCaml [int]s (Lambda/Ctable.v). Every environment
        Rocq builds satisfies it: instances are OCaml arrays (length below
        [2 ^ 54] on 64-bit). *)
    (Hunivs : univs_bounded Σ)
    (** No inductive type is cumulative: the VM ignores the universe
        instances of constructors and matches, and compares those of
        inductive types for equality (Lambda/VmInv.v). *)
    (Hnc : noncumul_inds Σ)
    (** Every primitive type registered in [Σ]'s retroknowledge that [Σ]
        declares is an axiom with the primitive invariants (no body, the
        universes and type of [int], [float], [string] or [array]), as
        Rocq's kernel ensures for [Primitive t := #...]; MetaRocq's [wf]
        does not constrain the retroknowledge. A registered type may be
        undeclared, as in the environments MetaRocq quotes: it is then
        neither typable nor unfoldable. It gives the inversion
        lemmas for conversion with eta and the rules of the primitive
        operations
        ([RewMeta.eta_inv_x], proved in Spec/EtaInvFinal.v). *)
    (Hpc : prim_consts_wf Σ)
    (** The compiler environment of each side uses [Σ]'s constructor
        tables (reloc tables) to compile matches. *)
    (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
    (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci)
    (** The table of primitive operations agrees with [Σ]: the constant
        [kn] with [pt_op kn = Some op] is declared [Primitive op] (no body,
        the type of [op]); if the table has an operation, [Σ] declares the
        primitive type [int]; and [pt_bool], [pt_cmp] are the inductives
        registered as [kernel.ind_bool], [kernel.ind_cmp], with their
        constructors in the order the C handlers build them (true, false;
        Eq, Lt, Gt). A table without operation agrees with any [Σ]. *)
    (Hprims : prim_table_wf Σ)
    (** MetaRocq's guard axioms, restated for the typing extended with
        the rules of the primitive operations (Spec/RewMeta.v):
        stability of the guard under instantiation, context cumulativity
        and a reduction step of the fixpoint. *)
    (HRG : rew_guard prim_rules)
    (** Both terms are well typed, and their types are convertible. *)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (** The VM ran on each term and returned a word. *)
    (Hran1 : vm_ran Σ ge1 D Γ t1 R1 σ01 σ11 r1)
    (Hran2 : vm_ran Σ ge2 D Γ t2 R2 σ02 σ12 r2)
    (** The conversion test for the problem [pb] (vconv.ml, modelled on
        words by [ConvL3.conv3]; sorts are compared by PCUIC's
        [compare_sort Σ pb]) accepts the two returned words, in the two
        heaps the runs ended with, at [#|Γ|] free variables. *)
    (Hconv : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb #|Γ|
               (Model.st_heap σ11) r1 (Model.st_heap σ12) r2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have Heta := eta_inv_x_prim MB Σ (wfΣ := HΣ) Hprims Hpc.
case: R1 Hran1 Hconv => l1 ak1 acc1 fw1 gdp1 stop1 popstop1
  [/= Htr1 Hwf1 [sp1 [a1 [envv1 [x1 [X1 [Hfv1 [Hsto1 [Hld1 Hgd1]]]]]]]] Hs1 Hrun1 Hfin1 Hmd1]
  Hconv.
case: R2 Hran2 Hconv => l2 ak2 acc2 fw2 gdp2 stop2 popstop2
  [/= Htr2 Hwf2 [sp2 [a2 [envv2 [x2 [X2 [Hfv2 [Hsto2 [Hld2 Hgd2]]]]]]]] Hs2 Hrun2 Hfin2 Hmd2]
  Hconv.
have GG1 : ge_global ge1 := Build_ge_global _ Hmd1.
have GG2 : ge_global ge2 := Build_ge_global _ Hmd2.
exact: (vm_conv_sound_l3_typed' Σ HΣ Hmasks Hprims (MB := MB) (SR := prim_rew_sr MB) (CB := Hctors) (UB := Hunivs) ge1 ge2 D Hnc Heta pb Γ t1 t2 T1 T2 l1 l2
  ak1 acc1 fw1 gdp1 stop1 popstop1 sp1 a1 envv1 x1 (sn_W X1) (sn_sto X1) (sn_m X1) σ01 σ11 r1
  ak2 acc2 fw2 gdp2 stop2 popstop2 sp2 a2 envv2 x2 (sn_W X2) (sn_sto X2) (sn_m X2) σ02 σ12 r2
  Hty1 Hty2 HT Htr1 Htr2 Hwf1 Hwf2 Hfv1 Hfv2 Hs1 Hs2 Hrtbl1 Hrtbl2 Hsto1 Hsto2 Hld1 Hld2 Hgd1 Hgd2
  Hrun1 Hfin1 Hrun2 Hfin2 Hconv).
Qed.

End VMConvTop.

End PrimTable.
