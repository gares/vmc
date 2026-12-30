(** * The hypotheses of the top theorem hold of real programs

    [Top.vm_conv_sound] is of no use for a program that does not satisfy its
    hypotheses, and its proof does not show whether one does. Each module
    of this file applies the theorem to a program of a real development,
    quoted by MetaRocq with everything that it uses, and to [true]: this is
    what a proof by reflection asks of the VM. Every hypothesis about the
    VM, the compiler, the loader and the conversion test is proved, by
    computation (Main/VmCheck.v). The table of primitive operations is
    [no_prims], which has none: it agrees with any environment
    ([PrimRed.no_prims_wf]). The environments are used as MetaRocq quotes
    them: they register the primitive types ([int], [float], [string],
    [array]) but do not declare them, since the programs do not use them,
    and satisfy [prim_consts_wf] by computation
    ([VmCheck.prims_undeclared_ok]). Two hypotheses are left:
    - [wf Σ]: MetaRocq takes the guard condition of fixpoints as an axiom
      ([guard_checking]), so it cannot be proved for an environment with
      fixpoints. The typing of both terms follows from it. It is false of
      the environments of [Fix] and [FourColor] as they are quoted, because
      of their universes: [SetUniv.set_levels] corrects them. WfCheck.v
      checks that Rocq's kernel accepts the three environments;
    - [rew_guard prim_rules], MetaRocq's guard axioms restated for the
      extended typing (Spec/RewMeta.v), an assumption of the theorem.

    Programs: [Ring], the normaliser of the [ring] tactic; [Fix], two
    fixpoints compared under their binders; [FourColor], the reducibility
    check of a configuration of the Four Color Theorem.

    These are closed terms, compared for [Conv] with the theorem for two
    terms of the same type. TypesApplicable.v applies the theorem for two
    types, for [Cumul] and in a context with variables.

    SafeApplicable.v proves that the runs start from states that satisfy the
    precondition of the C loop.

    The compiled programs are not unfolded: [P1] and [P2] stand for images
    of thousands of words, which the VM computes once
    ([FastEmit.compile_program_fast]). *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast TemplateMonad.Core.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReduction PCUICSR PCUICCumulativitySpec.
From Stdlib Require Import ZArith Ring_polynom List.
From VMC.Spec Require Import ConvEta CumulEta EtaInv PrimRed RewRules RewPrim RewMeta EtaDefs.
From VMC.Compile Require Import Emit FastEmit Bytegen SimCompile Link.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable VmInv Conv.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load Repr Exec.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import ConvL3Read Top Popstop VmCheck.
From VMC.Test Require ConvL3Check ConvL3Run.
From VMC.Test Require Import SetUniv.
From VMC.Test Require Cf001.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations.

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance no_prims.

(** ** The normaliser of the [ring] tactic

    The program normalises the two polynomials (X + Y)^2 and
    X*X + 2*(X*Y) + Y*Y over [Z] with [Ring_polynom.norm_aux], and compares
    the normal forms with [Ring_polynom.Peq], as one call of [ring] does.
    It is written out ([Eval unfold]), so that the VM, and not the loader,
    does the computation. *)
Module Ring.

(** *** The program *)

Definition znorm := norm_aux 0%Z 1%Z Z.add Z.mul Z.sub Z.opp Z.eqb.
Definition X := @PEX Z 1.
Definition Y := @PEX Z 2.
Definition ring_test : bool := Eval unfold znorm, X, Y in
  Peq Z.eqb (znorm (PEpow (PEadd X Y) 2))
            (znorm (PEadd (PEadd (PEmul X X) (PEmul (PEc 2%Z) (PEmul X Y))) (PEmul Y Y))).

MetaRocq Quote Recursively Definition ring_q := ring_test.
MetaRocq Quote Definition bool_q := bool.

Definition Σ : global_env_ext := Eval vm_compute in
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext ring_q.1)) : global_env, Monomorphic_ctx).

(** [ring_term] is the body of the constant [ring_test] of [Σ]. *)
Definition ring_kn : kername := Eval vm_compute in
  match ring_q.2 with Ast.tConst k _ => k | _ => (MPfile [], ""%bs) end.
Definition ring_decl : option constant_body := Eval vm_compute in
  match lookup_env Σ ring_kn with Some (ConstantDecl d) => Some d | _ => None end.
Definition ring_term : term := Eval vm_compute in
  match ring_decl with Some d => match cst_body d with Some b => b | None => tRel 0 end | None => tRel 0 end.

Definition bool_ind : inductive := Eval vm_compute in
  match bool_q with Ast.tInd i _ => i | _ => mkInd ring_kn 0 end.
Definition true_term : term := tConstruct bool_ind 0 [].
Definition bool_term : term := tInd bool_ind [].

(** *** Compiling, loading and running *)

Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := Eval vm_compute in
  List.concat (List.map (fun d => match d.2 with
    | InductiveDecl m => mapi (fun i _ => mkInd d.1 i) (ind_bodies m)
    | _ => [] end) (declarations Σ)).
Definition ge0 : glob_env := genv cs ids [] [] 0 Σ.

Definition fuel : nat := 1000 * 200.
Definition st0 : state := mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition lam1 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) ring_term).
Definition lam2 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) true_term).
Definition vals1 := Eval vm_compute in load_vals fuel ge0 tab lam1.
Definition vals2 := Eval vm_compute in load_vals fuel ge0 tab lam2.
Definition ge1 : glob_env := link_env ge0 tab vals1.
Definition ge2 : glob_env := link_env ge0 tab vals2.
Definition P1 : program := compile_program_fast ge1 lam1.
Definition P2 : program := compile_program_fast ge2 lam2.
Definition s1 : state := Eval vm_compute in get st0 (Load.run_check fuel (pg_code P1) (pg_globals P1) st0).
Definition s2 : state := Eval vm_compute in get st0 (Load.run_check fuel (pg_code P2) (pg_globals P2) st0).

(** The memory states that the loader builds (not computed). *)
Definition mem1 := Load.load_mem (accumulate_pos P1) fw (pg_globals P1) 0 (Vint 0).
Definition mem2 := Load.load_mem (accumulate_pos P2) fw (pg_globals P2) 0 (Vint 0).

Definition R1 : rside := mk_rside lam1 ak (accumulate_pos P1) fw mem1.1 (stop_pos P1) (popstop_pos P1).
Definition R2 : rside := mk_rside lam2 ak (accumulate_pos P2) fw mem2.1 (stop_pos P2) (popstop_pos P2).

Lemma univs : univs_bounded Σ.
Proof. apply: univs_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_cast_no_check (@eq_refl _ tab). Qed.

(** The checks of the linker and of the loader. *)
Lemma link1 : link_check_on P1 200 fuel ge0 tab vals1 0 lam1 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load1 : Load.load_check fw (pg_code P1) (pg_globals P1) (accumulate_pos P1) (Vint 0) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma link2 : link_check_on P2 200 fuel ge0 tab vals2 0 lam2 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load2 : Load.load_check fw (pg_code P2) (pg_globals P2) (accumulate_pos P2) (Vint 0) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(** The VM ran on both terms and returned [true], the integer 0. *)
Lemma ran1 : exists σ1 r m',
  vm_ran Σ ge1 (dec cs ids [] []) [] ring_term R1 mem1.2 σ1 r /\
  Repr.repr_val (accumulate_pos P1) fw m' (Model.st_heap σ1) (Vint 0) r.
Proof.
refine (vm_ran_check cs ids [] [] 0 Σ (UB := univs) ge1 P1 ring_term lam1 tab vals1 200 fuel 0 mem1.1 mem1.2 s1 (Vint 0)
  eq_refl _ tab_ok _ link1 load1 _ _ _ eq_refl).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam1)).
- exact: surjective_pairing.
- vm_cast_no_check (@eq_refl _ (Some s1)).
- vm_cast_no_check (@eq_refl _ true).
Qed.

Lemma ran2 : exists σ1 r m',
  vm_ran Σ ge2 (dec cs ids [] []) [] true_term R2 mem2.2 σ1 r /\
  Repr.repr_val (accumulate_pos P2) fw m' (Model.st_heap σ1) (Vint 0) r.
Proof.
refine (vm_ran_check cs ids [] [] 0 Σ (UB := univs) ge2 P2 true_term lam2 tab vals2 200 fuel 0 mem2.1 mem2.2 s2 (Vint 0)
  eq_refl _ tab_ok _ link2 load2 _ _ _ eq_refl).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam2)).
- exact: surjective_pairing.
- vm_cast_no_check (@eq_refl _ (Some s2)).
- vm_cast_no_check (@eq_refl _ true).
Qed.

(** *** The hypotheses on the environment *)

Definition bool_decl := Eval vm_compute in lookup_constructor Σ bool_ind 0.

Lemma masks : masks_ok Σ.
Proof.
case E: bool_decl => [[[m o] c]|] //; move: (E); rw /bool_decl => -[Em Eo Ec].
apply: (masks_ok_ctor Σ bool_ind 0 m o c); last by rw -Ec.
by split; [rw -E; vm_cast_no_check (@eq_refl _ bool_decl) | rw -Eo].
Qed.

Lemma noncumul : noncumul_inds Σ.
Proof. apply: noncumul_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma ctors : ctors_bounded Σ.
Proof. apply: ctors_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma prims : prim_consts_wf Σ.
Proof. apply: prims_undeclared_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma table : prim_table_wf Σ.
Proof. exact: no_prims_wf. Qed.

Lemma rtbl1 ci : ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

Lemma rtbl2 ci : ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

(** *** Typing follows from the well-formedness of the environment *)

Lemma ring_typed : wf Σ -> Σ ;;; [] |- ring_term : bool_term.
Proof.
move=> wfΣ; case E: ring_decl => [d|] //.
have Hd : declared_constant Σ ring_kn d.
  apply: declared_constant_from_gen; rw /declared_constant_gen.
  have -> : lookup_env Σ ring_kn = option_map ConstantDecl ring_decl.
    vm_cast_no_check (@eq_refl _ (option_map ConstantDecl ring_decl)).
  by rw E.
move: (E); rw /ring_decl => -[Ed].
apply: (subject_reduction Σ [] (tConst ring_kn []) _ _ wfΣ).
- have -> : bool_term = subst_instance [] (cst_type d) by rw -Ed.
  by apply: (type_Const _ _ _ _ _ _ Hd); [constructor | rw -Ed].
- apply: red1_red.
  change (red1 Σ [] (tConst ring_kn []) (subst_instance ([] : Instance.t) ring_term)).
  by apply: (red_delta Σ [] ring_kn d ring_term Hd []); rw -Ed.
Qed.

Lemma true_typed : wf Σ -> Σ ;;; [] |- true_term : bool_term.
Proof.
move=> wfΣ; case E: bool_decl => [[[m o] c]|] //; move: (E); rw /bool_decl => -[Em Eo Ec].
have Hd : declared_constructor Σ (bool_ind, 0) m o c.
  apply: declared_constructor_from_gen; apply: lookup_constructor_declared_gen.
  by rw -E; vm_cast_no_check (@eq_refl _ bool_decl).
have -> : bool_term = type_of_constructor m c (bool_ind, 0) [] by rw -Em -Ec.
by apply: (type_Construct _ _ _ _ _ _ _ _ _ Hd); [constructor | rw -Em].
Qed.

(** *** The theorem *)

Theorem ring_sound : wf Σ -> rew_guard prim_rules ->
  ∥ pbηp Conv Σ [] ring_term true_term ∥.
Proof.
move=> wfΣ HRG.
have [σ11 [r1 [m1 [Hran1 Hr1]]]] := ran1.
have [σ12 [r2 [m2 [Hran2 Hr2]]]] := ran2.
refine (vm_conv_sound_same_type Σ ge1 ge2 (dec cs ids [] []) Conv [] ring_term true_term bool_term bool_term
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims rtbl1 rtbl2 table HRG (ring_typed wfΣ) (true_typed wfΣ) _
  Hran1 Hran2 _).
- by reflexivity.
- inversion Hr1; inversion Hr2; subst.
  by apply: c3_whd; [constructor | constructor | constructor].
Qed.

End Ring.

(** ** Two fixpoints

    The VM compares the values of two functions that are fixpoints without
    applying them: it runs both bodies with variables for the recursive
    functions, whose code is MAKEACCU ([Vm.reduce_fix]). The two functions
    are not applied, and convertible by computation only: the second one
    computes [1 + g p] where the first one has [S (f p)]. The bodies are
    matches stuck on their argument, so the test also runs their branches,
    where the recursive calls are: there MAKEACCU makes the variable of the
    function.

    The memory states and the conversion test are computed here
    ([VmCheck.vm_ran_exec], [ConvL3Run.conv3_run]). The images have the
    MAKEACCU fragments, and the tables the atoms, of the levels below 40,
    as in a Rocq that has just started (vmvalues.ml:529-543). *)
Module Fix.

(** *** The terms *)

Definition f : nat -> nat := fix f n := match n with O => O | S p => S (f p) end.
Definition g : nat -> nat := fix g n := match n with O => O | S p => 1 + g p end.

MetaRocq Quote Recursively Definition fg_q := (f, g).
MetaRocq Quote Definition f_q := f.
MetaRocq Quote Definition g_q := g.
MetaRocq Quote Definition nat_q := nat.

Definition Σ : global_env_ext := Eval vm_compute in
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext (set_levels fg_q.1))) : global_env, Monomorphic_ctx).

Definition kn_of (t : Ast.term) : kername := match t with Ast.tConst k _ => k | _ => (MPfile [], ""%bs) end.
Definition f_kn : kername := Eval vm_compute in kn_of f_q.
Definition g_kn : kername := Eval vm_compute in kn_of g_q.
Definition f_term : term := tConst f_kn [].
Definition g_term : term := tConst g_kn [].
Definition nat_ind : inductive := Eval vm_compute in
  match nat_q with Ast.tInd i _ => i | _ => mkInd f_kn 0 end.

Definition decl_of (kn : kername) : option constant_body :=
  match lookup_env Σ kn with Some (ConstantDecl d) => Some d | _ => None end.
Definition f_decl : option constant_body := Eval vm_compute in decl_of f_kn.
Definition g_decl : option constant_body := Eval vm_compute in decl_of g_kn.
(** [nat -> nat], as it is in the declaration of [f]. *)
Definition fun_type : term := Eval vm_compute in
  match f_decl with Some d => cst_type d | None => tRel 0 end.

(** *** Compiling, loading and running *)

Definition M : nat := 40.
Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [nat_ind].
Definition ge0 : glob_env := genv cs ids [] [] M Σ.

Definition fuel : nat := 1000.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition lam1 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) f_term).
Definition lam2 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) g_term).
Definition vals1 := Eval vm_compute in load_vals fuel ge0 tab lam1.
Definition vals2 := Eval vm_compute in load_vals fuel ge0 tab lam2.
Definition ge1 : glob_env := link_env ge0 tab vals1.
Definition ge2 : glob_env := link_env ge0 tab vals2.
Definition P1 : program := compile_program_fast ge1 lam1.
Definition P2 : program := compile_program_fast ge2 lam2.

(** The memory states before and after the runs. *)
Definition mem1 := Eval vm_compute in Load.load_mem (accumulate_pos P1) fw (pg_globals P1) M (Vint 0).
Definition mem2 := Eval vm_compute in Load.load_mem (accumulate_pos P2) fw (pg_globals P2) M (Vint 0).
Definition fin1 : Model.state := Eval vm_compute in
  get mem1.2 (Exec.exec_run (pg_code P1) (Machine.clit (pg_code P1)) (accumulate_pos P1) mem1.1 fuel mem1.2).
Definition fin2 : Model.state := Eval vm_compute in
  get mem2.2 (Exec.exec_run (pg_code P2) (Machine.clit (pg_code P2)) (accumulate_pos P2) mem2.1 fuel mem2.2).

Definition R1 : rside := mk_rside lam1 ak (accumulate_pos P1) fw mem1.1 (stop_pos P1) (popstop_pos P1).
Definition R2 : rside := mk_rside lam2 ak (accumulate_pos P2) fw mem2.1 (stop_pos P2) (popstop_pos P2).

Lemma univs : univs_bounded Σ.
Proof. apply: univs_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_cast_no_check (@eq_refl _ tab). Qed.

(** The checks of the linker and of the loader. *)
Lemma link1 : link_check_on P1 200 fuel ge0 tab vals1 0 lam1 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load1 : Load.load_check fw (pg_code P1) (pg_globals P1) (accumulate_pos P1) (Vint 0) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma link2 : link_check_on P2 200 fuel ge0 tab vals2 0 lam2 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load2 : Load.load_check fw (pg_code P2) (pg_globals P2) (accumulate_pos P2) (Vint 0) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(** The VM ran on both terms and returned the two fixpoints, pointers to
    blocks of closures. *)
Lemma ran1 : vm_ran Σ ge1 (dec cs ids [] []) [] f_term R1 mem1.2 fin1 (Model.st_accu fin1).
Proof.
refine (vm_ran_exec cs ids [] [] M Σ (UB := univs) ge1 P1 f_term lam1 tab vals1 200 fuel M mem1.1 mem1.2 fin1
  eq_refl _ tab_ok _ link1 load1 _ _).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam1)).
- vm_cast_no_check (@eq_refl _ mem1).
- vm_cast_no_check (@eq_refl _ (Some fin1)).
Qed.

Lemma ran2 : vm_ran Σ ge2 (dec cs ids [] []) [] g_term R2 mem2.2 fin2 (Model.st_accu fin2).
Proof.
refine (vm_ran_exec cs ids [] [] M Σ (UB := univs) ge2 P2 g_term lam2 tab vals2 200 fuel M mem2.1 mem2.2 fin2
  eq_refl _ tab_ok _ link2 load2 _ _).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam2)).
- vm_cast_no_check (@eq_refl _ mem2).
- vm_cast_no_check (@eq_refl _ (Some fin2)).
Qed.

(** *** The conversion test *)

(** The payload of a fresh variable: the integer key of its level. *)
Definition relw (n : nat) : Model.word := fw (4 * n).

(** The test on the two results, with the MAKEACCU fragments at the
    positions [ma1] and [ma2]. *)
Definition run_test (ma1 ma2 : nat -> option Z) : ConvL3Check.verdict :=
  ConvL3Run.conv3_run (dec cs ids [] []) relw (rs_side ge1 R1) (rs_side ge2 R2) ma1 ma2 100 fuel Conv 0
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).

(** The test accepts the two fixpoints. It does not without the fragment of
    the level 0, the variable of the function. *)
Example test_accepts : run_test (makeaccu_pos P1) (makeaccu_pos P2) = ConvL3Check.VConv.
Proof. vm_cast_no_check (@eq_refl _ ConvL3Check.VConv). Qed.

Example test_needs_makeaccu :
  run_test (fun n => if n is 0 then None else makeaccu_pos P1 n) (makeaccu_pos P2) =
  ConvL3Check.VStuck ConvL3Check.SOracle.
Proof. vm_cast_no_check (@eq_refl _ (ConvL3Check.VStuck ConvL3Check.SOracle)). Qed.

Lemma converted : conv3 (compare_sort Σ) (dec cs ids [] []) (rs_side ge1 R1) (rs_side ge2 R2) Conv 0
  (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).
Proof.
apply: (ConvL3Run.conv3_run_sound _ _ relw _ _ (makeaccu_pos P1) (makeaccu_pos P2) 100 fuel).
- exact: ConvL3Run.sort_leb_sound.
- exact: dec_rel_mono.
- exact: dec_rel_int.
- by move=> n; exists (Z.of_nat (4 * n)); apply: fw_int; apply: is_relkey_var.
- by move=> n p; rw /P1 compile_program_fast_ok.
- by move=> n p; rw /P2 compile_program_fast_ok.
- by have := test_accepts; rw /run_test.
Qed.

(** *** The hypotheses on the environment *)

Definition O_decl := Eval vm_compute in lookup_constructor Σ nat_ind 0.

Lemma masks : masks_ok Σ.
Proof.
case E: O_decl => [[[m o] c]|] //; move: (E); rw /O_decl => -[Em Eo Ec].
apply: (masks_ok_ctor Σ nat_ind 0 m o c); last by rw -Ec.
by split; [rw -E; vm_cast_no_check (@eq_refl _ O_decl) | rw -Eo].
Qed.

Lemma noncumul : noncumul_inds Σ.
Proof. apply: noncumul_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma ctors : ctors_bounded Σ.
Proof. apply: ctors_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma prims : prim_consts_wf Σ.
Proof. apply: prims_undeclared_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma table : prim_table_wf Σ.
Proof. exact: no_prims_wf. Qed.

Lemma rtbl1 ci : ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

Lemma rtbl2 ci : ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

Lemma f_typed : wf Σ -> Σ ;;; [] |- f_term : fun_type.
Proof.
move=> wfΣ; case E: f_decl => [d|] //; move: (E); rw /f_decl => -[Ed].
have Hd : declared_constant Σ f_kn d.
  apply: declared_constant_from_gen; rw /declared_constant_gen.
  by rw -Ed; vm_cast_no_check (@eq_refl _ (option_map ConstantDecl f_decl)).
have -> : fun_type = subst_instance [] (cst_type d) by rw -Ed.
by apply: (type_Const _ _ _ _ _ _ Hd); [constructor | rw -Ed].
Qed.

Lemma g_typed : wf Σ -> Σ ;;; [] |- g_term : fun_type.
Proof.
move=> wfΣ; case E: g_decl => [d|] //; move: (E); rw /g_decl => -[Ed].
have Hd : declared_constant Σ g_kn d.
  apply: declared_constant_from_gen; rw /declared_constant_gen.
  by rw -Ed; vm_cast_no_check (@eq_refl _ (option_map ConstantDecl g_decl)).
have -> : fun_type = subst_instance [] (cst_type d) by rw -Ed.
by apply: (type_Const _ _ _ _ _ _ Hd); [constructor | rw -Ed].
Qed.

(** *** The theorem *)

Theorem fix_sound : wf Σ -> rew_guard prim_rules ->
  ∥ pbηp Conv Σ [] f_term g_term ∥.
Proof.
move=> wfΣ HRG.
refine (vm_conv_sound_same_type Σ ge1 ge2 (dec cs ids [] []) Conv [] f_term g_term fun_type fun_type
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims rtbl1 rtbl2 table HRG (f_typed wfΣ) (g_typed wfΣ) _
  ran1 ran2 converted).
by reflexivity.
Qed.

End Fix.

(** ** A configuration of the Four Color Theorem

    The proof of the Four Color Theorem runs [check_reducible] on each of
    633 configurations with the VM, and expects [true]. The program here is
    this check on the first one, [cf001]. It computes the tree of the
    colorings of the boundary of the configuration that extend to it, closes
    it under Kempe chains, and checks that no coloring of the contracted
    configuration is left outside. The code is that of the real proof: the
    functions of the development and of MathComp, copied in Cf001.v, 176
    constants in one image of 19,704 words.

    Why this configuration: it is one of the smallest. The VM checks it in
    a millisecond, and the model of the VM, running in Rocq, in seconds
    (127,403 instructions). Most of the others take the VM from a tenth of a
    second to ten seconds, which is too long for the model.

    What is assumed is what [Ring] assumes: [wf Σ] and
    [rew_guard prim_rules]. All the
    data of the program are in [Set]: in [Σ], so are the types of the
    parameters of MathComp's functions ([set_levels]). *)
Module FourColor.

(** *** The program

    The opaque proofs are quoted without their bodies
    ([tmQuoteRecTransp _ false]): the VM does not look into them either, and
    makes accumulators of them. Two are in the code, [eqcP] and [eqnP]. The
    test is not a constant of the environment: the loader, not the run,
    would compute its value. *)
MetaRocq Run (Core.tmBind
  (Core.tmQuoteRecTransp (Cf001.check_reducible Cf001.cf001) false)
  (Core.tmDefinition "cf_q"%bs)).
MetaRocq Quote Definition bool_q := bool.

Definition Σ : global_env_ext := Eval vm_compute in
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext (set_levels cf_q.1))) : global_env, Monomorphic_ctx).

(** The names of [check_reducible] and [cf001]. *)
Definition names : kername * kername := Eval vm_compute in
  match cf_q.2 with
  | Ast.tApp (Ast.tConst f _) [Ast.tConst c _] => (f, c)
  | _ => ((MPfile [], ""%bs), (MPfile [], ""%bs))
  end.
Definition check_kn : kername := Eval vm_compute in names.1.
Definition cf_kn : kername := Eval vm_compute in names.2.
Definition cf_term : term := tApp (tConst check_kn []) (tConst cf_kn []).

Definition bool_ind : inductive := Eval vm_compute in
  match bool_q with Ast.tInd i _ => i | _ => mkInd check_kn 0 end.
Definition true_term : term := tConstruct bool_ind 0 [].
Definition bool_term : term := tInd bool_ind [].

(** *** Compiling, loading and running *)

Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := Eval vm_compute in
  List.concat (List.map (fun d => match d.2 with
    | InductiveDecl m => mapi (fun i _ => mkInd d.1 i) (ind_bodies m)
    | _ => [] end) (declarations Σ)).
Definition ge0 : glob_env := genv cs ids [] [] 0 Σ.

Definition fuel : nat := 1000 * 1000.
Definition st0 : state := mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition lam1 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) cf_term).
Definition lam2 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) true_term).
Definition vals1 := Eval vm_compute in load_vals fuel ge0 tab lam1.
Definition vals2 := Eval vm_compute in load_vals fuel ge0 tab lam2.
Definition ge1 : glob_env := link_env ge0 tab vals1.
Definition ge2 : glob_env := link_env ge0 tab vals2.
Definition P1 : program := compile_program_fast ge1 lam1.
Definition P2 : program := compile_program_fast ge2 lam2.
(** The run on [cf_term] takes about 127000 steps, computed in two halves
    that each take less than 2 s: [mid1] after [half] steps, then [s1]. *)
Fixpoint run_steps (n : nat) T prog gd (s : state) : option state :=
  match n with
  | O => Some s
  | S n =>
      match Load.step_check T prog gd s with
      | Some (Continue s') => run_steps n T prog gd s'
      | _ => None
      end
  end.

Lemma run_table_steps n m T prog gd s s' : run_steps n T prog gd s = Some s' ->
  Load.run_table (n + m) T prog gd s = Load.run_table m T prog gd s'.
Proof.
elim: n s => [|n IH] s /=; first by case=> ->.
by case: Load.step_check => // -[s1|s1] //; apply: IH.
Qed.

Definition half : nat := 64 * 1000.
Definition mid1 : state := Eval vm_compute in
  get st0 (run_steps half (Load.code_table (pg_code P1) (pg_globals P1)) (pg_code P1) (pg_globals P1) st0).
Definition s1 : state := Eval vm_compute in
  get st0 (Load.run_table (fuel - half) (Load.code_table (pg_code P1) (pg_globals P1)) (pg_code P1) (pg_globals P1) mid1).
Definition s2 : state := Eval vm_compute in get st0 (Load.run_check fuel (pg_code P2) (pg_globals P2) st0).

(** The memory states that the loader builds (not computed). *)
Definition mem1 := Load.load_mem (accumulate_pos P1) fw (pg_globals P1) 0 (Vint 0).
Definition mem2 := Load.load_mem (accumulate_pos P2) fw (pg_globals P2) 0 (Vint 0).

Definition R1 : rside := mk_rside lam1 ak (accumulate_pos P1) fw mem1.1 (stop_pos P1) (popstop_pos P1).
Definition R2 : rside := mk_rside lam2 ak (accumulate_pos P2) fw mem2.1 (stop_pos P2) (popstop_pos P2).

Lemma univs : univs_bounded Σ.
Proof. apply: univs_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_cast_no_check (@eq_refl _ tab). Qed.

(** The checks of the linker and of the loader. *)
Lemma link1 : link_check_on P1 200 fuel ge0 tab vals1 0 lam1 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load1 : Load.load_check fw (pg_code P1) (pg_globals P1) (accumulate_pos P1) (Vint 0) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma link2 : link_check_on P2 200 fuel ge0 tab vals2 0 lam2 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load2 : Load.load_check fw (pg_code P2) (pg_globals P2) (accumulate_pos P2) (Vint 0) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(** The VM ran on both terms and returned [true], the integer 0. *)
Lemma run_mid1 : run_steps half (Load.code_table (pg_code P1) (pg_globals P1)) (pg_code P1) (pg_globals P1) st0 = Some mid1.
Proof. vm_cast_no_check (@eq_refl _ (Some mid1)). Qed.

Lemma run_end1 : Load.run_table (fuel - half) (Load.code_table (pg_code P1) (pg_globals P1)) (pg_code P1) (pg_globals P1) mid1 = Some s1.
Proof. vm_cast_no_check (@eq_refl _ (Some s1)). Qed.

Lemma run1 : Load.run_check fuel (pg_code P1) (pg_globals P1) st0 = Some s1.
Proof.
have -> : fuel = half + (fuel - half) by vm_cast_no_check (@eq_refl _ fuel).
by rw /Load.run_check (run_table_steps _ _ _ _ _ _ _ run_mid1) run_end1.
Qed.

Lemma ran1 : exists σ1 r m',
  vm_ran Σ ge1 (dec cs ids [] []) [] cf_term R1 mem1.2 σ1 r /\
  Repr.repr_val (accumulate_pos P1) fw m' (Model.st_heap σ1) (Vint 0) r.
Proof.
refine (vm_ran_check cs ids [] [] 0 Σ (UB := univs) ge1 P1 cf_term lam1 tab vals1 200 fuel 0 mem1.1 mem1.2 s1 (Vint 0)
  eq_refl _ tab_ok _ link1 load1 _ _ _ eq_refl).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam1)).
- exact: surjective_pairing.
- exact: run1.
- vm_cast_no_check (@eq_refl _ true).
Qed.

Lemma ran2 : exists σ1 r m',
  vm_ran Σ ge2 (dec cs ids [] []) [] true_term R2 mem2.2 σ1 r /\
  Repr.repr_val (accumulate_pos P2) fw m' (Model.st_heap σ1) (Vint 0) r.
Proof.
refine (vm_ran_check cs ids [] [] 0 Σ (UB := univs) ge2 P2 true_term lam2 tab vals2 200 fuel 0 mem2.1 mem2.2 s2 (Vint 0)
  eq_refl _ tab_ok _ link2 load2 _ _ _ eq_refl).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam2)).
- exact: surjective_pairing.
- vm_cast_no_check (@eq_refl _ (Some s2)).
- vm_cast_no_check (@eq_refl _ true).
Qed.

(** *** The hypotheses on the environment *)

Definition bool_decl := Eval vm_compute in lookup_constructor Σ bool_ind 0.

Lemma masks : masks_ok Σ.
Proof.
case E: bool_decl => [[[m o] c]|] //; move: (E); rw /bool_decl => -[Em Eo Ec].
apply: (masks_ok_ctor Σ bool_ind 0 m o c); last by rw -Ec.
by split; [rw -E; vm_cast_no_check (@eq_refl _ bool_decl) | rw -Eo].
Qed.

Lemma noncumul : noncumul_inds Σ.
Proof. apply: noncumul_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma ctors : ctors_bounded Σ.
Proof. apply: ctors_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma prims : prim_consts_wf Σ.
Proof. apply: prims_undeclared_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma table : prim_table_wf Σ.
Proof. exact: no_prims_wf. Qed.

Lemma rtbl1 ci : ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

Lemma rtbl2 ci : ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

(** *** Typing follows from the well-formedness of the environment

    [check_reducible : config -> bool] and [cf001 : config], from their
    declarations in [Σ]. *)

(** The type of a constant without universes, when it is [T]. *)
Definition type_is (kn : kername) (T : term) : bool :=
  match lookup_env Σ kn with
  | Some (ConstantDecl d) =>
      (cst_type d == T) && match cst_universes d with Monomorphic_ctx => true | _ => false end
  | _ => false
  end.

Lemma const_typed kn T : wf Σ -> type_is kn T -> Σ ;;; [] |- tConst kn [] : subst_instance [] T.
Proof.
move=> wfΣ; rw /type_is; case E: lookup_env => [[d|]|] // /andP [Ht Hu].
have <- : cst_type d = T by case: eqb_spec Ht.
have Hd : declared_constant Σ kn d by apply: declared_constant_from_gen.
apply: (type_Const _ _ _ _ _ _ Hd); first by constructor.
by move: Hu; case: cst_universes.
Qed.

(** The type of [check_reducible], as it is in its declaration. *)
Definition config_type : term := Eval vm_compute in
  match lookup_env Σ cf_kn with Some (ConstantDecl d) => cst_type d | _ => tRel 0 end.
Definition check_type : term := Eval vm_compute in
  match lookup_env Σ check_kn with Some (ConstantDecl d) => cst_type d | _ => tRel 0 end.

Lemma check_type_ok : type_is check_kn check_type.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma config_type_ok : type_is cf_kn config_type.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma cf_typed : wf Σ -> Σ ;;; [] |- cf_term : bool_term.
Proof.
move=> wfΣ.
have Hf := const_typed _ _ wfΣ check_type_ok.
have Hc := const_typed _ _ wfΣ config_type_ok.
exact: (PCUICValidity.type_App' Hf Hc).
Qed.

Lemma true_typed : wf Σ -> Σ ;;; [] |- true_term : bool_term.
Proof.
move=> wfΣ; case E: bool_decl => [[[m o] c]|] //; move: (E); rw /bool_decl => -[Em Eo Ec].
have Hd : declared_constructor Σ (bool_ind, 0) m o c.
  apply: declared_constructor_from_gen; apply: lookup_constructor_declared_gen.
  by rw -E; vm_cast_no_check (@eq_refl _ bool_decl).
have -> : bool_term = type_of_constructor m c (bool_ind, 0) [] by rw -Em -Ec.
by apply: (type_Construct _ _ _ _ _ _ _ _ _ Hd); [constructor | rw -Em].
Qed.

(** *** The theorem *)

Theorem cf001_sound : wf Σ -> rew_guard prim_rules ->
  ∥ pbηp Conv Σ [] cf_term true_term ∥.
Proof.
move=> wfΣ HRG.
have [σ11 [r1 [m1 [Hran1 Hr1]]]] := ran1.
have [σ12 [r2 [m2 [Hran2 Hr2]]]] := ran2.
refine (vm_conv_sound_same_type Σ ge1 ge2 (dec cs ids [] []) Conv [] cf_term true_term bool_term bool_term
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims rtbl1 rtbl2 table HRG (cf_typed wfΣ) (true_typed wfΣ) _
  Hran1 Hran2 _).
- by reflexivity.
- inversion Hr1; inversion Hr2; subst.
  by apply: c3_whd; [constructor | constructor | constructor].
Qed.

End FourColor.
