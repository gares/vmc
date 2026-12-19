(** * The hypotheses of the top theorem hold of real programs

    [Top.vm_conv_sound] is of no use for a program that does not satisfy its
    hypotheses, and its proof does not show whether one does. Each module
    of this file applies the theorem to a program of a real development,
    quoted by MetaRocq with everything that it uses, and to [true]: this is
    what a proof by reflection asks of the VM. Every hypothesis about the
    VM, the compiler, the loader and the conversion test is proved, by
    computation (Main/VmCheck.v). Two hypotheses are left:
    - [wf Σ]: MetaRocq takes the guard condition of fixpoints as an axiom
      ([guard_checking]), so it cannot be proved for an environment with
      fixpoints. The typing of both terms follows from it;
    - [eta_inv Σ], an assumption of the theorem (Spec/EtaInv.v).

    Programs: [Ring], the normaliser of the [ring] tactic. *)

From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReduction PCUICSR PCUICCumulativitySpec.
From Stdlib Require Import ZArith Ring_polynom List.
From VMC.Spec Require Import ConvEta CumulEta EtaInv.
From VMC.Compile Require Import Emit Bytegen SimCompile Link.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable VmInv Conv.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import ConvL3Read Top Popstop VmCheck.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

#[local] Existing Instance default_checker_flags.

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
Definition ge0 : glob_env := genv cs ids Σ.

Definition fuel : nat := 1000 * 200.
Definition st0 : state := mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition lam1 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) ring_term).
Definition lam2 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) true_term).
Definition vals1 := Eval vm_compute in load_vals fuel ge0 tab lam1.
Definition vals2 := Eval vm_compute in load_vals fuel ge0 tab lam2.
Definition ge1 : glob_env := link_env ge0 tab vals1.
Definition ge2 : glob_env := link_env ge0 tab vals2.
Definition P1 : program := Eval vm_compute in compile_program ge1 lam1.
Definition P2 : program := Eval vm_compute in compile_program ge2 lam2.
Definition s1 : state := Eval vm_compute in get st0 (Load.run_check fuel (pg_code P1) (pg_globals P1) st0).
Definition s2 : state := Eval vm_compute in get st0 (Load.run_check fuel (pg_code P2) (pg_globals P2) st0).

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_cast_no_check (@eq_refl _ tab). Qed.

(** The VM ran on both terms and returned [true], the integer 0. *)
Lemma ran1 : exists gdp σ0 σ1 r m',
  vm_ran Σ ge1 (dec cs ids) [] ring_term
    (mk_rside lam1 ak (accumulate_pos P1) fw gdp (stop_pos P1) (popstop_pos P1)) σ0 σ1 r /\
  Repr.repr_val (accumulate_pos P1) fw m' (Model.st_heap σ1) (Vint 0) r.
Proof.
refine (vm_ran_check cs ids Σ ge1 P1 ring_term lam1 tab vals1 200 fuel s1 (Vint 0)
  eq_refl _ tab_ok _ _ _ _ eq_refl).
- vm_cast_no_check (@eq_refl _ P1).
- vm_cast_no_check (@eq_refl _ (Some lam1)).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ (Some s1)).
Qed.

Lemma ran2 : exists gdp σ0 σ1 r m',
  vm_ran Σ ge2 (dec cs ids) [] true_term
    (mk_rside lam2 ak (accumulate_pos P2) fw gdp (stop_pos P2) (popstop_pos P2)) σ0 σ1 r /\
  Repr.repr_val (accumulate_pos P2) fw m' (Model.st_heap σ1) (Vint 0) r.
Proof.
refine (vm_ran_check cs ids Σ ge2 P2 true_term lam2 tab vals2 200 fuel s2 (Vint 0)
  eq_refl _ tab_ok _ _ _ _ eq_refl).
- vm_cast_no_check (@eq_refl _ P2).
- vm_cast_no_check (@eq_refl _ (Some lam2)).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ true).
- vm_cast_no_check (@eq_refl _ (Some s2)).
Qed.

(** *** The hypotheses on the environment *)

Definition bool_decl := Eval vm_compute in lookup_constructor Σ bool_ind 0.

Lemma masks : masks_ok Σ.
Proof.
case E: bool_decl => [[[m o] c]|] //; move: (E); rw /bool_decl => -[Em Eo Ec].
apply: (masks_ok_ctor Σ bool_ind 0 m o c); last by rw -Ec.
by split; [rw -E; vm_cast_no_check (@eq_refl _ bool_decl) | rw -Eo].
Qed.

Lemma mono : mono_inds Σ.
Proof. apply: mono_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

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

Theorem ring_sound : wf Σ -> eta_inv Σ -> ∥ pbη Conv Σ [] ring_term true_term ∥.
Proof.
move=> wfΣ Heta.
have [gdp1 [σ01 [σ11 [r1 [m1 [Hran1 Hr1]]]]]] := ran1.
have [gdp2 [σ02 [σ12 [r2 [m2 [Hran2 Hr2]]]]]] := ran2.
refine (vm_conv_sound_same_type Σ ge1 ge2 (dec cs ids) Conv [] ring_term true_term bool_term bool_term
  _ _ _ _ _ _ _ _ wfΣ masks mono Heta rtbl1 rtbl2 (ring_typed wfΣ) (true_typed wfΣ) _ Hran1 Hran2 _).
- by reflexivity.
- inversion Hr1; inversion Hr2; subst.
  by apply: c3_whd; [constructor | constructor | constructor].
Qed.

End Ring.
