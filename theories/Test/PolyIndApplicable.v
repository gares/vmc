(** * The main theorems on a program with universe-polymorphic inductive types

    The program of [PolyInd] is quoted from Rocq by MetaRocq: two
    non-cumulative polymorphic inductive types, the list [plist@{u}] and the
    record [pbox@{u}] with a primitive projection [unbox], and polymorphic
    functions over them: the fixpoint [plen@{u}], the match [phd@{u}],
    [pfrom@{u v}], which builds a [pbox] of a [plist], and the type
    [PL@{u v} A := plist@{v} A], whose instance [[Var 1]] is neither closed
    nor that of [PL]: its code runs SUBSTINSTANCE ([runs_substinstance]).
    The terms compared are the bodies of monomorphic constants, which use
    them at the closed instances of the global levels [w] and [w'] and of
    [Set]:
    - [val_test := (phd@{w} 0 (pfrom@{Set w} nat (plen@{Set} [7; 8]))).(unbox)]
      and [2], and [plist@{w}] and [PL@{Set w}], of type
      [Type@{w} -> Type@{w}], for the theorem on two terms of the same type
      ([Top.vm_conv_sound_same_type]): [val_sound], [partial_sound];
    - [plist@{w} nat] and itself ([I_sound]), and [PL@{Set w} nat] and
      [plist@{w} nat] ([PL_sound]), for the theorem on two types
      ([Top.vm_conv_sound]).
    The test answers no for [plist@{w} nat] against [plist@{w'} nat] and
    [plist@{Set} nat] ([test_I_I'], [test_I_Set]); it is stuck when it is
    not told that [plist] is polymorphic ([test_needs_ipoly]).

    As in UnivApplicable.v, every hypothesis about the VM, the compiler, the
    loader and the conversion test is proved by computation; two are left,
    [wf Σ] and [rew_guard prim_rules]. SafeApplicable.v proves the
    precondition of the C loop on these runs, and WfCheck.v tests [wf Σ].
    [Cumul] shows that [noncumul_check] rejects an environment with a
    cumulative inductive type. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReduction PCUICSR PCUICCumulativitySpec
  PCUICUnivSubst.
From Stdlib Require Import ZArith List.
From VMC.Spec Require Import ConvEta CumulEta EtaInv PrimRed RewRules RewPrim RewMeta EtaDefs.
From VMC.Compile Require Import Emit FastEmit Bytegen SimCompile Link.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable VmInv Conv.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load Repr Exec.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import ConvL3Read Top Popstop VmCheck.
From VMC.Test Require ConvL3Check ConvL3Run.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations.

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance no_prims.

Module PolyInd.

(** ** The program *)

Polymorphic Inductive plist@{u} (A : Type@{u}) : Type@{u} := pnil | pcons (a : A) (l : plist A).
Arguments pnil {A}.
Arguments pcons {A} a l.
#[projections(primitive)] Polymorphic Record pbox@{u} (A : Type@{u}) : Type@{u} := mkbox { unbox : A }.
Arguments mkbox {A} unbox.
Arguments unbox {A} p.

Polymorphic Fixpoint plen@{u} {A : Type@{u}} (l : plist@{u} A) : nat :=
  match l with pnil => O | pcons _ l => S (plen l) end.
Polymorphic Definition phd@{u} {A : Type@{u}} (d : A) (l : plist@{u} A) : A :=
  match l with pnil => d | pcons a _ => a end.
Polymorphic Definition pfrom@{u v} (A : Type@{v}) (a : A) : pbox@{v} (plist@{v} A) := mkbox (pcons a pnil).
Polymorphic Definition PL@{u v} (A : Type@{v}) : Type@{v} := plist@{v} A.

Universes w w'.
Definition val_test : nat := phd@{w} 0 (pfrom@{Set w} nat (plen@{Set} (pcons 7 (pcons 8 pnil)))).(unbox).
Definition two : nat := 2.
Definition tI : Type@{w} := plist@{w} nat.
Definition tI' : Type@{w'} := plist@{w'} nat.
Definition tIS : Set := plist@{Set} nat.
Definition tPL : Type@{w} := PL@{Set w} nat.
Definition fI : Type@{w} -> Type@{w} := plist@{w}.
Definition fPL : Type@{w} -> Type@{w} := PL@{Set w}.

(** As in UnivApplicable.v, the environment is quoted from a term that
    uses the constants, without a tuple, and the types are bound by [fun]. *)
MetaRocq Quote Recursively Definition prog_q :=
  (let _ := val_test in let _ := two in
   fun (_ : tI) (_ : tI') (_ : tIS) (_ : tPL) (_ : fI nat) (_ : fPL nat) => tt).
MetaRocq Quote Definition val_q := val_test.
MetaRocq Quote Definition two_q := two.
MetaRocq Quote Definition tI_q := tI.
MetaRocq Quote Definition tI'_q := tI'.
MetaRocq Quote Definition tIS_q := tIS.
MetaRocq Quote Definition tPL_q := tPL.
MetaRocq Quote Definition fI_q := fI.
MetaRocq Quote Definition fPL_q := fPL.
MetaRocq Quote Definition nat_q := nat.
MetaRocq Quote Definition plist_q := plist.
MetaRocq Quote Definition pbox_q := pbox.

Definition Σ : global_env_ext := Eval vm_compute in
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext prog_q.1)) : global_env, Monomorphic_ctx).

Definition kn_of (t : Ast.term) : kername := match t with Ast.tConst k _ => k | _ => (MPfile [], ""%bs) end.
Definition ind_of (t : Ast.term) : inductive :=
  match t with Ast.tInd i _ => i | _ => mkInd (MPfile [], ""%bs) 0 end.
Definition decl_of (kn : kername) : option constant_body :=
  match lookup_env Σ kn with Some (ConstantDecl d) => Some d | _ => None end.
Definition body_of (o : option constant_body) : term :=
  match o with Some {| cst_body := Some b |} => b | _ => tRel 0 end.
Definition type_of (o : option constant_body) : term :=
  match o with Some d => cst_type d | _ => tRel 0 end.

Definition val_decl := Eval vm_compute in decl_of (kn_of val_q).
Definition two_decl := Eval vm_compute in decl_of (kn_of two_q).
Definition tI_decl := Eval vm_compute in decl_of (kn_of tI_q).
Definition tI'_decl := Eval vm_compute in decl_of (kn_of tI'_q).
Definition tIS_decl := Eval vm_compute in decl_of (kn_of tIS_q).
Definition tPL_decl := Eval vm_compute in decl_of (kn_of tPL_q).
Definition fI_decl := Eval vm_compute in decl_of (kn_of fI_q).
Definition fPL_decl := Eval vm_compute in decl_of (kn_of fPL_q).

Definition nat_i : inductive := Eval vm_compute in ind_of nat_q.
Definition plist_i : inductive := Eval vm_compute in ind_of plist_q.
Definition pbox_i : inductive := Eval vm_compute in ind_of pbox_q.

Definition level_of (u : Universe.t) : Level.t :=
  match LevelExprSet.elements u with [(l, _)] => l | _ => Level.lzero end.
Definition inst_level (o : option constant_body) : Level.t :=
  match body_of o with tApp (tInd _ [u]) _ => level_of u | _ => Level.lzero end.
Definition type_sort (o : option constant_body) : sort :=
  match type_of o with tSort s => s | _ => sProp end.

(** The global levels [w] and [w'], and the sort [Type@{w}]. *)
Definition lw : Level.t := Eval vm_compute in inst_level tI_decl.
Definition lw' : Level.t := Eval vm_compute in inst_level tI'_decl.
Definition s_w : sort := Eval vm_compute in type_sort tI_decl.
Definition s_w' : sort := Eval vm_compute in type_sort tI'_decl.
Definition s_set : sort := Eval vm_compute in type_sort tIS_decl.

Example levels_found : (negb (eqb lw Level.lzero) && negb (eqb lw' Level.lzero) && negb (eqb lw lw'))%bool = true.
Proof. by vm_compute. Qed.

(** The terms: the bodies of the monomorphic constants. *)
Definition t_v := Eval vm_compute in body_of val_decl.
Definition t_2 := Eval vm_compute in body_of two_decl.
Definition t_I := Eval vm_compute in body_of tI_decl.
Definition t_I' := Eval vm_compute in body_of tI'_decl.
Definition t_S := Eval vm_compute in body_of tIS_decl.
Definition t_PL := Eval vm_compute in body_of tPL_decl.
Definition t_fI := Eval vm_compute in body_of fI_decl.
Definition t_fPL := Eval vm_compute in body_of fPL_decl.

(** ** Compiling, loading and running *)

Definition M : nat := 40.
Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [nat_i; plist_i; pbox_i].
Definition ss : list sort := [s_w].
Definition us : list Level.t := [lw; lw'].
Definition ge0 : glob_env := genv cs ids ss us M Σ.
Definition D : odec := dec cs ids ss us.

Definition fuel : nat := 1000.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition env0 : value := Vint 0.

Definition lam_of (t : term) : lambda := get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) t).
Definition ge_of (vals : list (kername * value)) : glob_env := link_env ge0 tab vals.
Definition P_of (lam : lambda) vals : program := compile_program_fast (ge_of vals) lam.
Definition mem_of (lam : lambda) vals :=
  Load.load_mem (accumulate_pos (P_of lam vals)) fw (pg_globals (P_of lam vals)) M (Vint 0).
Definition fin_of (lam : lambda) vals (mem : Model.iroots * Model.state) : Model.state :=
  get mem.2 (Exec.exec_run (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals))) (accumulate_pos (P_of lam vals)) mem.1 fuel mem.2).
Definition R_of (lam : lambda) vals (mem : Model.iroots * Model.state) : rside :=
  mk_rside lam ak (accumulate_pos (P_of lam vals)) fw mem.1 (stop_pos (P_of lam vals))
    (popstop_pos (P_of lam vals)).

Definition lam_v : lambda := Eval vm_compute in lam_of t_v.
Definition vals_v := Eval vm_compute in load_vals fuel ge0 tab lam_v.
Definition mem_v := Eval vm_compute in mem_of lam_v vals_v.
Definition fin_v : Model.state := Eval vm_compute in fin_of lam_v vals_v mem_v.

Definition lam_2 : lambda := Eval vm_compute in lam_of t_2.
Definition vals_2 := Eval vm_compute in load_vals fuel ge0 tab lam_2.
Definition mem_2 := Eval vm_compute in mem_of lam_2 vals_2.
Definition fin_2 : Model.state := Eval vm_compute in fin_of lam_2 vals_2 mem_2.

Definition lam_I : lambda := Eval vm_compute in lam_of t_I.
Definition vals_I := Eval vm_compute in load_vals fuel ge0 tab lam_I.
Definition mem_I := Eval vm_compute in mem_of lam_I vals_I.
Definition fin_I : Model.state := Eval vm_compute in fin_of lam_I vals_I mem_I.

Definition lam_I' : lambda := Eval vm_compute in lam_of t_I'.
Definition vals_I' := Eval vm_compute in load_vals fuel ge0 tab lam_I'.
Definition mem_I' := Eval vm_compute in mem_of lam_I' vals_I'.
Definition fin_I' : Model.state := Eval vm_compute in fin_of lam_I' vals_I' mem_I'.

Definition lam_S : lambda := Eval vm_compute in lam_of t_S.
Definition vals_S := Eval vm_compute in load_vals fuel ge0 tab lam_S.
Definition mem_S := Eval vm_compute in mem_of lam_S vals_S.
Definition fin_S : Model.state := Eval vm_compute in fin_of lam_S vals_S mem_S.

Definition lam_PL : lambda := Eval vm_compute in lam_of t_PL.
Definition vals_PL := Eval vm_compute in load_vals fuel ge0 tab lam_PL.
Definition mem_PL := Eval vm_compute in mem_of lam_PL vals_PL.
Definition fin_PL : Model.state := Eval vm_compute in fin_of lam_PL vals_PL mem_PL.

Definition lam_fI : lambda := Eval vm_compute in lam_of t_fI.
Definition vals_fI := Eval vm_compute in load_vals fuel ge0 tab lam_fI.
Definition mem_fI := Eval vm_compute in mem_of lam_fI vals_fI.
Definition fin_fI : Model.state := Eval vm_compute in fin_of lam_fI vals_fI mem_fI.

Definition lam_fPL : lambda := Eval vm_compute in lam_of t_fPL.
Definition vals_fPL := Eval vm_compute in load_vals fuel ge0 tab lam_fPL.
Definition mem_fPL := Eval vm_compute in mem_of lam_fPL vals_fPL.
Definition fin_fPL : Model.state := Eval vm_compute in fin_of lam_fPL vals_fPL mem_fPL.

Ltac vm_eq := match goal with
  | |- is_true _ => vm_cast_no_check (@eq_refl _ true)
  | |- _ = ?b => vm_cast_no_check (@eq_refl _ b)
  end.

(** The translations of the terms, and of the compiled bodies. *)
Example lams_ok : List.forallb (fun t => if vm_lambda_of_term Σ (ctab_get tab) t is Some _ then true else false)
  [t_v; t_2; t_I; t_I'; t_S; t_PL; t_fI; t_fPL] = true.
Proof. vm_eq. Qed.

Lemma univs : univs_bounded Σ.
Proof. apply: univs_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_eq. Qed.

Example links_ok : List.forallb link_ok (links tab) = true.
Proof. vm_eq. Qed.

(** The run of [PL@{Set w} nat] executes SUBSTINSTANCE once, for the
    instance of [plist] in the body of [PL]. *)
Fixpoint count_op (op : Z) (P : program) (gdp : Model.iroots) (n : nat) (σ : Model.state) : nat :=
  match n with
  | O => 0
  | S n =>
      let k := if Model.operand (pg_code P) (Model.st_pc σ) is Some o then (o =? op)%Z else false in
      match Exec.exec_step (pg_code P) (Machine.clit (pg_code P)) (accumulate_pos P) gdp σ with
      | Some σ1 => (if k then 1 else 0) + count_op op P gdp n σ1
      | None => 0
      end
  end.

Example runs_substinstance :
  count_op (Z.of_nat (Opcodes.opcode_number Opcodes.SUBSTINSTANCE)) (P_of lam_PL vals_PL) mem_PL.1 fuel mem_PL.2
  = 1.
Proof. vm_eq. Qed.

(** ** The runs *)

Lemma ran_of t lam vals mem fin :
  vm_lambda_of_term Σ (ctab_get tab) t = Some lam ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    (Vint 0) = true ->
  mem_of lam vals = mem ->
  Exec.exec_run (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals))) (accumulate_pos (P_of lam vals)) mem.1 fuel mem.2 = Some fin ->
  vm_ran Σ (ge_of vals) D [] t (R_of lam vals mem) mem.2 fin (Model.st_accu fin).
Proof.
move=> Ht Hl Hld Hm Hr.
refine (vm_ran_exec cs ids ss us M Σ (UB := univs) (ge_of vals) (P_of lam vals) t lam tab vals 200 fuel M mem.1 mem.2 fin
  eq_refl _ tab_ok Ht Hl Hld _ Hr).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Ltac ran := apply: ran_of; vm_eq.

Lemma ran_v : vm_ran Σ (ge_of vals_v) D [] t_v (R_of lam_v vals_v mem_v) mem_v.2 fin_v (Model.st_accu fin_v).
Proof. ran. Qed.
Lemma ran_2 : vm_ran Σ (ge_of vals_2) D [] t_2 (R_of lam_2 vals_2 mem_2) mem_2.2 fin_2 (Model.st_accu fin_2).
Proof. ran. Qed.
Lemma ran_I : vm_ran Σ (ge_of vals_I) D [] t_I (R_of lam_I vals_I mem_I) mem_I.2 fin_I (Model.st_accu fin_I).
Proof. ran. Qed.
Lemma ran_I' : vm_ran Σ (ge_of vals_I') D [] t_I' (R_of lam_I' vals_I' mem_I') mem_I'.2 fin_I' (Model.st_accu fin_I').
Proof. ran. Qed.
Lemma ran_S : vm_ran Σ (ge_of vals_S) D [] t_S (R_of lam_S vals_S mem_S) mem_S.2 fin_S (Model.st_accu fin_S).
Proof. ran. Qed.
Lemma ran_PL : vm_ran Σ (ge_of vals_PL) D [] t_PL (R_of lam_PL vals_PL mem_PL) mem_PL.2 fin_PL (Model.st_accu fin_PL).
Proof. ran. Qed.
Lemma ran_fI : vm_ran Σ (ge_of vals_fI) D [] t_fI (R_of lam_fI vals_fI mem_fI) mem_fI.2 fin_fI (Model.st_accu fin_fI).
Proof. ran. Qed.
Lemma ran_fPL : vm_ran Σ (ge_of vals_fPL) D [] t_fPL (R_of lam_fPL vals_fPL mem_fPL) mem_fPL.2 fin_fPL
  (Model.st_accu fin_fPL).
Proof. ran. Qed.

(** The value [2] of the machine. *)
Fixpoint nat_val (n : nat) : value := if n is S n then Vblock 1 [nat_val n] else Vint 0.

(** The checked run of the abstract machine on [val_test] computes [2],
    and the word that the memory-level machine returns represents it. *)
Lemma val_is_2 : exists σ1 r m',
  vm_ran Σ (ge_of vals_v) D [] t_v (R_of lam_v vals_v mem_v) mem_v.2 σ1 r /\
  Repr.repr_val (accumulate_pos (P_of lam_v vals_v)) fw m' (Model.st_heap σ1) (nat_val 2) r.
Proof.
set s := Load.run_check fuel (pg_code (P_of lam_v vals_v)) (pg_globals (P_of lam_v vals_v))
  (mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil).
have Hs : s = Some (get (mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil) s) by vm_eq.
refine (vm_ran_check cs ids ss us M Σ (UB := univs) (ge_of vals_v) (P_of lam_v vals_v) t_v lam_v tab vals_v 200 fuel M
  mem_v.1 mem_v.2 _ (nat_val 2) eq_refl _ tab_ok _ _ _ _ Hs _ _).
- exact: compile_program_fast_ok.
- vm_eq.
- vm_eq.
- vm_eq.
- by rw -surjective_pairing; vm_eq.
- vm_eq.
- vm_eq.
Qed.

(** ** The conversion test

    [poly] tells the polymorphic constants and [ipoly] the polymorphic
    inductive types, whose instances the test compares. *)
Definition poly (kn : kername) : bool :=
  match lookup_env Σ kn with
  | Some (ConstantDecl {| cst_universes := Polymorphic_ctx _ |}) => true
  | _ => false
  end.
Definition ipoly (ind : inductive) : bool :=
  match lookup_env Σ (inductive_mind ind) with
  | Some (InductiveDecl {| ind_universes := Polymorphic_ctx _ |}) => true
  | _ => false
  end.

Definition relw (n : nat) : Model.word := fw (4 * n).

Definition run_test_with (ip : inductive -> bool) (pb : conv_pb) lam1 vals1 mem1 (fin1 : Model.state)
    lam2 vals2 mem2 (fin2 : Model.state) : ConvL3Check.verdict :=
  ConvL3Run.conv3_run_inst D relw (rs_side (ge_of vals1) (R_of lam1 vals1 mem1))
    (rs_side (ge_of vals2) (R_of lam2 vals2 mem2)) (makeaccu_pos (P_of lam1 vals1))
    (makeaccu_pos (P_of lam2 vals2)) poly ip 100 fuel pb 0
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).
Definition run_test := run_test_with ipoly.

(** Unfolding [run_test] before [conv3_run_inst] keeps the kernel from
    running the checker on variables. *)
Strategy expand [run_test run_test_with].

Lemma converted pb lam1 vals1 mem1 fin1 lam2 vals2 mem2 fin2 :
  run_test pb lam1 vals1 mem1 fin1 lam2 vals2 mem2 fin2 = ConvL3Check.VConv ->
  conv3 (compare_sort Σ) D (rs_side (ge_of vals1) (R_of lam1 vals1 mem1))
    (rs_side (ge_of vals2) (R_of lam2 vals2 mem2)) pb 0
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).
Proof.
move=> H; apply: (ConvL3Run.conv3_run_inst_sound _ D relw _ _ _ _ poly ipoly 100 fuel _ _ _ _ _ _ _ _ _ _ _ _ H).
- exact: ConvL3Run.sort_leb_sound.
- exact: dec_rel_mono.
- exact: dec_rel_int.
- by move=> n; exists (Z.of_nat (4 * n)); apply: fw_int; apply: is_relkey_var.
- by move=> n p; rw /P_of compile_program_fast_ok.
- by move=> n p; rw /P_of compile_program_fast_ok.
Qed.

Example test_val : run_test Conv lam_v vals_v mem_v fin_v lam_2 vals_2 mem_2 fin_2 = ConvL3Check.VConv.
Proof. vm_eq. Qed.
Example test_I : run_test Conv lam_I vals_I mem_I fin_I lam_I vals_I mem_I fin_I = ConvL3Check.VConv.
Proof. vm_eq. Qed.
Example test_PL : run_test Conv lam_PL vals_PL mem_PL fin_PL lam_I vals_I mem_I fin_I = ConvL3Check.VConv.
Proof. vm_eq. Qed.
Example test_partial : run_test Conv lam_fI vals_fI mem_fI fin_fI lam_fPL vals_fPL mem_fPL fin_fPL = ConvL3Check.VConv.
Proof. vm_eq. Qed.

(** The instances differ: [plist@{w} nat] and [plist@{w'} nat],
    [plist@{w} nat] and [plist@{Set} nat], also under [Cumul]. *)
Example test_I_I' : run_test Conv lam_I vals_I mem_I fin_I lam_I' vals_I' mem_I' fin_I' = ConvL3Check.VNot.
Proof. vm_eq. Qed.
Example test_I_Set : run_test Conv lam_I vals_I mem_I fin_I lam_S vals_S mem_S fin_S = ConvL3Check.VNot.
Proof. vm_eq. Qed.
Example test_Set_I_cumul : run_test Cumul lam_S vals_S mem_S fin_S lam_I vals_I mem_I fin_I = ConvL3Check.VNot.
Proof. vm_eq. Qed.

(** Without [ipoly], the reader does not expect an instance in the
    accumulator of [plist@{w}], and the test is stuck. *)
Example test_needs_ipoly :
  run_test_with (fun _ => false) Conv lam_I vals_I mem_I fin_I lam_I' vals_I' mem_I' fin_I'
  = ConvL3Check.VStuck (ConvL3Check.SRead (Model.WPtr 84%positive)).
Proof. vm_eq. Qed.

(** ** The hypotheses on the environment *)

Example env_checks : noncumul_check Σ.1 && ctors_check Σ.1 && prims_undeclared Σ.1 = true.
Proof. vm_eq. Qed.

Definition O_decl := Eval vm_compute in lookup_constructor Σ nat_i 0.

Lemma masks : masks_ok Σ.
Proof.
case E: O_decl => [[[m o] c]|] //; move: (E); rw /O_decl => -[Em Eo Ec].
apply: (masks_ok_ctor Σ nat_i 0 m o c); last by rw -Ec.
by split; [rw -E; vm_eq | rw -Eo].
Qed.

Lemma noncumul : noncumul_inds Σ.
Proof. apply: noncumul_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma ctors : ctors_bounded Σ.
Proof. apply: ctors_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma prims : prim_consts_wf Σ.
Proof. apply: prims_undeclared_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma table : prim_table_wf Σ.
Proof. exact: no_prims_wf. Qed.

Lemma rtbl vals ci : ge_rtbl (ge_of vals) (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

(** ** Typing follows from the well-formedness of the environment *)

Lemma body_typed kn d b T : wf Σ -> lookup_env Σ kn = Some (ConstantDecl d) ->
  cst_body d = Some b -> cst_type d = T -> cst_universes d = Monomorphic_ctx ->
  closedu 0 b -> closedu 0 T -> Σ ;;; [] |- b : T.
Proof.
move=> wfΣ E Eb <- Eu /(closedu_subst_instance []) Ib /(closedu_subst_instance []) IT.
have Hd : declared_constant Σ kn d by apply: declared_constant_from_gen.
apply: (subject_reduction Σ [] (tConst kn []) b _ wfΣ).
- by rw -IT; apply: (type_Const _ _ _ _ _ _ Hd); [constructor | rw Eu].
- by apply: red1_red; rw -Ib; exact: (red_delta Σ [] kn d b Hd [] Eb).
Qed.

Definition cb_of (o : option constant_body) : constant_body :=
  get {| cst_type := tRel 0; cst_body := None; cst_universes := Monomorphic_ctx; cst_relevance := Relevant |} o.

Ltac typed d q := intros; apply: (body_typed (kn_of q) (cb_of d)); (assumption || vm_eq).

Definition nat_t : term := tInd nat_i [].
(** [Type@{w} -> Type@{w}], the type of [plist@{w}] and of [PL@{Set w}]. *)
Definition f_T : term := Eval vm_compute in type_of fI_decl.

Example same_f_T : type_of fPL_decl = f_T.
Proof. vm_eq. Qed.

Lemma typed_v : wf Σ -> Σ ;;; [] |- t_v : nat_t.
Proof. typed val_decl val_q. Qed.
Lemma typed_2 : wf Σ -> Σ ;;; [] |- t_2 : nat_t.
Proof. typed two_decl two_q. Qed.
Lemma typed_I : wf Σ -> Σ ;;; [] |- t_I : tSort s_w.
Proof. typed tI_decl tI_q. Qed.
Lemma typed_I' : wf Σ -> Σ ;;; [] |- t_I' : tSort s_w'.
Proof. typed tI'_decl tI'_q. Qed.
Lemma typed_S : wf Σ -> Σ ;;; [] |- t_S : tSort s_set.
Proof. typed tIS_decl tIS_q. Qed.
Lemma typed_PL : wf Σ -> Σ ;;; [] |- t_PL : tSort s_w.
Proof. typed tPL_decl tPL_q. Qed.
Lemma typed_fI : wf Σ -> Σ ;;; [] |- t_fI : f_T.
Proof. typed fI_decl fI_q. Qed.
Lemma typed_fPL : wf Σ -> Σ ;;; [] |- t_fPL : f_T.
Proof. typed fPL_decl fPL_q. Qed.

(** ** The theorems *)

Theorem val_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_v t_2 ∥.
Proof.
move=> wfΣ HRG.
refine (vm_conv_sound_same_type Σ (ge_of vals_v) (ge_of vals_2) D Conv [] t_v t_2
  nat_t nat_t _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG
  (typed_v wfΣ) (typed_2 wfΣ) _ ran_v ran_2 (converted _ _ _ _ _ _ _ _ _ test_val)).
by reflexivity.
Qed.

Theorem partial_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_fI t_fPL ∥.
Proof.
move=> wfΣ HRG.
refine (vm_conv_sound_same_type Σ (ge_of vals_fI) (ge_of vals_fPL) D Conv [] t_fI t_fPL
  f_T f_T _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG
  (typed_fI wfΣ) (typed_fPL wfΣ) _ ran_fI ran_fPL (converted _ _ _ _ _ _ _ _ _ test_partial)).
by reflexivity.
Qed.

Theorem I_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_I t_I ∥.
Proof.
move=> wfΣ HRG.
exact: (vm_conv_sound Σ (ge_of vals_I) (ge_of vals_I) D Conv [] t_I t_I s_w s_w
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG (typed_I wfΣ) (typed_I wfΣ)
  ran_I ran_I (converted _ _ _ _ _ _ _ _ _ test_I)).
Qed.

Theorem PL_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_PL t_I ∥.
Proof.
move=> wfΣ HRG.
exact: (vm_conv_sound Σ (ge_of vals_PL) (ge_of vals_I) D Conv [] t_PL t_I s_w s_w
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG (typed_PL wfΣ) (typed_I wfΣ)
  ran_PL ran_I (converted _ _ _ _ _ _ _ _ _ test_PL)).
Qed.

End PolyInd.

(** A cumulative inductive type in the environment: [noncumul_check]
    rejects it, and accepts the same type declared non-cumulative. *)
Module Cumul.
#[universes(cumulative)] Polymorphic Inductive cbox@{u} (A : Type@{u}) : Type@{u} := cmk (a : A).
#[universes(cumulative=no)] Polymorphic Inductive nbox@{u} (A : Type@{u}) : Type@{u} := nmk (a : A).
MetaRocq Quote Recursively Definition cbox_q := cbox.
MetaRocq Quote Recursively Definition nbox_q := nbox.

Definition Σc : global_env := Eval vm_compute in PCUICProgram.trans_env_env (TemplateToPCUIC.trans_global_env cbox_q.1).
Definition Σn : global_env := Eval vm_compute in PCUICProgram.trans_env_env (TemplateToPCUIC.trans_global_env nbox_q.1).

Example cumul_rejected : noncumul_check Σc = false.
Proof. by vm_compute. Qed.
Example noncumul_accepted : noncumul_check Σn = true.
Proof. by vm_compute. Qed.
End Cumul.
