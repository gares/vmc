(** * The main theorems on terms with universe variables

    The program of [Univ] (UnivApplicable.v), in the environment [Σv]
    whose universe context [Σv.2] declares two universe variables, as for
    the comparison of two terms of a polymorphic definition. In the main
    program ([Global] mode) the variables are constants, as in [Vconv],
    which compiles the two terms with [~uinstance:Global]:
    - [pA@{Var 0}] and itself ([A_sound]), and [pT@{Var 0}] and
      [Type@{Var 0}] ([T_sound]), for [Top.vm_conv_sound];
    - the test answers no for [pA@{Var 0}] against [pA@{Var 1}]
      ([test_A_A1]).
    [wf Σv] is [wf] of the environment [Σv.1] of [Univ], which WfCheck.v
    tests. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From Stdlib Require Import ZArith List.
From VMC.Spec Require Import ConvEta CumulEta EtaInv PrimRed RewRules RewPrim RewMeta EtaDefs.
From VMC.Compile Require Import Emit FastEmit Bytegen SimCompile Link.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable VmInv Conv.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load Repr Exec.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import ConvL3Read Top Popstop VmCheck.
From VMC.Test Require ConvL3Check ConvL3Run.
From VMC.Test Require Import UnivApplicable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations.

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance no_prims.

Module UnivVar.

(** ** The environment and the terms *)

Definition Σv : global_env_ext :=
  (Univ.Σ.1, Polymorphic_ctx ([nAnon; nAnon], UnivConstraintSet.empty)).

Definition kA : kername := Univ.kn_of Univ.pA_q.
Definition kT : kername := Univ.kn_of Univ.pT_q.
Definition var (n : nat) : Universe.t := Universe.of_level (Level.lvar n).

Definition t_A0 : term := tConst kA [var 0].
Definition t_A1 : term := tConst kA [var 1].
Definition t_T0 : term := tConst kT [var 0].
(** [Type@{Var 0}], the sort of the body of [pT]. *)
Definition t_W0 : term := tSort Univ.s_u.

(** ** Compiling, loading and running *)

Definition M : nat := 40.
Definition tab : ctab := Eval vm_compute in ctab_of Σv.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [Univ.nat_ind].
Definition ss : list sort := [Univ.s_u].
Definition us : list Level.t := [Level.lvar 0; Level.lvar 1].
Definition ge0 : glob_env := genv cs ids ss us M Σv.
Definition D : odec := dec cs ids ss us.

Definition fuel : nat := 1000.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition lam_of (t : term) : lambda := get (Lrel 0) (vm_lambda_of_term Σv (ctab_get tab) t).
Definition ge_of (vals : list (kername * value)) : glob_env := link_env ge0 tab vals.
Definition P_of (lam : lambda) vals : program := compile_program_fast (ge_of vals) lam.
Definition mem_of (lam : lambda) vals :=
  Load.load_mem (accumulate_pos (P_of lam vals)) fw (pg_globals (P_of lam vals)) M (Vint 0).
Definition fin_of (lam : lambda) vals (mem : Model.iroots * Model.state) : Model.state :=
  get mem.2 (Exec.exec_run (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals))) (accumulate_pos (P_of lam vals)) mem.1 fuel mem.2).
Definition R_of (lam : lambda) vals (mem : Model.iroots * Model.state) : rside :=
  mk_rside lam ak (accumulate_pos (P_of lam vals)) fw mem.1 (stop_pos (P_of lam vals))
    (popstop_pos (P_of lam vals)).

Definition lam_A0 : lambda := Eval vm_compute in lam_of t_A0.
Definition vals_A0 := Eval vm_compute in load_vals fuel ge0 tab lam_A0.
Definition mem_A0 := Eval vm_compute in mem_of lam_A0 vals_A0.
Definition fin_A0 : Model.state := Eval vm_compute in fin_of lam_A0 vals_A0 mem_A0.

Definition lam_A1 : lambda := Eval vm_compute in lam_of t_A1.
Definition vals_A1 := Eval vm_compute in load_vals fuel ge0 tab lam_A1.
Definition mem_A1 := Eval vm_compute in mem_of lam_A1 vals_A1.
Definition fin_A1 : Model.state := Eval vm_compute in fin_of lam_A1 vals_A1 mem_A1.

Definition lam_T0 : lambda := Eval vm_compute in lam_of t_T0.
Definition vals_T0 := Eval vm_compute in load_vals fuel ge0 tab lam_T0.
Definition mem_T0 := Eval vm_compute in mem_of lam_T0 vals_T0.
Definition fin_T0 : Model.state := Eval vm_compute in fin_of lam_T0 vals_T0 mem_T0.

Definition lam_W0 : lambda := Eval vm_compute in lam_of t_W0.
Definition vals_W0 := Eval vm_compute in load_vals fuel ge0 tab lam_W0.
Definition mem_W0 := Eval vm_compute in mem_of lam_W0 vals_W0.
Definition fin_W0 : Model.state := Eval vm_compute in fin_of lam_W0 vals_W0 mem_W0.

Ltac vm_eq := match goal with
  | |- is_true _ => vm_cast_no_check (@eq_refl _ true)
  | |- _ = ?b => vm_cast_no_check (@eq_refl _ b)
  end.

Lemma univs : univs_bounded Σv.
Proof. apply: univs_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma tab_ok : ctab_of Σv = tab.
Proof. vm_eq. Qed.

(** The lambda code of [pA@{Var 0}] has an open instance. *)
Example lam_A0_open : lam_A0 = Lconst kA [Level.lvar 0].
Proof. vm_eq. Qed.

Lemma ran_of t lam vals mem fin :
  vm_lambda_of_term Σv (ctab_get tab) t = Some lam ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    (Vint 0) = true ->
  mem_of lam vals = mem ->
  Exec.exec_run (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals))) (accumulate_pos (P_of lam vals)) mem.1 fuel mem.2 = Some fin ->
  vm_ran Σv (ge_of vals) D [] t (R_of lam vals mem) mem.2 fin (Model.st_accu fin).
Proof.
move=> Ht Hl Hld Hm Hr.
refine (vm_ran_exec cs ids ss us M Σv (UB := univs) (ge_of vals) (P_of lam vals) t lam tab vals 200 fuel M mem.1 mem.2 fin
  eq_refl _ tab_ok Ht Hl Hld _ Hr).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Ltac ran := apply: ran_of; vm_eq.

Lemma ran_A0 : vm_ran Σv (ge_of vals_A0) D [] t_A0 (R_of lam_A0 vals_A0 mem_A0) mem_A0.2 fin_A0 (Model.st_accu fin_A0).
Proof. ran. Qed.
Lemma ran_T0 : vm_ran Σv (ge_of vals_T0) D [] t_T0 (R_of lam_T0 vals_T0 mem_T0) mem_T0.2 fin_T0 (Model.st_accu fin_T0).
Proof. ran. Qed.
Lemma ran_W0 : vm_ran Σv (ge_of vals_W0) D [] t_W0 (R_of lam_W0 vals_W0 mem_W0) mem_W0.2 fin_W0 (Model.st_accu fin_W0).
Proof. ran. Qed.

(** ** The conversion test *)

Definition poly (kn : kername) : bool :=
  match lookup_env Σv kn with
  | Some (ConstantDecl {| cst_universes := Polymorphic_ctx _ |}) => true
  | _ => false
  end.

Definition relw (n : nat) : Model.word := fw (4 * n).

Definition run_test (pb : conv_pb) lam1 vals1 mem1 (fin1 : Model.state) lam2 vals2 mem2
    (fin2 : Model.state) : ConvL3Check.verdict :=
  ConvL3Run.conv3_run_inst D relw (rs_side (ge_of vals1) (R_of lam1 vals1 mem1))
    (rs_side (ge_of vals2) (R_of lam2 vals2 mem2)) (makeaccu_pos (P_of lam1 vals1))
    (makeaccu_pos (P_of lam2 vals2)) poly (fun _ => false) 100 fuel pb 0
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).

Strategy expand [run_test].

Lemma converted pb lam1 vals1 mem1 fin1 lam2 vals2 mem2 fin2 :
  run_test pb lam1 vals1 mem1 fin1 lam2 vals2 mem2 fin2 = ConvL3Check.VConv ->
  conv3 (compare_sort Σv) D (rs_side (ge_of vals1) (R_of lam1 vals1 mem1))
    (rs_side (ge_of vals2) (R_of lam2 vals2 mem2)) pb 0
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).
Proof.
move=> H; apply: (ConvL3Run.conv3_run_inst_sound _ D relw _ _ _ _ poly (fun _ => false) 100 fuel _ _ _ _ _ _ _ _ _ _ _ _ H).
- exact: ConvL3Run.sort_leb_sound.
- exact: dec_rel_mono.
- exact: dec_rel_int.
- by move=> n; exists (Z.of_nat (4 * n)); apply: fw_int; apply: is_relkey_var.
- by move=> n p; rw /P_of compile_program_fast_ok.
- by move=> n p; rw /P_of compile_program_fast_ok.
Qed.

Example test_A : run_test Conv lam_A0 vals_A0 mem_A0 fin_A0 lam_A0 vals_A0 mem_A0 fin_A0 = ConvL3Check.VConv.
Proof. vm_eq. Qed.
Example test_T : run_test Conv lam_T0 vals_T0 mem_T0 fin_T0 lam_W0 vals_W0 mem_W0 fin_W0 = ConvL3Check.VConv.
Proof. vm_eq. Qed.
Example test_A_A1 : run_test Conv lam_A0 vals_A0 mem_A0 fin_A0 lam_A1 vals_A1 mem_A1 fin_A1 = ConvL3Check.VNot.
Proof. vm_eq. Qed.


(** ** Typing *)

Definition sort_of (t : term) : sort := match t with tSort s => s | _ => sProp end.
Definition dA : constant_body := Univ.cb_of (Univ.decl_of kA).
Definition dT : constant_body := Univ.cb_of (Univ.decl_of kT).
Definition s_A0 : sort := Eval vm_compute in sort_of (cst_type dA)@[[var 0]].
Definition s_T0 : sort := Eval vm_compute in sort_of (cst_type dT)@[[var 0]].

Lemma typed_const kn u d s : lookup_env Σv kn = Some (ConstantDecl d) ->
  consistent_instance_ext Σv (cst_universes d) u -> (cst_type d)@[u] = tSort s ->
  Σv ;;; [] |- tConst kn u : tSort s.
Proof.
move=> Hl Hc E; rw -E.
by apply: type_Const; [constructor | exact: declared_constant_from_gen | exact: Hc].
Qed.

Ltac typed_poly d :=
  apply: (typed_const _ _ d); [vm_eq | by vm_compute; split; [reflexivity|split; [reflexivity|]] | vm_eq].

Lemma typed_A0 : Σv ;;; [] |- t_A0 : tSort s_A0.
Proof. typed_poly dA. Qed.
Lemma typed_T0 : Σv ;;; [] |- t_T0 : tSort s_T0.
Proof. typed_poly dT. Qed.

Lemma typed_W0 : Σv ;;; [] |- t_W0 : tSort (Sort.super Univ.s_u).
Proof.
apply: type_Sort; first by constructor.
vm_compute.
move=> x /SetoidList.InA_cons [->|/SetoidList.InA_nil []] /=.
by apply: LevelSet.Raw.InRight; apply: LevelSet.Raw.InRight; apply: LevelSet.Raw.IsRoot.
Qed.

(** ** The hypotheses on the environment *)

Lemma masks : masks_ok Σv.
Proof. exact: Univ.masks. Qed.

Lemma noncumul : noncumul_inds Σv.
Proof. apply: noncumul_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma ctors : ctors_bounded Σv.
Proof. apply: ctors_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma prims : prim_consts_wf Σv.
Proof. apply: prims_undeclared_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma table : prim_table_wf Σv.
Proof. exact: no_prims_wf. Qed.

Lemma rtbl vals ci : ge_rtbl (ge_of vals) (ci_ind ci) = Conv.rtbl Σv ci.
Proof. by []. Qed.

(** ** The theorems *)

Theorem A_sound : wf Σv -> rew_guard prim_rules -> ∥ pbηp Conv Σv [] t_A0 t_A0 ∥.
Proof.
move=> wfΣ HRG.
exact: (vm_conv_sound Σv (ge_of vals_A0) (ge_of vals_A0) D Conv [] t_A0 t_A0 s_A0 s_A0
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG typed_A0 typed_A0
  ran_A0 ran_A0 (converted _ _ _ _ _ _ _ _ _ test_A)).
Qed.

Theorem T_sound : wf Σv -> rew_guard prim_rules -> ∥ pbηp Conv Σv [] t_T0 t_W0 ∥.
Proof.
move=> wfΣ HRG.
exact: (vm_conv_sound Σv (ge_of vals_T0) (ge_of vals_W0) D Conv [] t_T0 t_W0 s_T0 (Sort.super Univ.s_u)
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG typed_T0 typed_W0
  ran_T0 ran_W0 (converted _ _ _ _ _ _ _ _ _ test_T)).
Qed.

End UnivVar.
