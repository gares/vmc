(** * The main theorems on a program with universe-polymorphic constants

    The program of [Univ] is quoted from Rocq by MetaRocq: polymorphic
    constants over monomorphic data, [pid@{u}], [twice@{u}], and
    [swap@{u v}], whose body calls [twice@{v}] and [pid@{v}]: their instance
    [[Var 1]] is neither closed nor that of [swap], so its code runs
    SUBSTINSTANCE ([runs_substinstance]). Also [pT@{u} := Type@{u}], a sort
    built from the instance, and an axiom [pA@{u}]. The terms compared are
    the bodies of monomorphic constants, which use them at the closed
    instances of the global levels [w] and [w'] and of [Set]:
    - [val_test := twice@{w} nat S (swap@{Set w} nat S (pid@{Set} nat O))]
      and [4], for the theorem on two terms of the same type
      ([Top.vm_conv_sound_same_type]): [val_sound];
    - [pA@{w}] and itself ([A_sound]), and [pT@{w}] and [Type@{w}]
      ([T_sound]), for the theorem on two types ([Top.vm_conv_sound]).
    The test answers no for [pA@{w}] against [pA@{Set}] and [pA@{w'}]
    ([test_A_Set], [test_A_A']). The decoder reads the levels listed in
    [us]: [NoLevels] shows that two unlisted global levels have the same
    word, and that the test is then stuck on [pA@{w}] against [pA@{w'}].

    As in TopApplicable.v, every hypothesis about the VM, the compiler, the
    loader and the conversion test is proved by computation
    ([VmCheck.vm_ran_exec], [ConvL3Run.conv3_run_inst]); two are left,
    [wf Σ] and [rew_guard prim_rules]. SafeApplicable.v proves the
    precondition of the C loop on these runs. WfCheck.v tests [wf Σ]: Rocq's
    kernel accepts the declarations of this environment, as it is quoted,
    the polymorphic constants included. *)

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

Module Univ.

(** ** The program *)

Polymorphic Definition pid@{u} (A : Type@{u}) (x : A) : A := x.
Polymorphic Definition twice@{u} (A : Type@{u}) (f : A -> A) (x : A) : A := f (f x).
Polymorphic Definition swap@{u v} (A : Type@{v}) (f : A -> A) (x : A) : A :=
  twice@{v} A (pid@{v} (A -> A) f) x.
Polymorphic Definition pT@{u} : Type@{u+1} := Type@{u}.
Polymorphic Axiom pA@{u} : Type@{u}.

Universes w w'.
Definition val_test : nat := twice@{w} nat S (swap@{Set w} nat S (pid@{Set} nat O)).
Definition four : nat := 4.
Definition tA : Type@{w} := pA@{w}.
Definition tA_set : Set := pA@{Set}.
Definition tA' : Type@{w'} := pA@{w'}.
Definition tT : Type@{w+1} := pT@{w}.
Definition tW : Type@{w+1} := Type@{w}.

(** The environment is quoted from a term that uses the seven constants,
    not from a tuple: a tuple brings the template-polymorphic [prod], whose
    levels the quoted environment does not declare. The types are bound by
    [fun], not [let], whose type [Type@{w+1}] would become a new level. *)
MetaRocq Quote Recursively Definition prog_q :=
  (let _ := val_test in let _ := four in fun (_ : tA) (_ : tA_set) (_ : tA') (_ : tT) (_ : tW) => tt).
MetaRocq Quote Definition val_q := val_test.
MetaRocq Quote Definition four_q := four.
MetaRocq Quote Definition tA_q := tA.
MetaRocq Quote Definition tA_set_q := tA_set.
MetaRocq Quote Definition tA'_q := tA'.
MetaRocq Quote Definition tT_q := tT.
MetaRocq Quote Definition tW_q := tW.
MetaRocq Quote Definition pT_q := pT.
MetaRocq Quote Definition pA_q := pA.
MetaRocq Quote Definition nat_q := nat.

Definition Σ : global_env_ext := Eval vm_compute in
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext prog_q.1)) : global_env, Monomorphic_ctx).

Definition kn_of (t : Ast.term) : kername := match t with Ast.tConst k _ => k | _ => (MPfile [], ""%bs) end.
Definition decl_of (kn : kername) : option constant_body :=
  match lookup_env Σ kn with Some (ConstantDecl d) => Some d | _ => None end.
Definition body_of (o : option constant_body) : term :=
  match o with Some {| cst_body := Some b |} => b | _ => tRel 0 end.
Definition type_of (o : option constant_body) : term :=
  match o with Some d => cst_type d | _ => tRel 0 end.

Definition val_decl := Eval vm_compute in decl_of (kn_of val_q).
Definition four_decl := Eval vm_compute in decl_of (kn_of four_q).
Definition tA_decl := Eval vm_compute in decl_of (kn_of tA_q).
Definition tA_set_decl := Eval vm_compute in decl_of (kn_of tA_set_q).
Definition tA'_decl := Eval vm_compute in decl_of (kn_of tA'_q).
Definition tT_decl := Eval vm_compute in decl_of (kn_of tT_q).
Definition tW_decl := Eval vm_compute in decl_of (kn_of tW_q).
Definition pT_decl := Eval vm_compute in decl_of (kn_of pT_q).

Definition nat_ind : inductive := Eval vm_compute in
  match nat_q with Ast.tInd i _ => i | _ => mkInd (kn_of val_q) 0 end.

Definition level_of (u : Universe.t) : Level.t :=
  match LevelExprSet.elements u with [(l, _)] => l | _ => Level.lzero end.
Definition inst_level (o : option constant_body) : Level.t :=
  match body_of o with tConst _ [u] => level_of u | _ => Level.lzero end.
Definition body_sort (o : option constant_body) : sort :=
  match body_of o with tSort s => s | _ => sProp end.

(** The global levels [w] and [w'], the sort [Type@{w}] and the sort
    [Type@{u}] of the body of [pT]. *)
Definition lw : Level.t := Eval vm_compute in inst_level tA_decl.
Definition lw' : Level.t := Eval vm_compute in inst_level tA'_decl.
Definition s_w : sort := Eval vm_compute in body_sort tW_decl.
Definition s_u : sort := Eval vm_compute in body_sort pT_decl.

(** The terms: the bodies of the monomorphic constants. *)
Definition t_v := Eval vm_compute in body_of val_decl.
Definition t_4 := Eval vm_compute in body_of four_decl.
Definition t_A := Eval vm_compute in body_of tA_decl.
Definition t_S := Eval vm_compute in body_of tA_set_decl.
Definition t_A' := Eval vm_compute in body_of tA'_decl.
Definition t_T := Eval vm_compute in body_of tT_decl.
Definition t_W := Eval vm_compute in body_of tW_decl.

(** The value [4] of the machine. *)
Fixpoint nat_val (n : nat) : value := if n is S n then Vblock 1 [nat_val n] else Vint 0.

(** ** Compiling, loading and running

    Each side is compiled and linked against [ge0], loaded ([mem_]) and run
    by the memory-level machine as a function ([fin_]). *)

Definition M : nat := 40.
Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [nat_ind].
Definition ss : list sort := [s_u; s_w].
Definition us : list Level.t := [lw; lw'].
Definition ge0 : glob_env := genv cs ids ss us M Σ.
Definition D : odec := dec cs ids ss us.

Definition fuel : nat := 1000.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

(** The machine environment of a closed term. *)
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

Definition lam_4 : lambda := Eval vm_compute in lam_of t_4.
Definition vals_4 := Eval vm_compute in load_vals fuel ge0 tab lam_4.
Definition mem_4 := Eval vm_compute in mem_of lam_4 vals_4.
Definition fin_4 : Model.state := Eval vm_compute in fin_of lam_4 vals_4 mem_4.

Definition lam_A : lambda := Eval vm_compute in lam_of t_A.
Definition vals_A := Eval vm_compute in load_vals fuel ge0 tab lam_A.
Definition mem_A := Eval vm_compute in mem_of lam_A vals_A.
Definition fin_A : Model.state := Eval vm_compute in fin_of lam_A vals_A mem_A.

Definition lam_S : lambda := Eval vm_compute in lam_of t_S.
Definition vals_S := Eval vm_compute in load_vals fuel ge0 tab lam_S.
Definition mem_S := Eval vm_compute in mem_of lam_S vals_S.
Definition fin_S : Model.state := Eval vm_compute in fin_of lam_S vals_S mem_S.

Definition lam_A' : lambda := Eval vm_compute in lam_of t_A'.
Definition vals_A' := Eval vm_compute in load_vals fuel ge0 tab lam_A'.
Definition mem_A' := Eval vm_compute in mem_of lam_A' vals_A'.
Definition fin_A' : Model.state := Eval vm_compute in fin_of lam_A' vals_A' mem_A'.

Definition lam_T : lambda := Eval vm_compute in lam_of t_T.
Definition vals_T := Eval vm_compute in load_vals fuel ge0 tab lam_T.
Definition mem_T := Eval vm_compute in mem_of lam_T vals_T.
Definition fin_T : Model.state := Eval vm_compute in fin_of lam_T vals_T mem_T.

Definition lam_W : lambda := Eval vm_compute in lam_of t_W.
Definition vals_W := Eval vm_compute in load_vals fuel ge0 tab lam_W.
Definition mem_W := Eval vm_compute in mem_of lam_W vals_W.
Definition fin_W : Model.state := Eval vm_compute in fin_of lam_W vals_W mem_W.

Ltac vm_eq := match goal with
  | |- is_true _ => vm_cast_no_check (@eq_refl _ true)
  | |- _ = ?b => vm_cast_no_check (@eq_refl _ b)
  end.

Lemma univs : univs_bounded Σ.
Proof. apply: univs_check_ok; vm_cast_no_check (@eq_refl _ true). Qed.

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_eq. Qed.

(** ** The checks on the environment and on the polymorphic bodies *)

Example env_checks : noncumul_check Σ.1 && ctors_check Σ.1 && prims_undeclared Σ.1 = true.
Proof. vm_eq. Qed.

(** The linked bodies: [twice], [pid], [swap] and [pT], polymorphic, and
    the seven monomorphic ones, which use them at closed instances. The linker
    accepts all of them. *)
Example links_ok :
  List.map (fun kb => (kb.1.2, link_ok kb)) (links tab) =
  [(Bound 1%nat, true); (Bound 1%nat, true); (Bound 2%nat, true); (Global, true);
   (Global, true); (Global, true); (Global, true); (Global, true); (Bound 1%nat, true);
   (Global, true); (Global, true)].
Proof. vm_eq. Qed.

(** The run of [val_test] executes SUBSTINSTANCE twice, for the instances
    of [twice] and [pid] in the body of [swap]. *)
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
  count_op (Z.of_nat (Opcodes.opcode_number Opcodes.SUBSTINSTANCE)) (P_of lam_v vals_v) mem_v.1 fuel mem_v.2
  = 2.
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
Lemma ran_4 : vm_ran Σ (ge_of vals_4) D [] t_4 (R_of lam_4 vals_4 mem_4) mem_4.2 fin_4 (Model.st_accu fin_4).
Proof. ran. Qed.
Lemma ran_A : vm_ran Σ (ge_of vals_A) D [] t_A (R_of lam_A vals_A mem_A) mem_A.2 fin_A (Model.st_accu fin_A).
Proof. ran. Qed.
Lemma ran_T : vm_ran Σ (ge_of vals_T) D [] t_T (R_of lam_T vals_T mem_T) mem_T.2 fin_T (Model.st_accu fin_T).
Proof. ran. Qed.
Lemma ran_W : vm_ran Σ (ge_of vals_W) D [] t_W (R_of lam_W vals_W mem_W) mem_W.2 fin_W (Model.st_accu fin_W).
Proof. ran. Qed.

(** The checked run of the abstract machine on [val_test] computes [4],
    and the word that the memory-level machine returns represents it. *)
Lemma val_is_4 : exists σ1 r m',
  vm_ran Σ (ge_of vals_v) D [] t_v (R_of lam_v vals_v mem_v) mem_v.2 σ1 r /\
  Repr.repr_val (accumulate_pos (P_of lam_v vals_v)) fw m' (Model.st_heap σ1) (nat_val 4) r.
Proof.
set s := Load.run_check fuel (pg_code (P_of lam_v vals_v)) (pg_globals (P_of lam_v vals_v))
  (mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil).
have Hs : s = Some (get (mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil) s) by vm_eq.
refine (vm_ran_check cs ids ss us M Σ (UB := univs) (ge_of vals_v) (P_of lam_v vals_v) t_v lam_v tab vals_v 200 fuel M
  mem_v.1 mem_v.2 _ (nat_val 4) eq_refl _ tab_ok _ _ _ _ Hs _ _).
- exact: compile_program_fast_ok.
- vm_eq.
- vm_eq.
- vm_eq.
- by rw -surjective_pairing; vm_eq.
- vm_eq.
- vm_eq.
Qed.

(** ** The conversion test

    [poly] tells the polymorphic constants, whose instances the test
    compares. *)
Definition poly (kn : kername) : bool :=
  match lookup_env Σ kn with
  | Some (ConstantDecl {| cst_universes := Polymorphic_ctx _ |}) => true
  | _ => false
  end.

(** The payload of a fresh variable: the integer key of its level. *)
Definition relw (n : nat) : Model.word := fw (4 * n).

Definition run_test (D : odec) (pb : conv_pb) lam1 vals1 mem1 (fin1 : Model.state) lam2 vals2 mem2
    (fin2 : Model.state) : ConvL3Check.verdict :=
  ConvL3Run.conv3_run_inst D relw (rs_side (ge_of vals1) (R_of lam1 vals1 mem1))
    (rs_side (ge_of vals2) (R_of lam2 vals2 mem2)) (makeaccu_pos (P_of lam1 vals1))
    (makeaccu_pos (P_of lam2 vals2)) poly (fun _ => false) 100 fuel pb 0
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).

(** Unfolding [run_test] before [conv3_run_inst] keeps the kernel from
    running the checker on variables. *)
Strategy expand [run_test].

Lemma converted pb lam1 vals1 mem1 fin1 lam2 vals2 mem2 fin2 :
  run_test D pb lam1 vals1 mem1 fin1 lam2 vals2 mem2 fin2 = ConvL3Check.VConv ->
  conv3 (compare_sort Σ) D (rs_side (ge_of vals1) (R_of lam1 vals1 mem1))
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

(** [val_test] and [4]; [pA@{w}] and itself; [pT@{w}], whose value is the
    sort of the body of [pT] at the instance [w], and [Type@{w}]. *)
Example test_val : run_test D Conv lam_v vals_v mem_v fin_v lam_4 vals_4 mem_4 fin_4 = ConvL3Check.VConv.
Proof. vm_eq. Qed.
Example test_A : run_test D Conv lam_A vals_A mem_A fin_A lam_A vals_A mem_A fin_A = ConvL3Check.VConv.
Proof. vm_eq. Qed.
Example test_T : run_test D Conv lam_T vals_T mem_T fin_T lam_W vals_W mem_W fin_W = ConvL3Check.VConv.
Proof. vm_eq. Qed.

(** The instances differ: [pA@{w}] and [pA@{Set}], [pA@{w}] and [pA@{w'}]. *)
Example test_A_Set : run_test D Conv lam_A vals_A mem_A fin_A lam_S vals_S mem_S fin_S = ConvL3Check.VNot.
Proof. vm_eq. Qed.
Example test_A_A' : run_test D Conv lam_A vals_A mem_A fin_A lam_A' vals_A' mem_A' fin_A' = ConvL3Check.VNot.
Proof. vm_eq. Qed.

(** Two global levels that [us] does not list have the same words: the key
    [junk]. Compiled with [us = []], the runs of [pA@{w}] and [pA@{w'}]
    return accumulators of [pA] whose instances hold the same words; the
    decoder reads neither level, and the test is stuck instead of answering that they are
    convertible. *)
Module NoLevels.
Definition ge0n : glob_env := genv cs ids ss [] M Σ.
Definition Dn : odec := dec cs ids ss [].

Example same_word : level_val ge0n lw = level_val ge0n lw' /\
  level_val ge0n lw = glob_level (Vforeign junk) (Vforeign junk).
Proof. by split. Qed.

(** With [us], the two words differ. *)
Example distinct_words : level_val ge0 lw <> level_val ge0 lw'.
Proof. done. Qed.

Definition P_n (lam : lambda) vals : program := compile_program_fast (link_env ge0n tab vals) lam.
Definition fin_n (lam : lambda) : Model.state :=
  let vals := load_vals fuel ge0n tab lam in
  let P := P_n lam vals in
  let mem := Load.load_mem (accumulate_pos P) fw (pg_globals P) M (Vint 0) in
  get mem.2 (Exec.exec_run (pg_code P) (Machine.clit (pg_code P)) (accumulate_pos P) mem.1 fuel mem.2).

Definition vals_A := Eval vm_compute in load_vals fuel ge0n tab lam_A.
Definition vals_A' := Eval vm_compute in load_vals fuel ge0n tab lam_A'.
Definition R_n (lam : lambda) vals : rside :=
  let P := P_n lam vals in
  mk_rside lam ak (accumulate_pos P) fw (Load.load_mem (accumulate_pos P) fw (pg_globals P) M (Vint 0)).1
    (stop_pos P) (popstop_pos P).

Example test_stuck :
  ConvL3Run.conv3_run_inst Dn relw (rs_side (link_env ge0n tab vals_A) (R_n lam_A vals_A))
    (rs_side (link_env ge0n tab vals_A') (R_n lam_A' vals_A')) (makeaccu_pos (P_n lam_A vals_A))
    (makeaccu_pos (P_n lam_A' vals_A')) poly (fun _ => false) 100 fuel Conv 0
    (Model.st_heap (fin_n lam_A)) (Model.st_accu (fin_n lam_A))
    (Model.st_heap (fin_n lam_A')) (Model.st_accu (fin_n lam_A'))
  = ConvL3Check.VStuck ConvL3Check.SDec.
Proof. vm_eq. Qed.
End NoLevels.

(** ** The hypotheses on the environment *)

Definition O_decl := Eval vm_compute in lookup_constructor Σ nat_ind 0.

Lemma masks : masks_ok Σ.
Proof.
case E: O_decl => [[[m o] c]|] //; move: (E); rw /O_decl => -[Em Eo Ec].
apply: (masks_ok_ctor Σ nat_ind 0 m o c); last by rw -Ec.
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

Definition nat_t : term := tInd nat_ind [].
(** [Type@{w+1}], the type of [pT@{w}] and of [Type@{w}]. *)
Definition s_T : sort := Eval vm_compute in
  match type_of tT_decl with tSort s => s | _ => sProp end.

Lemma typed_v : wf Σ -> Σ ;;; [] |- t_v : nat_t.
Proof. typed val_decl val_q. Qed.
Lemma typed_4 : wf Σ -> Σ ;;; [] |- t_4 : nat_t.
Proof. typed four_decl four_q. Qed.
Lemma typed_A : wf Σ -> Σ ;;; [] |- t_A : tSort s_w.
Proof. typed tA_decl tA_q. Qed.
Lemma typed_T : wf Σ -> Σ ;;; [] |- t_T : tSort s_T.
Proof. typed tT_decl tT_q. Qed.
Lemma typed_W : wf Σ -> Σ ;;; [] |- t_W : tSort s_T.
Proof. typed tW_decl tW_q. Qed.

(** ** The theorems *)

Theorem val_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_v t_4 ∥.
Proof.
move=> wfΣ HRG.
refine (vm_conv_sound_same_type Σ (ge_of vals_v) (ge_of vals_4) D Conv [] t_v t_4
  nat_t nat_t _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG
  (typed_v wfΣ) (typed_4 wfΣ) _ ran_v ran_4 (converted _ _ _ _ _ _ _ _ _ test_val)).
by reflexivity.
Qed.

Theorem A_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_A t_A ∥.
Proof.
move=> wfΣ HRG.
exact: (vm_conv_sound Σ (ge_of vals_A) (ge_of vals_A) D Conv [] t_A t_A s_w s_w
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG (typed_A wfΣ) (typed_A wfΣ)
  ran_A ran_A (converted _ _ _ _ _ _ _ _ _ test_A)).
Qed.

Theorem T_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_T t_W ∥.
Proof.
move=> wfΣ HRG.
exact: (vm_conv_sound Σ (ge_of vals_T) (ge_of vals_W) D Conv [] t_T t_W s_T s_T
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG (typed_T wfΣ) (typed_W wfΣ)
  ran_T ran_W (converted _ _ _ _ _ _ _ _ _ test_T)).
Qed.

End Univ.
