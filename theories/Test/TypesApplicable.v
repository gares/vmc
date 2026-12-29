(** * The hypotheses of the top theorem hold of two types with variables

    TopApplicable.v applies [Top.vm_conv_sound_same_type] to closed terms, for
    the problem [Conv]. This file applies [Top.vm_conv_sound], the theorem
    for two types, as the kernel calls the VM to check a cast: for the
    problem [Cumul], in a context with two variables, [P : nat -> Set] and
    [n : nat]. The types are
    - [P (2 + n) -> P (n + 2) -> Set] and
    - [P (S (S n)) -> P (n + (1 + 1)) -> Type@{u}].

    What the VM has to do:
    - [2 + n] computes to [S (S n)], by the fixpoint of [Nat.add];
    - [n + 2] is stuck: its value is the accumulator of this fixpoint,
      blocked on the variable [n]. To compare it with that of [n + (1 + 1)],
      the test compares the two fixpoints under their binders;
    - [P] and [n] are in the machine environment, as accumulators. They are
      in both results, and the test compares their levels;
    - the sorts at the end, [Set] and [Type@{u}], are related by cumulativity
      and are not convertible ([types_not_conv]). The test for [Conv] answers
      no ([test_conv]).

    As in TopApplicable.v, every hypothesis about the VM, the compiler, the
    loader and the conversion test is proved by computation
    ([VmCheck.vm_ran_exec_open], [ConvL3Run.conv3_run]), and so is the
    condition [prim_consts_wf] on the primitive types, registered but not
    declared ([VmCheck.prims_undeclared_ok]); the empty table of primitive
    operations agrees with any environment ([PrimRed.no_prims_wf]). Two
    hypotheses are left, [wf Σ] and [rew_guard prim_rules]. The typing of
    both types follows from [wf Σ]. The environment is used as MetaRocq
    quotes it: it declares one universe level, [u], and no constraint.
    WfCheck.v checks that Rocq's kernel accepts it, and SafeApplicable.v
    proves that the runs start from states that satisfy the precondition
    of the C loop. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReduction PCUICSR PCUICCumulativitySpec
  PCUICUnivSubst PCUICInversion PCUICConversion PCUICValidity PCUICArities PCUICWellScopedCumulativity.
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

(** ** The two types *)

Universe u.
Definition T1 (P : nat -> Set) (n : nat) : Type@{u+1} := P (2 + n) -> P (n + 2) -> Set.
Definition T2 (P : nat -> Set) (n : nat) : Type@{u+1} := P (S (S n)) -> P (n + (1 + 1)) -> Type@{u}.

MetaRocq Quote Recursively Definition types_q := (forall P n, T1 P n -> T2 P n).
MetaRocq Quote Definition T1_q := T1.
MetaRocq Quote Definition T2_q := T2.
MetaRocq Quote Definition nat_q := nat.
MetaRocq Quote Definition type_q := Type@{u}.

Definition Σ : global_env_ext := Eval vm_compute in
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext types_q.1)) : global_env, Monomorphic_ctx).

Definition kn_of (t : Ast.term) : kername := match t with Ast.tConst k _ => k | _ => (MPfile [], ""%bs) end.
Definition T1_kn : kername := Eval vm_compute in kn_of T1_q.
Definition T2_kn : kername := Eval vm_compute in kn_of T2_q.
Definition nat_ind : inductive := Eval vm_compute in
  match nat_q with Ast.tInd i _ => i | _ => mkInd T1_kn 0 end.

(** The sorts [Set] and [Type@{u}]. *)
Definition set_s : sort := sType (Universe.of_level Level.lzero).
Definition u_s : sort := Eval vm_compute in match type_q with Ast.tSort s => s | _ => set_s end.

(** The bodies of [T1] and [T2] are [fun P n => t1] and [fun P n => t2]:
    the context [Γ] and the types [t1] and [t2] are read there. *)
Definition decl_of (kn : kername) : option constant_body :=
  match lookup_env Σ kn with Some (ConstantDecl d) => Some d | _ => None end.
Definition T1_decl : option constant_body := Eval vm_compute in decl_of T1_kn.
Definition T2_decl : option constant_body := Eval vm_compute in decl_of T2_kn.

Definition open_body (o : option constant_body) : context * term :=
  match o with
  | Some {| cst_body := Some (tLambda na1 A1 (tLambda na2 A2 t)) |} => ([vass na2 A2; vass na1 A1], t)
  | _ => ([], tRel 0)
  end.
Definition Γ : context := Eval vm_compute in (open_body T1_decl).1.
Definition t1 : term := Eval vm_compute in (open_body T1_decl).2.
Definition t2 : term := Eval vm_compute in (open_body T2_decl).2.

(** The sort of both types, [Type@{u+1}]. *)
Definition s_types : sort := Eval vm_compute in
  match T1_decl with
  | Some {| cst_type := tProd _ _ (tProd _ _ (tSort s)) |} => s
  | _ => set_s
  end.

(** ** Compiling, loading and running *)

Definition M : nat := 40.
Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [nat_ind].
Definition ss : list sort := [set_s; u_s].
Definition ge0 : glob_env := genv cs ids ss [] M Σ.
Definition D : odec := dec cs ids ss [].

Definition fuel : nat := 1000.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition lam1 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) t1).
Definition lam2 : lambda := Eval vm_compute in get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) t2).
Definition vals1 := Eval vm_compute in load_vals fuel ge0 tab lam1.
Definition vals2 := Eval vm_compute in load_vals fuel ge0 tab lam2.
Definition ge1 : glob_env := link_env ge0 tab vals1.
Definition ge2 : glob_env := link_env ge0 tab vals2.
Definition P1 : program := compile_program_fast ge1 lam1.
Definition P2 : program := compile_program_fast ge2 lam2.

(** The machine environments: the accumulators of the variables. *)
Definition env1 : value := Eval vm_compute in fv_env #|Γ| (pg_fv P1).
Definition env2 : value := Eval vm_compute in fv_env #|Γ| (pg_fv P2).

(** The memory states before and after the runs. *)
Definition mem1 := Eval vm_compute in Load.load_mem (accumulate_pos P1) fw (pg_globals P1) M env1.
Definition mem2 := Eval vm_compute in Load.load_mem (accumulate_pos P2) fw (pg_globals P2) M env2.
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

(** Both programs have the two variables free: [P], of index 2, and [n], of
    index 1. *)
Example fvs : pg_fv P1 = [FVrel 2; FVrel 1] /\ pg_fv P2 = [FVrel 2; FVrel 1].
Proof. vm_cast_no_check (conj (@eq_refl _ [FVrel 2; FVrel 1]) (@eq_refl _ [FVrel 2; FVrel 1])). Qed.

(** The checks of the linker and of the loader. *)
Lemma link1 : link_check_on P1 200 fuel ge0 tab vals1 #|Γ| lam1 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load1 : Load.load_check fw (pg_code P1) (pg_globals P1) (accumulate_pos P1) env1 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma link2 : link_check_on P2 200 fuel ge0 tab vals2 #|Γ| lam2 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

Lemma load2 : Load.load_check fw (pg_code P2) (pg_globals P2) (accumulate_pos P2) env2 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(** The free variables are in the machine environments. *)
Lemma fv1 : Slice.fv_loaded ge1 ak [] lam1 (rel_env #|Γ|) env1.
Proof.
have -> : env1 = fv_env #|Γ| (pg_fv (compile_program ge1 lam1)).
  by rw -(compile_program_fast_ok ge1 lam1); vm_cast_no_check (@eq_refl _ env1).
by apply: fv_loaded_env; exact: (link_check_on_wf _ _ _ _ _ _ _ _ link1).
Qed.

Lemma fv2 : Slice.fv_loaded ge2 ak [] lam2 (rel_env #|Γ|) env2.
Proof.
have -> : env2 = fv_env #|Γ| (pg_fv (compile_program ge2 lam2)).
  by rw -(compile_program_fast_ok ge2 lam2); vm_cast_no_check (@eq_refl _ env2).
by apply: fv_loaded_env; exact: (link_check_on_wf _ _ _ _ _ _ _ _ link2).
Qed.

(** The VM ran on both types and returned two products, blocks of tag 0. *)
Lemma ran1 : vm_ran Σ ge1 D Γ t1 R1 mem1.2 fin1 (Model.st_accu fin1).
Proof.
refine (vm_ran_exec_open cs ids ss [] M Σ (UB := univs) ge1 P1 Γ t1 lam1 tab vals1 200 fuel M env1 mem1.1 mem1.2 fin1
  eq_refl _ tab_ok _ link1 fv1 load1 _ _).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam1)).
- vm_cast_no_check (@eq_refl _ mem1).
- vm_cast_no_check (@eq_refl _ (Some fin1)).
Qed.

Lemma ran2 : vm_ran Σ ge2 D Γ t2 R2 mem2.2 fin2 (Model.st_accu fin2).
Proof.
refine (vm_ran_exec_open cs ids ss [] M Σ (UB := univs) ge2 P2 Γ t2 lam2 tab vals2 200 fuel M env2 mem2.1 mem2.2 fin2
  eq_refl _ tab_ok _ link2 fv2 load2 _ _).
- exact: compile_program_fast_ok.
- vm_cast_no_check (@eq_refl _ (Some lam2)).
- vm_cast_no_check (@eq_refl _ mem2).
- vm_cast_no_check (@eq_refl _ (Some fin2)).
Qed.

(** ** The conversion test *)

(** The payload of a fresh variable: the integer key of its level. *)
Definition relw (n : nat) : Model.word := fw (4 * n).

(** The test on the two results for the problem [pb], from the level
    [#|Γ|], with the decoder [D] and the MAKEACCU fragments at the positions
    [ma1] and [ma2]. *)
Definition run_test (D : odec) (pb : conv_pb) (ma1 ma2 : nat -> option Z) : ConvL3Check.verdict :=
  ConvL3Run.conv3_run D relw (rs_side ge1 R1) (rs_side ge2 R2) ma1 ma2 100 fuel pb #|Γ|
    (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).

(** The test for [Cumul] accepts the two types. *)
Example test_cumul : run_test D Cumul (makeaccu_pos P1) (makeaccu_pos P2) = ConvL3Check.VConv.
Proof. vm_cast_no_check (@eq_refl _ ConvL3Check.VConv). Qed.

(** The test for [Conv] answers no, because of the sorts. *)
Example test_conv : run_test D Conv (makeaccu_pos P1) (makeaccu_pos P2) = ConvL3Check.VNot.
Proof. vm_cast_no_check (@eq_refl _ ConvL3Check.VNot). Qed.

(** It reads the levels of [P] and [n]: it is stuck with a decoder that
    does not know the level of one of them. *)
Definition dec_without (l : nat) : odec :=
  mk_odec (fun h w => if dec_rel D h w is Some n then if n =? l then None else Some n else None)
    (dec_const D) (dec_ind D) (dec_sort D) (dec_level D).

Example test_needs_variables :
  List.map (fun l => run_test (dec_without l) Cumul (makeaccu_pos P1) (makeaccu_pos P2)) [0; 1] =
  [ConvL3Check.VStuck ConvL3Check.SDec; ConvL3Check.VStuck ConvL3Check.SDec].
Proof.
vm_cast_no_check (@eq_refl _ [ConvL3Check.VStuck ConvL3Check.SDec; ConvL3Check.VStuck ConvL3Check.SDec]).
Qed.

(** It compares the fixpoint of [Nat.add] under its binder: the levels 0 and
    1 are [P] and [n], the level 2 is the argument of the product, and the
    function is the level 3. *)
Example test_needs_makeaccu :
  run_test D Cumul (fun n => if n is 3 then None else makeaccu_pos P1 n) (makeaccu_pos P2) =
  ConvL3Check.VStuck ConvL3Check.SOracle.
Proof. vm_cast_no_check (@eq_refl _ (ConvL3Check.VStuck ConvL3Check.SOracle)). Qed.

Lemma converted : conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) Cumul #|Γ|
  (Model.st_heap fin1) (Model.st_accu fin1) (Model.st_heap fin2) (Model.st_accu fin2).
Proof.
apply: (ConvL3Run.conv3_run_sound _ _ relw _ _ (makeaccu_pos P1) (makeaccu_pos P2) 100 fuel).
- exact: ConvL3Run.sort_leb_sound.
- exact: dec_rel_mono.
- exact: dec_rel_int.
- by move=> n; exists (Z.of_nat (4 * n)); apply: fw_int; apply: is_relkey_var.
- by move=> n p; rw /P1 compile_program_fast_ok.
- by move=> n p; rw /P2 compile_program_fast_ok.
- by have := test_cumul; rw /run_test.
Qed.

(** ** The hypotheses on the environment *)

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

(** ** Typing follows from the well-formedness of the environment

    The bodies of [T1] and [T2] have the types in their declarations, and an
    abstraction that has a product type has a body of the type after the
    product. *)

Lemma lam_body_typed (wfΣ : wf Σ) Δ na A b B :
  Σ ;;; Δ |- tLambda na A b : tProd na A B -> Σ ;;; Δ ,, vass na A |- b : B.
Proof.
move=> H; have [_ HB] := isType_tProd (validity H).
have [B' [HA [Hb Hc]]] := inversion_Lambda Σ wfΣ H.
have [_ _ HBB] := ws_cumul_pb_Prod_Prod_inv Hc.
exact: type_ws_cumul_pb Hb HB HBB.
Qed.

Lemma open_typed kn d na1 A1 na2 A2 t s
    (b := tLambda na1 A1 (tLambda na2 A2 t)) (T := tProd na1 A1 (tProd na2 A2 (tSort s))) :
  wf Σ -> lookup_env Σ kn = Some (ConstantDecl d) ->
  cst_body d = Some b -> cst_type d = T -> cst_universes d = Monomorphic_ctx ->
  closedu 0 b -> closedu 0 T ->
  Σ ;;; [vass na2 A2; vass na1 A1] |- t : tSort s.
Proof.
move=> wfΣ E Eb ET Eu /(closedu_subst_instance []) Ib /(closedu_subst_instance []) IT.
have Hd : declared_constant Σ kn d by apply: declared_constant_from_gen.
have H : Σ ;;; [] |- b : T.
{ apply: (subject_reduction Σ [] (tConst kn []) b T wfΣ).
  - by rw -IT -ET; apply: (type_Const _ _ _ _ _ _ Hd); [constructor | rw Eu].
  - by apply: red1_red; rw -Ib; exact: (red_delta Σ [] kn d b Hd [] Eb). }
exact: (lam_body_typed wfΣ _ _ _ _ _ (lam_body_typed wfΣ _ _ _ _ _ H)).
Qed.

Lemma t1_typed : wf Σ -> Σ ;;; Γ |- t1 : tSort s_types.
Proof.
move=> wfΣ; case E: T1_decl => [d|] //; move: (E); rw /T1_decl => -[Ed].
by apply: (open_typed T1_kn d _ _ _ _ _ _ wfΣ); rw -?Ed.
Qed.

Lemma t2_typed : wf Σ -> Σ ;;; Γ |- t2 : tSort s_types.
Proof.
move=> wfΣ; case E: T2_decl => [d|] //; move: (E); rw /T2_decl => -[Ed].
by apply: (open_typed T2_kn d _ _ _ _ _ _ wfΣ); rw -?Ed.
Qed.

(** ** The theorem *)

Theorem types_sound : wf Σ -> rew_guard prim_rules ->
  ∥ pbηp Cumul Σ Γ t1 t2 ∥.
Proof.
move=> wfΣ HRG.
exact: (vm_conv_sound Σ ge1 ge2 D Cumul Γ t1 t2 s_types s_types
  _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims rtbl1 rtbl2 table HRG (t1_typed wfΣ) (t2_typed wfΣ)
  ran1 ran2 converted).
Qed.

(** ** The two types are not convertible

    For MetaRocq's conversion, without eta: the codomains would be
    convertible, and [Type@{u}] is above [Set] for any value of [u]. *)

Lemma sorts_not_conv : ~ compare_sort Σ Conv set_s u_s.
Proof.
set v := {| valuation_mono := fun _ => 1%positive; valuation_poly := fun _ => 0 |}.
have Hv : satisfies v (global_ext_constraints Σ) by move=> c Hc; vm_compute in Hc; inversion Hc.
by move=> /(_ v Hv).
Qed.

Theorem types_not_conv : wf Σ -> ~ ∥ Σ ;;; Γ ⊢ t1 = t2 ∥.
Proof.
move=> wfΣ [H].
have [_ _ H1] := ws_cumul_pb_Prod_Prod_inv H.
have [_ _ H2] := ws_cumul_pb_Prod_Prod_inv H1.
exact: sorts_not_conv (ws_cumul_pb_Sort_inv _ H2).
Qed.
