(** * The main theorems applied to programs that call the operations on arrays

    Closed terms quoted by MetaRocq, with the table [ParrayApplicable.PT]
    of the six operations of [Corelib.Array.PrimArray], whose runs call
    the OCaml functions of the operations (CHECKCAMLCALL1, CHECKCAMLCALL2,
    CHECKCAMLCALL2_1, CHECKCAMLCALL3_1):
    - [blob_sound]: the literal of values [[| 0; 1; 2 | 0 |]] (a blob,
      then a call of [copy]) against [[| idn 0; idn 1; idn 2 | 0 |]]
      (built by MAKEBLOCK, then adopted);
    - [get_sound]: [get [| 1; 2 | 0 |] 1] against [2];
    - [set_sound]: [get (set [| 0; 1 | 0 |] 0 3) 0] against [3];
    - [make_sound]: [make 2 1] against [[| 1; 1 | 1 |]];
    - [length_sound]: [length [| 0; 1 | 0 |]] against the integer [2];
    - [default_sound]: [default [| 0 | 5 |]] against [5].
    [Top.vm_conv_sound_same_type] gives their conversion, and
    [VmSafe.vm_safe_check] the precondition of the C loop on the runs of
    the terms with operations ([safe_blob], [safe_get], [safe_set],
    [safe_make], [safe_length], [safe_default]). [safe_stuck]
    ([VmSafe.vm_safe_check_open]) is the same for [get a 0] in the context
    [a : array nat], where the call finds an accumulator and jumps to the
    code that builds the stuck application; its run is [ran_stuck]
    ([VmCheck.vm_ran_check_open]).

    The runs are those of the abstract machine ([Load.run_check]), and the
    conversion test accepts two words that represent the same data
    ([ParraySound.Arrays.conv_plain]). [Exec.exec_run] runs the programs on
    the memory too ([exec_runs]; [exec_blob], [exec_mk]: the run
    hypothesis by [VmCheck.vm_ran_exec]). The environment is built as in
    ParraySound.v ([SetUniv.anon_univs]); [prim_consts_wf] and
    [prim_table_wf] are proved from the declarations. Two hypotheses are
    left: [wf Σ] and [rew_guard prim_rules]. *)

From Corelib Require Import PrimInt63 PrimArray.

Module ParrayOpsProg.
Definition idn (n : nat) : nat := n.
Definition c_blob : array nat := [| 0; 1; 2 | 0 |].
Definition c_mk : array nat := [| idn 0; idn 1; idn 2 | 0 |].
Definition g_lit : nat := get [| 1; 2 | 0 |] 1.
Definition two : nat := 2.
Definition g_set : nat := get (set [| 0; 1 | 0 |] 0 3) 0.
Definition three : nat := 3.
Definition m_make : array nat := make 2 1.
Definition m_lit : array nat := [| 1; 1 | 1 |].
Definition l_len : int := length [| 0; 1 | 0 |].
Definition l_two : int := 2.
Definition d_def : nat := default [| 0 | 5 |].
Definition five : nat := 5.
Definition s_get : forall a : array nat, nat := fun a => get a 0.
End ParrayOpsProg.

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReduction PCUICSR PCUICCumulativitySpec
  PCUICUnivSubst PCUICProgram PCUICEquality PCUICInversion PCUICConversion PCUICValidity PCUICArities
  PCUICWellScopedCumulativity.
From Stdlib Require Import ZArith List Lia.
From VMC.Spec Require Import ArrOps PrimRed RewRules RewPrim RewMeta EtaDefs RewMetaSRAll.
From VMC.Compile Require Import Emit FastEmit Bytegen Link Static.
From VMC.Compile Require StaticSyn.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable VmInv Conv.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load Repr ProgCheck.
From VMC.Refine Require Import ConvL3.
From VMC.Repr Require Import ModelParrayStep.
From VMC.Main Require Import ConvL3Read Top VmCheck VmSafe.
From VMC.Test Require Import SetUniv ParrayApplicable.
From VMC.Test Require ParraySound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations ParrayOpsProg ParrayCommon.

#[local] Existing Instance default_checker_flags.
Local Open Scope nat_scope.

Module Ops.

MetaRocq Quote Recursively Definition prog_q :=
  (let _ := @PrimArray.make@{Set} in let _ := @PrimArray.get@{Set} in let _ := @PrimArray.default@{Set} in
   let _ := @PrimArray.set@{Set} in let _ := @PrimArray.copy@{Set} in let _ := @PrimArray.length@{Set} in
   let _ := c_blob in let _ := c_mk in let _ := g_lit in let _ := two in let _ := g_set in
   let _ := three in let _ := m_make in let _ := m_lit in let _ := l_len in let _ := l_two in
   let _ := d_def in let _ := five in s_get).
MetaRocq Quote Definition c_blob_q := c_blob.
MetaRocq Quote Definition c_mk_q := c_mk.
MetaRocq Quote Definition g_lit_q := g_lit.
MetaRocq Quote Definition two_q := two.
MetaRocq Quote Definition g_set_q := g_set.
MetaRocq Quote Definition three_q := three.
MetaRocq Quote Definition m_make_q := m_make.
MetaRocq Quote Definition m_lit_q := m_lit.
MetaRocq Quote Definition l_len_q := l_len.
MetaRocq Quote Definition l_two_q := l_two.
MetaRocq Quote Definition d_def_q := d_def.
MetaRocq Quote Definition five_q := five.
MetaRocq Quote Definition s_get_q := s_get.

Definition arr_kns : list kername := Eval vm_compute in kn_of q_array :: List.map fst arr_ops.

Definition Σ : global_env_ext := Eval vm_compute in env_of (anon_univs arr_kns prog_q.1, prog_q.2).

Definition decl_of (kn : kername) : option constant_body :=
  match lookup_env Σ kn with Some (ConstantDecl d) => Some d | _ => None end.
Definition tbody (o : option constant_body) : term :=
  match o with Some {| cst_body := Some b |} => b | _ => tRel 0 end.
Definition ttype (o : option constant_body) : term :=
  match o with Some d => cst_type d | _ => tRel 0 end.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.
Definition cb_of (o : option constant_body) : constant_body :=
  get {| cst_type := tRel 0; cst_body := None; cst_universes := Monomorphic_ctx; cst_relevance := Relevant |} o.

Definition t_of (q : Ast.term) : term := tbody (decl_of (kn_of q)).

Definition t_blob := Eval vm_compute in t_of c_blob_q.
Definition t_mk := Eval vm_compute in t_of c_mk_q.
Definition t_get := Eval vm_compute in t_of g_lit_q.
Definition t_two := Eval vm_compute in t_of two_q.
Definition t_set := Eval vm_compute in t_of g_set_q.
Definition t_three := Eval vm_compute in t_of three_q.
Definition t_make := Eval vm_compute in t_of m_make_q.
Definition t_mlit := Eval vm_compute in t_of m_lit_q.
Definition t_len := Eval vm_compute in t_of l_len_q.
Definition t_ltwo := Eval vm_compute in t_of l_two_q.
Definition t_def := Eval vm_compute in t_of d_def_q.
Definition t_five := Eval vm_compute in t_of five_q.

(** The types [array@{Set} nat], [nat] and [int]. *)
Definition arr_T := Eval vm_compute in ttype (decl_of (kn_of c_blob_q)).
Definition nat_T := Eval vm_compute in ttype (decl_of (kn_of two_q)).
Definition int_T := Eval vm_compute in ttype (decl_of (kn_of l_two_q)).

(** [get a 0] in the context [a : array nat]. *)
Definition open_body (t : term) : context * term :=
  match t with tLambda na A b => ([vass na A], b) | _ => ([], tRel 0) end.
Definition t_sget := Eval vm_compute in t_of s_get_q.
Definition T_sget := Eval vm_compute in ttype (decl_of (kn_of s_get_q)).
Definition Γ : context := Eval vm_compute in (open_body t_sget).1.
Definition t_stuck : term := Eval vm_compute in (open_body t_sget).2.

Ltac vm_eq := match goal with
  | |- is_true _ => vm_cast_no_check (@eq_refl _ true)
  | |- _ = ?b => vm_cast_no_check (@eq_refl _ b)
  end.

(** ** Compiling, loading and running *)

Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [nat_ind].
Definition ge0 : glob_env := genv cs ids [] [] M Σ.
Definition D : odec := dec cs ids [] [].

Definition lam_of (t : term) : lambda := get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) t).
Definition ge_of (vals : list (kername * value)) : glob_env := link_env ge0 tab vals.
Definition P_of (lam : lambda) vals : program := compile_program_fast (ge_of vals) lam.
Definition st_of (envv : value) : Machine.state := Machine.mkState (Cpos 0) nil (Vint 0) envv 0 nil.
Definition mem_of (lam : lambda) vals envv :=
  Load.load_mem (accumulate_pos (P_of lam vals)) fw (pg_globals (P_of lam vals)) M envv.
Definition s_of (lam : lambda) vals envv : Machine.state :=
  get (st_of envv) (Load.run_check fuel (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (st_of envv)).
Definition R_of (lam : lambda) vals (mem : Model.iroots * Model.state) : rside :=
  mk_rside lam ak (accumulate_pos (P_of lam vals)) fw mem.1 (stop_pos (P_of lam vals))
    (popstop_pos (P_of lam vals)).

Definition lam_blob : lambda := Eval vm_compute in lam_of t_blob.
Definition vals_blob := Eval vm_compute in load_vals fuel ge0 tab lam_blob.
Definition mem_blob := Eval vm_compute in mem_of lam_blob vals_blob (Vint 0).
Definition s_blob : Machine.state := Eval vm_compute in s_of lam_blob vals_blob (Vint 0).

Definition lam_mk : lambda := Eval vm_compute in lam_of t_mk.
Definition vals_mk := Eval vm_compute in load_vals fuel ge0 tab lam_mk.
Definition mem_mk := Eval vm_compute in mem_of lam_mk vals_mk (Vint 0).
Definition s_mk : Machine.state := Eval vm_compute in s_of lam_mk vals_mk (Vint 0).

Definition lam_get : lambda := Eval vm_compute in lam_of t_get.
Definition vals_get := Eval vm_compute in load_vals fuel ge0 tab lam_get.
Definition mem_get := Eval vm_compute in mem_of lam_get vals_get (Vint 0).
Definition s_get : Machine.state := Eval vm_compute in s_of lam_get vals_get (Vint 0).

Definition lam_two : lambda := Eval vm_compute in lam_of t_two.
Definition vals_two := Eval vm_compute in load_vals fuel ge0 tab lam_two.
Definition mem_two := Eval vm_compute in mem_of lam_two vals_two (Vint 0).
Definition s_two : Machine.state := Eval vm_compute in s_of lam_two vals_two (Vint 0).

Definition lam_set : lambda := Eval vm_compute in lam_of t_set.
Definition vals_set := Eval vm_compute in load_vals fuel ge0 tab lam_set.
Definition mem_set := Eval vm_compute in mem_of lam_set vals_set (Vint 0).
Definition s_set : Machine.state := Eval vm_compute in s_of lam_set vals_set (Vint 0).

Definition lam_three : lambda := Eval vm_compute in lam_of t_three.
Definition vals_three := Eval vm_compute in load_vals fuel ge0 tab lam_three.
Definition mem_three := Eval vm_compute in mem_of lam_three vals_three (Vint 0).
Definition s_three : Machine.state := Eval vm_compute in s_of lam_three vals_three (Vint 0).

Definition lam_make : lambda := Eval vm_compute in lam_of t_make.
Definition vals_make := Eval vm_compute in load_vals fuel ge0 tab lam_make.
Definition mem_make := Eval vm_compute in mem_of lam_make vals_make (Vint 0).
Definition s_make : Machine.state := Eval vm_compute in s_of lam_make vals_make (Vint 0).

Definition lam_mlit : lambda := Eval vm_compute in lam_of t_mlit.
Definition vals_mlit := Eval vm_compute in load_vals fuel ge0 tab lam_mlit.
Definition mem_mlit := Eval vm_compute in mem_of lam_mlit vals_mlit (Vint 0).
Definition s_mlit : Machine.state := Eval vm_compute in s_of lam_mlit vals_mlit (Vint 0).

Definition lam_len : lambda := Eval vm_compute in lam_of t_len.
Definition vals_len := Eval vm_compute in load_vals fuel ge0 tab lam_len.
Definition mem_len := Eval vm_compute in mem_of lam_len vals_len (Vint 0).
Definition s_len : Machine.state := Eval vm_compute in s_of lam_len vals_len (Vint 0).

Definition lam_ltwo : lambda := Eval vm_compute in lam_of t_ltwo.
Definition vals_ltwo := Eval vm_compute in load_vals fuel ge0 tab lam_ltwo.
Definition mem_ltwo := Eval vm_compute in mem_of lam_ltwo vals_ltwo (Vint 0).
Definition s_ltwo : Machine.state := Eval vm_compute in s_of lam_ltwo vals_ltwo (Vint 0).

Definition lam_def : lambda := Eval vm_compute in lam_of t_def.
Definition vals_def := Eval vm_compute in load_vals fuel ge0 tab lam_def.
Definition mem_def := Eval vm_compute in mem_of lam_def vals_def (Vint 0).
Definition s_def : Machine.state := Eval vm_compute in s_of lam_def vals_def (Vint 0).

Definition lam_five : lambda := Eval vm_compute in lam_of t_five.
Definition vals_five := Eval vm_compute in load_vals fuel ge0 tab lam_five.
Definition mem_five := Eval vm_compute in mem_of lam_five vals_five (Vint 0).
Definition s_five : Machine.state := Eval vm_compute in s_of lam_five vals_five (Vint 0).

Definition lam_stuck : lambda := Eval vm_compute in lam_of t_stuck.
Definition vals_stuck := Eval vm_compute in load_vals fuel ge0 tab lam_stuck.
Definition env_stuck : value := Eval vm_compute in fv_env #|Γ| (pg_fv (P_of lam_stuck vals_stuck)).
Definition mem_stuck := Eval vm_compute in mem_of lam_stuck vals_stuck env_stuck.
Definition s_stuck : Machine.state := Eval vm_compute in s_of lam_stuck vals_stuck env_stuck.

(** The values: the arrays [[| 0; 1; 2 | 0 |]] and [[| 1; 1 | 1 |]], the
    numbers [2], [3] and [5], and the integer [2]. *)
Definition v_012 : value := Varray [Vint 0; Vblock 1 [Vint 0]; Vblock 1 [Vblock 1 [Vint 0]]] (Vint 0).
Definition v_11 : value := Varray [Vblock 1 [Vint 0]; Vblock 1 [Vint 0]] (Vblock 1 [Vint 0]).
Definition v_2 : value := Vblock 1 [Vblock 1 [Vint 0]].
Definition v_3 : value := Vblock 1 [v_2].
Definition v_5 : value := Vblock 1 [Vblock 1 [v_3]].
Definition v_i2 : value := Vint 2.

Lemma values :
  List.map Machine.st_accu [s_blob; s_mk; s_get; s_two; s_set; s_three; s_make; s_mlit; s_len; s_ltwo;
                            s_def; s_five] =
  [v_012; v_012; v_2; v_2; v_3; v_3; v_11; v_11; v_i2; v_i2; v_5; v_5].
Proof. vm_eq. Qed.

(** The stuck call: an accumulator. *)
Lemma stuck_accu : Machine.is_accu (Machine.st_accu s_stuck) = true.
Proof. vm_eq. Qed.

(** ** The runs *)

Lemma univs : univs_bounded Σ.
Proof. apply: univs_check_ok; vm_eq. Qed.

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_eq. Qed.

Definition ran_stmt lam vals mem t s :=
  exists σ1 r m', vm_ran Σ (ge_of vals) D [] t (R_of lam vals mem) mem.2 σ1 r /\
    Repr.repr_val (accumulate_pos (P_of lam vals)) fw m' (Model.st_heap σ1) (Machine.st_accu s) r.

Lemma ran_of t lam vals mem s :
  vm_lambda_of_term Σ (ctab_get tab) t = Some lam ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    (Vint 0) = true ->
  mem_of lam vals (Vint 0) = mem ->
  Load.run_check fuel (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (st_of (Vint 0)) = Some s ->
  ProgCheck.lit_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  ran_stmt lam vals mem t s.
Proof.
move=> Ht Hl Hld Hm Hr Hlit.
refine (vm_ran_check cs ids [] [] M Σ (UB := univs) (ge_of vals) (P_of lam vals) t lam tab vals 200 fuel M
  mem.1 mem.2 s _ eq_refl _ tab_ok Ht Hl Hld _ Hr Hlit eq_refl).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Ltac ran := apply: ran_of; vm_eq.

Lemma ran_blob : ran_stmt lam_blob vals_blob mem_blob t_blob s_blob.
Proof. ran. Qed.
Lemma ran_mk : ran_stmt lam_mk vals_mk mem_mk t_mk s_mk.
Proof. ran. Qed.
Lemma ran_get : ran_stmt lam_get vals_get mem_get t_get s_get.
Proof. ran. Qed.
Lemma ran_two : ran_stmt lam_two vals_two mem_two t_two s_two.
Proof. ran. Qed.
Lemma ran_set : ran_stmt lam_set vals_set mem_set t_set s_set.
Proof. ran. Qed.
Lemma ran_three : ran_stmt lam_three vals_three mem_three t_three s_three.
Proof. ran. Qed.
Lemma ran_make : ran_stmt lam_make vals_make mem_make t_make s_make.
Proof. ran. Qed.
Lemma ran_mlit : ran_stmt lam_mlit vals_mlit mem_mlit t_mlit s_mlit.
Proof. ran. Qed.
Lemma ran_len : ran_stmt lam_len vals_len mem_len t_len s_len.
Proof. ran. Qed.
Lemma ran_ltwo : ran_stmt lam_ltwo vals_ltwo mem_ltwo t_ltwo s_ltwo.
Proof. ran. Qed.
Lemma ran_def : ran_stmt lam_def vals_def mem_def t_def s_def.
Proof. ran. Qed.
Lemma ran_five : ran_stmt lam_five vals_five mem_five t_five s_five.
Proof. ran. Qed.

Lemma link_stuck : link_check_on (P_of lam_stuck vals_stuck) 200 fuel ge0 tab vals_stuck #|Γ| lam_stuck = true.
Proof. vm_eq. Qed.

Lemma fv_stuck : Slice.fv_loaded (ge_of vals_stuck) ak [] lam_stuck (rel_env #|Γ|) env_stuck.
Proof.
have -> : env_stuck = fv_env #|Γ| (pg_fv (compile_program (ge_of vals_stuck) lam_stuck)).
  by rw -(compile_program_fast_ok (ge_of vals_stuck) lam_stuck); vm_eq.
by apply: fv_loaded_env; exact: (link_check_on_wf _ _ _ _ _ _ _ _ link_stuck).
Qed.

Theorem ran_stuck :
  exists σ1 r m', vm_ran Σ (ge_of vals_stuck) D Γ t_stuck (R_of lam_stuck vals_stuck mem_stuck) mem_stuck.2 σ1 r /\
    Repr.repr_val (accumulate_pos (P_of lam_stuck vals_stuck)) fw m' (Model.st_heap σ1) (Machine.st_accu s_stuck) r.
Proof.
refine (vm_ran_check_open cs ids [] [] M Σ (UB := univs) (ge_of vals_stuck) (P_of lam_stuck vals_stuck) Γ t_stuck
  lam_stuck tab vals_stuck 200 fuel M env_stuck mem_stuck.1 mem_stuck.2 s_stuck _ eq_refl _ tab_ok _ link_stuck
  fv_stuck _ _ _ _ _ eq_refl).
- exact: compile_program_fast_ok.
- vm_eq.
- vm_eq.
- rw -surjective_pairing; vm_eq.
- vm_eq.
- vm_eq.
- vm_eq.
Qed.

(** ** The runs on the memory

    [Exec.exec_run] runs the same programs on the memory, the calls and the
    adoption of the literal of [c_mk] included; [exec_blob] and
    [exec_mk] give the run hypothesis by [VmCheck.vm_ran_exec]. *)
Definition fin_of lam vals (mem : Model.iroots * Model.state) : option Model.state :=
  Exec.exec_run (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals)))
    (accumulate_pos (P_of lam vals)) mem.1 fuel mem.2.

Definition halts (o : option Model.state) : bool := if o is Some _ then true else false.

Example exec_runs :
  List.map halts [fin_of lam_blob vals_blob mem_blob; fin_of lam_mk vals_mk mem_mk;
                  fin_of lam_get vals_get mem_get; fin_of lam_set vals_set mem_set;
                  fin_of lam_make vals_make mem_make; fin_of lam_len vals_len mem_len;
                  fin_of lam_def vals_def mem_def; fin_of lam_stuck vals_stuck mem_stuck] =
  List.repeat true 8.
Proof. vm_eq. Qed.

Definition fin_blob : Model.state := Eval vm_compute in get mem_blob.2 (fin_of lam_blob vals_blob mem_blob).
Definition fin_mk : Model.state := Eval vm_compute in get mem_mk.2 (fin_of lam_mk vals_mk mem_mk).

Lemma exec_of t lam vals mem fin :
  vm_lambda_of_term Σ (ctab_get tab) t = Some lam ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    (Vint 0) = true ->
  mem_of lam vals (Vint 0) = mem -> fin_of lam vals mem = Some fin ->
  vm_ran Σ (ge_of vals) D [] t (R_of lam vals mem) mem.2 fin (Model.st_accu fin).
Proof.
move=> Ht Hl Hld Hm Hr.
refine (vm_ran_exec cs ids [] [] M Σ (UB := univs) (ge_of vals) (P_of lam vals) t lam tab vals 200 fuel M
  mem.1 mem.2 fin eq_refl _ tab_ok Ht Hl Hld _ Hr).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Theorem exec_blob : vm_ran Σ (ge_of vals_blob) D [] t_blob (R_of lam_blob vals_blob mem_blob) mem_blob.2
  fin_blob (Model.st_accu fin_blob).
Proof. apply: exec_of; vm_eq. Qed.

Theorem exec_mk : vm_ran Σ (ge_of vals_mk) D [] t_mk (R_of lam_mk vals_mk mem_mk) mem_mk.2
  fin_mk (Model.st_accu fin_mk).
Proof. apply: exec_of; vm_eq. Qed.

(** ** The hypotheses on the environment *)

Definition O_decl := Eval vm_compute in lookup_constructor Σ nat_ind 0.

Lemma masks : masks_ok Σ.
Proof.
case E: O_decl => [[[m o] c]|] //; move: (E); rw /O_decl => -[Em Eo Ec].
apply: (masks_ok_ctor Σ nat_ind 0 m o c); last by rw -Ec.
by split; [rw -E; vm_eq | rw -Eo].
Qed.

Lemma noncumul : noncumul_inds Σ.
Proof. apply: noncumul_check_ok; vm_eq. Qed.

Lemma ctors : ctors_bounded Σ.
Proof. apply: ctors_check_ok; vm_eq. Qed.

Lemma rtbl vals ci : ge_rtbl (ge_of vals) (ci_ind ci) = Conv.rtbl Σ ci.
Proof. by []. Qed.

Definition int_cb : constant_body := Eval vm_compute in cb_of (decl_of (kn_of q_int)).
Definition array_cb : constant_body := Eval vm_compute in cb_of (decl_of (kn_of q_array)).

Lemma declared kn cb : lookup_env Σ kn = Some (ConstantDecl cb) -> declared_constant Σ kn cb.
Proof. exact: declared_constant_from_gen. Qed.

Lemma in_decl kn d : In (kn, d) (declarations Σ) ->
  In (kn, d) (filter (fun e => eqb e.1 kn) (declarations Σ)).
Proof. by move=> H; apply/filter_In; split=> //=; rw eqb_refl. Qed.

Lemma prims : prim_consts_wf Σ.
Proof.
move=> tag k cdecl; case: tag => Hk Hd; vm_compute in Hk; case: Hk => Hk; subst k; move: Hd.
all: rw /declared_constant => /in_decl H; vm_compute in H.
all: by case: H => // -[<-]; split.
Qed.

Lemma arr_op_decl kn op : pt_arr_op kn = Some op ->
  exists cb, lookup_env Σ kn = Some (ConstantDecl cb) /\ cst_body cb = None /\
    cst_universes cb = Polymorphic_ctx array_uctx /\
    ∥ upto_names' (cst_type cb) (arr_op_type (kn_of q_int) pt_array op) ∥.
Proof.
move=> H; rw /pt_arr_op /= in H; move: H.
do 6 (case: ifP => [/(@eqb_eq kername _) E [<-]|_];
  first (exists (cb_of (decl_of kn)); subst kn; do 3 (split; first vm_eq);
         constructor; vm_compute; repeat (constructor || reflexivity))).
by [].
Qed.

Lemma table : prim_table_wf Σ.
Proof.
have Hno : ~ pt_has_op by move=> [kn [op]].
have Hnok k : ~ pt_has_kind k by move=> [kn [op []]].
split; try by [move=> ? /Hno | move=> /Hnok].
- by move=> kn op.
- move=> kn op /arr_op_decl [cb [Hl [Hb [Hu Hty]]]].
  exists (kn_of q_int), cb; split; first vm_eq.
  by split; first exact: declared.
- move=> kint _ Hk; vm_compute in Hk; case: Hk => <-; split; first by [].
  by exists int_cb; split; [apply: declared; vm_eq | by split].
- move=> _; split; first vm_eq.
  by exists array_cb; split; [apply: declared; vm_eq | by split].
Qed.

(** ** Typing follows from the well-formedness of the environment *)

Lemma const_typed kn d b : wf Σ -> lookup_env Σ kn = Some (ConstantDecl d) ->
  cst_body d = Some b -> cst_universes d = Monomorphic_ctx ->
  closedu 0 b -> closedu 0 (cst_type d) -> Σ ;;; [] |- b : cst_type d.
Proof.
move=> wfΣ E Eb Eu /(closedu_subst_instance []) Ib /(closedu_subst_instance []) IT.
have Hd : declared_constant Σ kn d by apply: declared_constant_from_gen.
apply: (subject_reduction Σ [] (tConst kn []) b _ wfΣ).
- by rw -IT; apply: (type_Const _ _ _ _ _ _ Hd); [constructor | rw Eu].
- by apply: red1_red; rw -Ib; exact: (red_delta Σ [] kn d b Hd [] Eb).
Qed.

Lemma body_typed q T : wf Σ -> decl_of (kn_of q) = Some (cb_of (decl_of (kn_of q))) ->
  cst_type (cb_of (decl_of (kn_of q))) = T ->
  cst_universes (cb_of (decl_of (kn_of q))) = Monomorphic_ctx ->
  cst_body (cb_of (decl_of (kn_of q))) = Some (t_of q) ->
  closedu 0 (t_of q) -> closedu 0 T -> Σ ;;; [] |- t_of q : T.
Proof.
move=> wfΣ Ed <- Eu Eb Hb HT; apply: (const_typed (kn_of q)) => //.
by move: Ed; rw /decl_of; case: lookup_env => // -[] // d [<-].
Qed.

Ltac typed q T := let w := fresh in move=> w; apply: (body_typed q T w); vm_eq.

Lemma typed_blob : wf Σ -> Σ ;;; [] |- t_blob : arr_T. Proof. typed c_blob_q arr_T. Qed.
Lemma typed_mk : wf Σ -> Σ ;;; [] |- t_mk : arr_T. Proof. typed c_mk_q arr_T. Qed.
Lemma typed_get : wf Σ -> Σ ;;; [] |- t_get : nat_T. Proof. typed g_lit_q nat_T. Qed.
Lemma typed_two : wf Σ -> Σ ;;; [] |- t_two : nat_T. Proof. typed two_q nat_T. Qed.
Lemma typed_set : wf Σ -> Σ ;;; [] |- t_set : nat_T. Proof. typed g_set_q nat_T. Qed.
Lemma typed_three : wf Σ -> Σ ;;; [] |- t_three : nat_T. Proof. typed three_q nat_T. Qed.
Lemma typed_make : wf Σ -> Σ ;;; [] |- t_make : arr_T. Proof. typed m_make_q arr_T. Qed.
Lemma typed_mlit : wf Σ -> Σ ;;; [] |- t_mlit : arr_T. Proof. typed m_lit_q arr_T. Qed.
Lemma typed_len : wf Σ -> Σ ;;; [] |- t_len : int_T. Proof. typed l_len_q int_T. Qed.
Lemma typed_ltwo : wf Σ -> Σ ;;; [] |- t_ltwo : int_T. Proof. typed l_two_q int_T. Qed.
Lemma typed_def : wf Σ -> Σ ;;; [] |- t_def : nat_T. Proof. typed d_def_q nat_T. Qed.
Lemma typed_five : wf Σ -> Σ ;;; [] |- t_five : nat_T. Proof. typed five_q nat_T. Qed.

Lemma lam_body_typed (wfΣ : wf Σ) Δ na A b B :
  Σ ;;; Δ |- tLambda na A b : tProd na A B -> Σ ;;; Δ ,, vass na A |- b : B.
Proof.
move=> H; have [_ HB] := isType_tProd (validity H).
have [B' [HA [Hb Hc]]] := inversion_Lambda Σ wfΣ H.
have [_ _ HBB] := ws_cumul_pb_Prod_Prod_inv Hc.
exact: type_ws_cumul_pb Hb HB HBB.
Qed.

Definition stuck_T : term := Eval vm_compute in match T_sget with tProd _ _ B => B | _ => tRel 0 end.

Lemma typed_stuck : wf Σ -> Σ ;;; Γ |- t_stuck : stuck_T.
Proof.
move=> wfΣ; have H : Σ ;;; [] |- t_sget : T_sget by apply: (body_typed s_get_q T_sget wfΣ); vm_eq.
move: H; rw /t_sget /T_sget /Γ /t_stuck /stuck_T; exact: lam_body_typed.
Qed.

(** ** The theorems *)

Lemma plain_012 : ParraySound.Arrays.plain_v v_012. Proof. by []. Qed.
Lemma plain_11 : ParraySound.Arrays.plain_v v_11. Proof. by []. Qed.
Lemma plain_2 : ParraySound.Arrays.plain_v v_2. Proof. by []. Qed.
Lemma plain_3 : ParraySound.Arrays.plain_v v_3. Proof. by []. Qed.
Lemma plain_5 : ParraySound.Arrays.plain_v v_5. Proof. by []. Qed.
Lemma plain_i2 : ParraySound.Arrays.plain_v v_i2. Proof. by []. Qed.

Lemma sound_of t1 t2 T lam1 lam2 vals1 vals2 mem1 mem2 s1 s2 v :
  wf Σ -> rew_guard prim_rules ->
  Σ ;;; [] |- t1 : T -> Σ ;;; [] |- t2 : T ->
  ran_stmt lam1 vals1 mem1 t1 s1 -> ran_stmt lam2 vals2 mem2 t2 s2 ->
  Machine.st_accu s1 = v -> Machine.st_accu s2 = v -> ParraySound.Arrays.plain_v v ->
  ∥ pbηp Conv Σ [] t1 t2 ∥.
Proof.
move=> wfΣ HRG Ht1 Ht2 [σ1 [r1 [m1 [Hran1 Hr1]]]] [σ2 [r2 [m2 [Hran2 Hr2]]]] E1 E2 Hp.
rw E1 in Hr1; rw E2 in Hr2.
refine (vm_conv_sound_same_type Σ (ge_of vals1) (ge_of vals2) D Conv [] t1 t2
  T T _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG
  Ht1 Ht2 _ Hran1 Hran2 (ParraySound.Arrays.conv_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hr1 Hr2)).
by reflexivity.
Qed.

Ltac sound ty1 ty2 r1 r2 p := let w := fresh in let g := fresh in move=> w g;
  apply: (sound_of _ _ _ _ _ _ _ _ _ _ _ _ w g (ty1 w) (ty2 w) r1 r2 _ _ p); vm_eq.

Theorem blob_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_blob t_mk ∥.
Proof. sound typed_blob typed_mk ran_blob ran_mk plain_012. Qed.

Theorem get_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_get t_two ∥.
Proof. sound typed_get typed_two ran_get ran_two plain_2. Qed.

Theorem set_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_set t_three ∥.
Proof. sound typed_set typed_three ran_set ran_three plain_3. Qed.

Theorem make_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_make t_mlit ∥.
Proof. sound typed_make typed_mlit ran_make ran_mlit plain_11. Qed.

Theorem length_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_len t_ltwo ∥.
Proof. sound typed_len typed_ltwo ran_len ran_ltwo plain_i2. Qed.

Theorem default_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_def t_five ∥.
Proof. sound typed_def typed_five ran_def ran_five plain_5. Qed.

(** ** The precondition of the C loop *)

Lemma safe_of t T lam vals mem s : wf Σ -> rew_guard prim_rules ->
  Σ ;;; [] |- t : T -> ran_stmt lam vals mem t s ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    (Vint 0) = true ->
  mem_of lam vals (Vint 0) = mem ->
  StaticSyn.wf_branches lam = true ->
  ProgCheck.code_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  ProgCheck.lit_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  forall cap, 256 <= cap ->
    vm_safe_pa (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals))) (accumulate_pos (P_of lam vals))
      mem.1 cap mem.2.
Proof.
move=> wfΣ HRG Hty [σ1 [r [m [Hran _]]]] Hl Hld Hm Hwfb Hcode Hlit.
pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
refine (vm_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] M (ge_of vals) (P_of lam vals) t T lam tab vals 200 fuel M mem.1 mem.2
  σ1 r Hty eq_refl _ Hl Hld _ Hwfb Hcode Hlit Hran).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Ltac safe t s ty r := let w := fresh in let g := fresh in move=> w g;
  apply: (safe_of t _ _ _ _ s w g (ty w) r); vm_eq.

Definition safe_stmt lam vals (mem : Model.iroots * Model.state) := forall cap, 256 <= cap ->
  vm_safe_pa (pg_code (P_of lam vals)) (Machine.clit (pg_code (P_of lam vals)))
    (accumulate_pos (P_of lam vals)) mem.1 cap mem.2.

Theorem safe_blob : wf Σ -> rew_guard prim_rules -> safe_stmt lam_blob vals_blob mem_blob.
Proof. safe t_blob s_blob typed_blob ran_blob. Qed.
Theorem safe_get : wf Σ -> rew_guard prim_rules -> safe_stmt lam_get vals_get mem_get.
Proof. safe t_get s_get typed_get ran_get. Qed.
Theorem safe_set : wf Σ -> rew_guard prim_rules -> safe_stmt lam_set vals_set mem_set.
Proof. safe t_set s_set typed_set ran_set. Qed.
Theorem safe_make : wf Σ -> rew_guard prim_rules -> safe_stmt lam_make vals_make mem_make.
Proof. safe t_make s_make typed_make ran_make. Qed.
Theorem safe_length : wf Σ -> rew_guard prim_rules -> safe_stmt lam_len vals_len mem_len.
Proof. safe t_len s_len typed_len ran_len. Qed.
Theorem safe_default : wf Σ -> rew_guard prim_rules -> safe_stmt lam_def vals_def mem_def.
Proof. safe t_def s_def typed_def ran_def. Qed.

Theorem safe_stuck : wf Σ -> rew_guard prim_rules -> safe_stmt lam_stuck vals_stuck mem_stuck.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have [σ1 [r [m [Hran _]]]] := ran_stuck.
refine (vm_safe_check_open Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] M (ge_of vals_stuck) (P_of lam_stuck vals_stuck) Γ t_stuck stuck_T lam_stuck tab vals_stuck
  200 fuel M env_stuck mem_stuck.1 mem_stuck.2 σ1 r (typed_stuck wfΣ) eq_refl _ link_stuck fv_stuck _ _ _ _ _ _
  Hran).
- exact: compile_program_fast_ok.
- vm_eq.
- vm_eq.
- rw -surjective_pairing; vm_eq.
- vm_eq.
- vm_eq.
- vm_eq.
Qed.

End Ops.
