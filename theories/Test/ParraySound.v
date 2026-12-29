(** * The main theorems applied to programs with primitive arrays

    Closed terms with array literals, quoted by MetaRocq, with the table
    [ParrayApplicable.PT] of the six operations of
    [Corelib.Array.PrimArray]:
    - [b12_sound]: [b1 := [| idn 1; idn 2 | 0 |]] against
      [b2 := [| S (idn 0); idn (idn 2) | idn 0 |]];
    - [b13_sound]: [b1] against [b3 := mk 1], where the literal is in the
      body of the function [mk := fun n => [| idn n; idn 2 | 0 |]].
    [Top.vm_conv_sound_same_type] gives their conversion, and
    [VmSafe.vm_safe_check] the precondition of the C loop on the three runs
    ([safe_b1], [safe_b2], [safe_b3]), [VmSafeConv.vm_conv_safe_check] at
    every re-entry of the two comparisons ([b12_reentries_safe],
    [b13_reentries_safe]).

    A limit found by these tests:
    - The elements of these literals are not values, so the compiler
      builds the arrays with MAKEBLOCK and the machine adopts them. A
      literal of values is the copy of a blob, a call of the OCaml function
      [copy], like the six operations: neither [Exec.exec_run] nor
      [Load.run_check] runs the calls, so the run of the main theorems
      cannot be computed for a program with such a literal or an operation.

    The runs are those of the abstract machine ([Load.run_check]): the
    results are represented by words of an unknown heap, and the
    conversion test accepts two words that represent the same data
    ([conv_plain]).

    The environment is the quoted one with the universe variables of
    [array] and of the six operations anonymised ([SetUniv.anon_univs]):
    as MetaRocq quotes it, no array literal is typable. It declares [int],
    [array] and the operations, so [prim_consts_wf] is proved from their
    declarations ([prims]), not by [VmCheck.prims_undeclared]; so is
    [prim_table_wf] ([table]). Two hypotheses are left, as in the other
    applied tests: [wf Σ] and [rew_guard prim_rules]. WfCheck.v checks that
    Rocq's kernel accepts the environment. *)

From Corelib Require Import PrimInt63 PrimArray.

Module ParraySoundProg.
Definition idn (n : nat) : nat := n.
Definition b1 : array nat := [| idn 1; idn 2 | 0 |].
Definition b2 : array nat := [| S (idn 0); idn (idn 2) | idn 0 |].
Definition mk (n : nat) : array nat := [| idn n; idn 2 | 0 |].
Definition b3 : array nat := mk 1.
End ParraySoundProg.

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReduction PCUICSR PCUICCumulativitySpec
  PCUICUnivSubst PCUICProgram PCUICEquality.
From Stdlib Require Import ZArith List Lia.
From VMC.Spec Require Import ArrOps PrimRed RewRules RewPrim RewMeta EtaDefs RewMetaSRAll.
From VMC.Compile Require Import Emit FastEmit Bytegen Link Static.
From VMC.Compile Require StaticSyn.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable VmInv Conv.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load Repr ProgCheck.
From VMC.Refine Require Import ConvL3.
From VMC.Repr Require Import ModelParrayStep.
From VMC.Main Require Import ConvL3Read ConvL3Pre Top VmCheck VmSafe VmSafeConv.
From VMC.Test Require Import SetUniv ParrayApplicable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations ParraySoundProg ParrayCommon.

#[local] Existing Instance default_checker_flags.
Local Open Scope nat_scope.

Module Arrays.

MetaRocq Quote Recursively Definition prog_q :=
  (let _ := @PrimArray.make@{Set} in let _ := @PrimArray.get@{Set} in let _ := @PrimArray.default@{Set} in
   let _ := @PrimArray.set@{Set} in let _ := @PrimArray.copy@{Set} in let _ := @PrimArray.length@{Set} in
   let _ := b1 in let _ := b2 in b3).
MetaRocq Quote Definition b1_q := b1.
MetaRocq Quote Definition b2_q := b2.
MetaRocq Quote Definition b3_q := b3.

(** [array] and the six operations. *)
Definition arr_kns : list kername := Eval vm_compute in kn_of q_array :: List.map fst arr_ops.

Definition Σ : global_env_ext := Eval vm_compute in env_of (anon_univs arr_kns prog_q.1, prog_q.2).

Definition decl_of (kn : kername) : option constant_body :=
  match lookup_env Σ kn with Some (ConstantDecl d) => Some d | _ => None end.
Definition tbody (o : option constant_body) : term :=
  match o with Some {| cst_body := Some b |} => b | _ => tRel 0 end.
Definition ttype (o : option constant_body) : term :=
  match o with Some d => cst_type d | _ => tRel 0 end.

Definition b1_decl := Eval vm_compute in decl_of (kn_of b1_q).
Definition b2_decl := Eval vm_compute in decl_of (kn_of b2_q).
Definition b3_decl := Eval vm_compute in decl_of (kn_of b3_q).

Definition t_b1 := Eval vm_compute in tbody b1_decl.
Definition t_b2 := Eval vm_compute in tbody b2_decl.
Definition t_b3 := Eval vm_compute in tbody b3_decl.

(** The type [array@{Set} nat]. *)
Definition arr_T := Eval vm_compute in ttype b1_decl.

Ltac vm_eq := match goal with
  | |- is_true _ => vm_cast_no_check (@eq_refl _ true)
  | |- _ = ?b => vm_cast_no_check (@eq_refl _ b)
  end.

Lemma types_ok : [ttype b2_decl; ttype b3_decl] = [arr_T; arr_T].
Proof. vm_eq. Qed.

(** ** Compiling, loading and running *)

Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [nat_ind].
Definition ge0 : glob_env := genv cs ids [] [] M Σ.
Definition D : odec := dec cs ids [] [].

Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.

Definition st0 : Machine.state := Machine.mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil.
Definition lam_of (t : term) : lambda := get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) t).
Definition ge_of (vals : list (kername * value)) : glob_env := link_env ge0 tab vals.
Definition P_of (lam : lambda) vals : program := compile_program_fast (ge_of vals) lam.
Definition mem_of (lam : lambda) vals :=
  Load.load_mem (accumulate_pos (P_of lam vals)) fw (pg_globals (P_of lam vals)) M (Vint 0).
(** The final state of the run of the abstract machine. *)
Definition s_of (lam : lambda) vals : Machine.state :=
  get st0 (Load.run_check fuel (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) st0).
Definition R_of (lam : lambda) vals (mem : Model.iroots * Model.state) : rside :=
  mk_rside lam ak (accumulate_pos (P_of lam vals)) fw mem.1 (stop_pos (P_of lam vals))
    (popstop_pos (P_of lam vals)).

Definition lam_b1 : lambda := Eval vm_compute in lam_of t_b1.
Definition vals_b1 := Eval vm_compute in load_vals fuel ge0 tab lam_b1.
Definition mem_b1 := Eval vm_compute in mem_of lam_b1 vals_b1.
Definition s_b1 : Machine.state := Eval vm_compute in s_of lam_b1 vals_b1.

Definition lam_b2 : lambda := Eval vm_compute in lam_of t_b2.
Definition vals_b2 := Eval vm_compute in load_vals fuel ge0 tab lam_b2.
Definition mem_b2 := Eval vm_compute in mem_of lam_b2 vals_b2.
Definition s_b2 : Machine.state := Eval vm_compute in s_of lam_b2 vals_b2.

Definition lam_b3 : lambda := Eval vm_compute in lam_of t_b3.
Definition vals_b3 := Eval vm_compute in load_vals fuel ge0 tab lam_b3.
Definition mem_b3 := Eval vm_compute in mem_of lam_b3 vals_b3.
Definition s_b3 : Machine.state := Eval vm_compute in s_of lam_b3 vals_b3.

Lemma values :
  List.map Machine.st_accu [s_b1; s_b2; s_b3] =
  List.repeat (Varray [Vblock 1 [Vint 0]; Vblock 1 [Vblock 1 [Vint 0]]] (Vint 0)) 3.
Proof. vm_eq. Qed.

(** ** The conversion test on data

    Two words that represent the same value made of integers, blocks of
    constructors and arrays are accepted by the test. *)
Fixpoint plain_v (v : value) : bool :=
  match v with
  | Vint _ => true
  | Vblock t fs => ((0 <? t) && (t <? 245))%Z && forallb plain_v fs
  | Varray es d => forallb plain_v es && plain_v d
  | _ => false
  end.

Section ConvPlain.
Context (run : side -> Model.state -> heap -> Model.word -> Prop)
  (sc : conv_pb -> sort -> sort -> Prop) (D0 : odec) (S1 S2 : side)
  (acc1 acc2 : Z) (fw1 fw2 : nat -> Model.word) (m1 m2 : Repr.locmap) (h1 h2 : heap).

Lemma conv_plain_args (P : value -> Model.word -> Prop) vs ws1 ws2 k :
  forallb plain_v vs -> Forall2 P vs ws1 -> Forall2 (Repr.repr_val acc2 fw2 m2 h2) vs ws2 ->
  (forall v w1 w2, plain_v v -> P v w1 -> Repr.repr_val acc2 fw2 m2 h2 v w2 ->
     conv3_with run sc D0 S1 S2 Conv k h1 w1 h2 w2) ->
  conv_args3_with run sc D0 S1 S2 k h1 ws1 h2 ws2.
Proof.
move=> Hp H1; elim: H1 ws2 Hp => [|v w1 vs' ws1' Hv _ IH] ws2 /=.
- by move=> _ H2; inversion H2; constructor.
- move=> /andP [Hpv Hps] H2 Hc; inversion H2; subst.
  apply: ca3_cons; [exact: Hc Hpv Hv H1 | exact: IH Hps H4 Hc].
Qed.

Lemma conv_plain v w1 w2 pb k :
  plain_v v -> Repr.repr_val acc1 fw1 m1 h1 v w1 -> Repr.repr_val acc2 fw2 m2 h2 v w2 ->
  conv3_with run sc D0 S1 S2 pb k h1 w1 h2 w2.
Proof.
move=> Hp H1; move: H1 w2 pb Hp; elim/Repr.repr_val_ind' => //=.
- move=> i w2 pb _ H2; inversion H2; subst.
  apply: c3_whd; [exact: wv_int | exact: wv_int | exact: cw3_const].
- move=> t w2 pb /andP [/andP [/Z.ltb_lt H0 /Z.ltb_lt H245] _] H2.
  have Ht : plain_tag t by rw /plain_tag /Model.Closure_tag /Model.parray_tag; lia.
  inversion H2; subst.
  + apply: c3_whd; [exact: wv_atom | exact: wv_atom | apply: cw3_block; constructor].
  + match goal with H : Forall2 _ [] _ |- _ => inversion H; subst end.
    apply: c3_whd; [exact: wv_atom | apply: wv_block; eassumption | apply: cw3_block; constructor].
- move=> t fs b ws Hb _ _ IH _ w2 pb /andP [/andP [/Z.ltb_lt H0 /Z.ltb_lt H245] Hfs] H2.
  have Ht : plain_tag t by rw /plain_tag /Model.Closure_tag /Model.parray_tag; lia.
  inversion H2; subst.
  + inversion IH; subst.
    apply: c3_whd; [apply: wv_block; eassumption | exact: wv_atom | apply: cw3_block; constructor].
  + apply: c3_whd; [apply: wv_block; eassumption | apply: wv_block; eassumption | apply: cw3_block].
    apply: (conv_plain_args _ fs) => //; first eassumption.
    by move=> v' w1' w2' Hp' HP' H2'; exact: HP' w2' Conv Hp' H2'.
- move=> es d b ws wd Hb H1s IH _ IHd _ w2 pb /andP [Hes Hd] H2.
  inversion H2; subst.
  apply: c3_whd; [apply: wv_array; eassumption | apply: wv_array; eassumption | apply: cw3_array].
  + by rw -(Forall2_length H1s) -(Forall2_length H3).
  + apply: (conv_plain_args _ es) => //; first eassumption.
    by move=> v' w1' w2' Hp' HP' H2'; exact: HP' w2' Conv Hp' H2'.
  + exact: IHd.
Qed.
End ConvPlain.

(** ** The runs *)

Lemma univs : univs_bounded Σ.
Proof. apply: univs_check_ok; vm_eq. Qed.

Lemma tab_ok : ctab_of Σ = tab.
Proof. vm_eq. Qed.

Lemma ran_of t lam vals mem s :
  vm_lambda_of_term Σ (ctab_get tab) t = Some lam ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    (Vint 0) = true ->
  mem_of lam vals = mem ->
  Load.run_check fuel (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) st0 = Some s ->
  ProgCheck.lit_check (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) = true ->
  exists σ1 r m', vm_ran Σ (ge_of vals) D [] t (R_of lam vals mem) mem.2 σ1 r /\
    Repr.repr_val (accumulate_pos (P_of lam vals)) fw m' (Model.st_heap σ1) (Machine.st_accu s) r.
Proof.
move=> Ht Hl Hld Hm Hr Hlit.
refine (vm_ran_check cs ids [] [] M Σ (UB := univs) (ge_of vals) (P_of lam vals) t lam tab vals 200 fuel M
  mem.1 mem.2 s _ eq_refl _ tab_ok Ht Hl Hld _ Hr Hlit eq_refl).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.

Ltac ran := apply: ran_of; vm_eq.

(** The value of the three terms. *)
Definition v_b : value := Varray [Vblock 1 [Vint 0]; Vblock 1 [Vblock 1 [Vint 0]]] (Vint 0).

Definition ran_stmt lam vals mem t s :=
  exists σ1 r m', vm_ran Σ (ge_of vals) D [] t (R_of lam vals mem) mem.2 σ1 r /\
    Repr.repr_val (accumulate_pos (P_of lam vals)) fw m' (Model.st_heap σ1) (Machine.st_accu s) r.

Lemma ran_b1 : ran_stmt lam_b1 vals_b1 mem_b1 t_b1 s_b1.
Proof. ran. Qed.
Lemma ran_b2 : ran_stmt lam_b2 vals_b2 mem_b2 t_b2 s_b2.
Proof. ran. Qed.
Lemma ran_b3 : ran_stmt lam_b3 vals_b3 mem_b3 t_b3 s_b3.
Proof. ran. Qed.

Lemma acc_b1 : Machine.st_accu s_b1 = v_b. Proof. vm_eq. Qed.
Lemma acc_b2 : Machine.st_accu s_b2 = v_b. Proof. vm_eq. Qed.
Lemma acc_b3 : Machine.st_accu s_b3 = v_b. Proof. vm_eq. Qed.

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

(** The registered [int] and [array], declared as [primitive_invariants]
    asks. *)
Definition cb_of (o : option constant_body) : constant_body :=
  get {| cst_type := tRel 0; cst_body := None; cst_universes := Monomorphic_ctx; cst_relevance := Relevant |} o.
Definition int_cb : constant_body := Eval vm_compute in cb_of (decl_of (kn_of q_int)).
Definition array_cb : constant_body := Eval vm_compute in cb_of (decl_of (kn_of q_array)).

Lemma declared kn cb : lookup_env Σ kn = Some (ConstantDecl cb) -> declared_constant Σ kn cb.
Proof. exact: declared_constant_from_gen. Qed.

Lemma int_inv : primitive_invariants primInt int_cb.
Proof. by split. Qed.

Lemma array_inv : primitive_invariants primArray array_cb.
Proof. by split. Qed.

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
  by exists int_cb; split; [apply: declared; vm_eq | exact: int_inv].
- move=> _; split; first vm_eq.
  by exists array_cb; split; [apply: declared; vm_eq | exact: array_inv].
Qed.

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

Ltac typed d q := intros; apply: (body_typed (kn_of q) (cb_of d)); (assumption || vm_eq).

Lemma typed_b1 : wf Σ -> Σ ;;; [] |- t_b1 : arr_T.
Proof. typed b1_decl b1_q. Qed.
Lemma typed_b2 : wf Σ -> Σ ;;; [] |- t_b2 : arr_T.
Proof. typed b2_decl b2_q. Qed.
Lemma typed_b3 : wf Σ -> Σ ;;; [] |- t_b3 : arr_T.
Proof. typed b3_decl b3_q. Qed.

(** ** The theorems *)

Lemma plain_b : plain_v v_b.
Proof. by []. Qed.

Theorem b12_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_b1 t_b2 ∥.
Proof.
move=> wfΣ HRG.
have [σ1 [r1 [m1 [Hran1 Hr1]]]] := ran_b1.
have [σ2 [r2 [m2 [Hran2 Hr2]]]] := ran_b2.
rw acc_b1 in Hr1; rw acc_b2 in Hr2.
refine (vm_conv_sound_same_type Σ (ge_of vals_b1) (ge_of vals_b2) D Conv [] t_b1 t_b2
  arr_T arr_T _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG
  (typed_b1 wfΣ) (typed_b2 wfΣ) _ Hran1 Hran2 (conv_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plain_b Hr1 Hr2)).
by reflexivity.
Qed.

Theorem b13_sound : wf Σ -> rew_guard prim_rules -> ∥ pbηp Conv Σ [] t_b1 t_b3 ∥.
Proof.
move=> wfΣ HRG.
have [σ1 [r1 [m1 [Hran1 Hr1]]]] := ran_b1.
have [σ3 [r3 [m3 [Hran3 Hr3]]]] := ran_b3.
rw acc_b1 in Hr1; rw acc_b3 in Hr3.
refine (vm_conv_sound_same_type Σ (ge_of vals_b1) (ge_of vals_b3) D Conv [] t_b1 t_b3
  arr_T arr_T _ _ _ _ _ _ _ _ wfΣ masks ctors univs noncumul prims (rtbl _) (rtbl _) table HRG
  (typed_b1 wfΣ) (typed_b3 wfΣ) _ Hran1 Hran3 (conv_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plain_b Hr1 Hr3)).
by reflexivity.
Qed.

(** ** The precondition of the C loop *)

Lemma safe_of t lam vals mem s : wf Σ -> rew_guard prim_rules ->
  Σ ;;; [] |- t : arr_T -> ran_stmt lam vals mem t s ->
  link_check_on (P_of lam vals) 200 fuel ge0 tab vals 0 lam = true ->
  Load.load_check fw (pg_code (P_of lam vals)) (pg_globals (P_of lam vals)) (accumulate_pos (P_of lam vals))
    (Vint 0) = true ->
  mem_of lam vals = mem ->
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
  cs ids [] [] M (ge_of vals) (P_of lam vals) t arr_T lam tab vals 200 fuel M mem.1 mem.2
  σ1 r Hty eq_refl _ Hl Hld _ Hwfb Hcode Hlit Hran).
- exact: compile_program_fast_ok.
- by rw -Hm -surjective_pairing.
Qed.


Theorem safe_b1 : wf Σ -> rew_guard prim_rules -> forall cap, 256 <= cap ->
  vm_safe_pa (pg_code (P_of lam_b1 vals_b1)) (Machine.clit (pg_code (P_of lam_b1 vals_b1)))
    (accumulate_pos (P_of lam_b1 vals_b1)) mem_b1.1 cap mem_b1.2.
Proof.
move=> wfΣ HRG; apply: (safe_of t_b1 _ _ _ s_b1 wfΣ HRG (typed_b1 wfΣ) ran_b1); vm_eq.
Qed.

Theorem safe_b2 : wf Σ -> rew_guard prim_rules -> forall cap, 256 <= cap ->
  vm_safe_pa (pg_code (P_of lam_b2 vals_b2)) (Machine.clit (pg_code (P_of lam_b2 vals_b2)))
    (accumulate_pos (P_of lam_b2 vals_b2)) mem_b2.1 cap mem_b2.2.
Proof.
move=> wfΣ HRG; apply: (safe_of t_b2 _ _ _ s_b2 wfΣ HRG (typed_b2 wfΣ) ran_b2); vm_eq.
Qed.

Theorem safe_b3 : wf Σ -> rew_guard prim_rules -> forall cap, 256 <= cap ->
  vm_safe_pa (pg_code (P_of lam_b3 vals_b3)) (Machine.clit (pg_code (P_of lam_b3 vals_b3)))
    (accumulate_pos (P_of lam_b3 vals_b3)) mem_b3.1 cap mem_b3.2.
Proof.
move=> wfΣ HRG; apply: (safe_of t_b3 _ _ _ s_b3 wfΣ HRG (typed_b3 wfΣ) ran_b3); vm_eq.
Qed.

(** ** The re-entries of the test

    [VmSafeConv.vm_conv_safe_check] on the comparisons of [b1] with [b2]
    and with [b3]: every re-entry of the test starts from a state
    satisfying the precondition of the C loop. Its computed premise
    [reentry_lit_check] is not vacuous: on the instruction starts of the
    image, it rejects exactly the MAKEBLOCK2 and MAKEBLOCK1 of the four
    literal sequences of [b1] ([reentry_lit_inner]). *)
Lemma reentry_lit_inner :
  List.filter (fun q => negb (ProgCheck.lit_goodB (pg_code (P_of lam_b1 vals_b1)) q))
    (image_bounds (ge_of vals_b1) lam_b1 ++ makeaccu_bounds (P_of lam_b1 vals_b1)) =
  [13; 15; 38; 40; 63; 65; 84; 86]%Z.
Proof. vm_eq. Qed.

Theorem b12_reentries_safe : wf Σ -> rew_guard prim_rules ->
  exists σ1 r1 σ2 r2,
    vm_ran Σ (ge_of vals_b1) D [] t_b1 (R_of lam_b1 vals_b1 mem_b1) mem_b1.2 σ1 r1 /\
    vm_ran Σ (ge_of vals_b2) D [] t_b2 (R_of lam_b2 vals_b2 mem_b2) mem_b2.2 σ2 r2 /\
    conv3_with run3_safe (compare_sort Σ) D (rs_side (ge_of vals_b1) (R_of lam_b1 vals_b1 mem_b1))
      (rs_side (ge_of vals_b2) (R_of lam_b2 vals_b2 mem_b2)) Conv 0
      (Model.st_heap σ1) r1 (Model.st_heap σ2) r2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have [σ1 [r1 [m1 [Hran1 Hr1]]]] := ran_b1.
have [σ2 [r2 [m2 [Hran2 Hr2]]]] := ran_b2.
rw acc_b1 in Hr1; rw acc_b2 in Hr2.
exists σ1, r1, σ2, r2; split => //; split => //.
refine (vm_conv_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] Conv
  M (ge_of vals_b1) (P_of lam_b1 vals_b1) t_b1 arr_T lam_b1 tab vals_b1 200 fuel M 40 mem_b1.1 mem_b1.2 σ1 r1
  M (ge_of vals_b2) (P_of lam_b2 vals_b2) t_b2 arr_T lam_b2 tab vals_b2 200 fuel M 40 mem_b2.1 mem_b2.2 σ2 r2
  (typed_b1 wfΣ) (typed_b2 wfΣ) eq_refl _ eq_refl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hran1 Hran2
  (conv_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plain_b Hr1 Hr2)).
all: first [exact: compile_program_fast_ok | exact: le_n | vm_eq].
Qed.

Theorem b13_reentries_safe : wf Σ -> rew_guard prim_rules ->
  exists σ1 r1 σ2 r2,
    vm_ran Σ (ge_of vals_b1) D [] t_b1 (R_of lam_b1 vals_b1 mem_b1) mem_b1.2 σ1 r1 /\
    vm_ran Σ (ge_of vals_b3) D [] t_b3 (R_of lam_b3 vals_b3 mem_b3) mem_b3.2 σ2 r2 /\
    conv3_with run3_safe (compare_sort Σ) D (rs_side (ge_of vals_b1) (R_of lam_b1 vals_b1 mem_b1))
      (rs_side (ge_of vals_b3) (R_of lam_b3 vals_b3 mem_b3)) Conv 0
      (Model.st_heap σ1) r1 (Model.st_heap σ2) r2.
Proof.
move=> wfΣ HRG; pose MB : rew_meta prim_rules := {| rm_ok := prim_rules_ok; rm_guard := HRG |}.
have [σ1 [r1 [m1 [Hran1 Hr1]]]] := ran_b1.
have [σ2 [r2 [m2 [Hran2 Hr2]]]] := ran_b3.
rw acc_b1 in Hr1; rw acc_b3 in Hr2.
exists σ1, r1, σ2, r2; split => //; split => //.
refine (vm_conv_safe_check Σ wfΣ masks table (CB := ctors) (UB := univs) (MB := MB) (SR := prim_rew_sr MB)
  cs ids [] [] Conv
  M (ge_of vals_b1) (P_of lam_b1 vals_b1) t_b1 arr_T lam_b1 tab vals_b1 200 fuel M 40 mem_b1.1 mem_b1.2 σ1 r1
  M (ge_of vals_b3) (P_of lam_b3 vals_b3) t_b3 arr_T lam_b3 tab vals_b3 200 fuel M 40 mem_b3.1 mem_b3.2 σ2 r2
  (typed_b1 wfΣ) (typed_b3 wfΣ) eq_refl _ eq_refl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hran1 Hran2
  (conv_plain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plain_b Hr1 Hr2)).
all: first [exact: compile_program_fast_ok | exact: le_n | vm_eq].
Qed.

End Arrays.
