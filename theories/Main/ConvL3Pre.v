(** * The precondition of the C loop at every re-entry of the conversion test

    [run3_pre Sd σ0]: the precondition [ModelInt63.vm_safe_pi] of the C
    loop holds from [σ0] for every capacity that leaves [stack_threshold]
    free words above its stack ([CHECK_STACK(0)] at the entry of
    [rocq_interprete]). [conv3_pre_typed]: under the hypotheses of
    [ConvL3Typed.conv3_refines_typed] and the checks of the code of each
    side ([pre_ok]), a comparison [conv3] is a comparison whose runs all
    start from a state satisfying [run3_pre] ([conv3_with run3_safe]).

    The boundaries of a side are those of its compiled image and the
    MAKEACCU positions ([rs_B]), which the closures of [mk_fix_body3] run;
    the words compared are [ReprGood.wok] for them, in a heap whose cells
    are [cells_ok] and whose atom table has at least [na] entries
    ([rgood]); the foreign words of their readings are inert
    ([rreads_fgn]), which a run preserves by the hypothesis
    [fgn_run_ok]. *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound.
From VMC.Machine Require Import Capacity.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr SimSwitch Boundary ProgCheck.
From VMC.Refine Require Import ConvL3 ReprGood.
From VMC.Main Require Import Slice ConvM ConvL3Read ReadyDefs ConvL3Typed.
From VMC.Lambda Require Import Syntax Eval Conv Denote Ctable CtableSound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

Definition run3_pre (Sd : side) (σ0 : Model.state) : Prop :=
  forall cap, (length (Model.st_stack σ0) + stack_threshold <= cap)%nat ->
    ModelInt63.vm_safe_pi (sd_prog Sd) (sd_acc Sd) (sd_gdp Sd) cap σ0.

Definition run3_safe (Sd : side) (σ0 : Model.state) (h1 : heap) (r : Model.word) : Prop :=
  run3 Sd σ0 h1 r /\ run3_pre Sd σ0.

Section PrimTable.
Context `{PT : prim_table}.

Section Pre.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env) (D : odec).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Variables (R1 R2 : rside).
Hypotheses (HR1 : side_ok ge1 D (ccode Σ) R1) (HR2 : side_ok ge2 D (ccode Σ) R2)
  (Hrtbl1 : forall ci, ge_rtbl ge1 (ci_ind ci) = Conv.rtbl Σ ci)
  (Hrtbl2 : forall ci, ge_rtbl ge2 (ci_ind ci) = Conv.rtbl Σ ci).
(** The payloads of the fresh variables are inert words. *)
Hypothesis (Hpay : pay_inert D).

(** The boundaries of a side: its image and its MAKEACCU positions. *)
Definition rs_B (ge : glob_env) (R : rside) : Z -> bool :=
  CodeBound.with_makeaccu (Static.bset ge (rs_lam R)) (rs_prog ge R).

(** The checks of the code of a side, for an atom table of [na] entries. *)
Record pre_ok (ge : glob_env) (R : rside) (na : nat) : Prop := {
  po_wf : exists n, wf_lam n (rs_lam R);
  po_branches : StaticSyn.wf_branches (rs_lam R);
  po_link : Static.link_wf ge;
  po_vb : forall kn, CodeBound.vb (Static.bset ge (rs_lam R)) (ge_const_val ge kn);
  po_small : Boundary.prog_small (rs_prog ge R);
  po_stack : StackCheck.stack_ok (rs_prog ge R) (pg_globals (rs_P ge R)) = true;
  po_reentry : ProgCheck.reentry_check (rs_prog ge R) (Static.image_bounds ge (rs_lam R)) na = true;
  po_acc : rs_B ge R (rs_acc R) = true;
  po_stop : rs_B ge R (rs_stop R) = true;
  po_popstop : forall n p, rs_popstop R n = Some p -> rs_B ge R p = true }.

(** The keys of the foreign words of [x] are inert in [h]
    ([ReprGood.fgn_inert]): what [wok_of_repr] needs of a reading. *)
Definition rreads_fgn (ge : glob_env) (R : rside) sl X h w v : Prop :=
  exists x, rrepr R X h x w /\ rs_vrel ge R sl (sn_W X) v x /\ fgn_inert (rs_fw R) h x.

Definition rreadsU_fgn (ge : glob_env) (R : rside) sl X h w v : Prop :=
  exists x, rrepr R X h x w /\ (rs_vrel ge R sl (sn_W X) v x \/ uinst_rel ge v x) /\
    fgn_inert (rs_fw R) h x.

(** The heap of a snapshot: good cells, a good store whose foreign words
    are inert, as are those of the globals, an atom table of at least [na]
    entries. *)
Definition rgood (ge : glob_env) (R : rside) (na : nat) (X : snap) (h : heap) : Prop :=
  cells_ok (rs_B ge R) (sn_m X) h /\ forallb (CodeBound.cb (rs_B ge R)) (sn_sto X) /\
  Forall (fgn_cell (rs_fw R) h) (sn_sto X) /\
  Forall (fgn_inert (rs_fw R) h) (pg_globals (rs_P ge R)) /\
  SimSwitch.repr_gd_n (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) na (sn_m X) h.

(** The foreign words of the values of an L2 state are inert in [h]. *)
Definition fgn_item (fw : nat -> Model.word) (h : heap) (it : Values.stack_item) : Prop :=
  match it with Values.SVal v => fgn_inert fw h v | _ => True end.

Definition fgn_state (fw : nat -> Model.word) (h : heap) (s : Machine.state) : Prop :=
  fgn_inert fw h (Machine.st_accu s) /\ fgn_inert fw h (Machine.st_env s) /\
  Forall (fgn_item fw h) (Machine.st_sp s) /\ Forall (fgn_cell fw h) (Machine.st_store s).

(** The foreign words after a re-entry run: a run of the C loop from a
    state that refines an L2 state whose foreign words, and those of the
    globals, are inert, ends in a heap where the foreign words of the
    result, of the final store and of the globals are inert. *)
Definition fgn_run_ok (ge : glob_env) (R : rside) : Prop :=
  forall m σ0 s0 sf σ1 r,
    Repr.repr_state (rs_acc R) (rs_fw R) m σ0 s0 ->
    fgn_state (rs_fw R) (Model.st_heap σ0) s0 ->
    Forall (fgn_inert (rs_fw R) (Model.st_heap σ0)) (pg_globals (rs_P ge R)) ->
    Machine.star (rs_prog ge R) (pg_globals (rs_P ge R)) s0 sf ->
    Machine.step_rel (rs_prog ge R) (pg_globals (rs_P ge R)) sf (Machine.Halt sf) ->
    relations.rtc (ModelInt63.vm_step_pi (rs_prog ge R) (rs_acc R) (rs_gdp R)) σ0 σ1 ->
    Model.final (rs_prog ge R) σ1 r ->
    fgn_inert (rs_fw R) (Model.st_heap σ1) (Machine.st_accu sf) /\
    Forall (fgn_cell (rs_fw R) (Model.st_heap σ1)) (Machine.st_store sf) /\
    Forall (fgn_inert (rs_fw R) (Model.st_heap σ1)) (pg_globals (rs_P ge R)).

Variables (na1 na2 : nat).
Hypotheses (Hpre1 : pre_ok ge1 R1 na1) (Hpre2 : pre_ok ge2 R2 na2).

Theorem conv3_pre_typed pb k h1 w1 h2 w2 X1 X2 v1 v2 :
  fgn_run_ok ge1 R1 -> fgn_run_ok ge2 R2 ->
  conv3 (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2 ->
  rsnap ge1 (ccode Σ) R1 noslot X1 h1 -> rsnap ge2 (ccode Σ) R2 noslot X2 h2 ->
  rreads_fgn ge1 R1 noslot X1 h1 w1 v1 -> rreads_fgn ge2 R2 noslot X2 h2 w2 v2 ->
  vready Σ noslot k v1 -> vready Σ noslot k v2 ->
  rgood ge1 R1 na1 X1 h1 -> rgood ge2 R2 na2 X2 h2 ->
  wok (rs_B ge1 R1) (sn_m X1) h1 w1 -> wok (rs_B ge2 R2) (sn_m X2) h2 w2 ->
  conv3_with run3_safe (compare_sort Σ) D (rs_side ge1 R1) (rs_side ge2 R2) pb k h1 w1 h2 w2.
Proof.
Admitted. (* INTERFACE: to prove *)

End Pre.
End PrimTable.
