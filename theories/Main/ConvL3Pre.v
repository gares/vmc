(** * The precondition of the C loop at every re-entry of the conversion test

    [run3_pre Sd σ0]: the precondition [ModelParrayStep.vm_safe_pa] of the C
    loop holds from [σ0] for every capacity that leaves [stack_threshold]
    free words above its stack ([CHECK_STACK(0)] at the entry of
    [rocq_interprete]). [ConvL3PreInd.conv3_pre_typed]: under the hypotheses of
    [ConvL3Typed.conv3_refines_typed] and the checks of the code of each
    side ([pre_ok]), a comparison [conv3] is a comparison whose runs all
    start from a state satisfying [run3_pre] ([conv3_with run3_safe]).

    The boundaries of a side are those of its compiled image and the
    positions of its MAKEACCU fragments ([rs_Bc]), which the closures of
    [mk_fix_body3] run, and the code pointers of the values compared are
    among those that are good entries for the array literals ([rs_B]):
    the re-entry positions the test takes from the code (labels,
    fragments) pass [ProgCheck.reentry_lit_check];
    the words compared are [ReprGood.wok] for them, in a heap whose cells
    are [cells_ok], whose blocks point into it ([GC.heap_ptrs]) and whose
    atom table has at least [na] entries ([rgood]); the foreign words of
    their readings are inert ([rreads_fgn]). *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound.
From VMC.Machine Require Import Capacity.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model ModelParrayStep GC.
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
    ModelParrayStep.vm_safe_pa (sd_prog Sd) (sd_lit Sd) (sd_acc Sd) (sd_gdp Sd) cap σ0.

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

(** The boundaries of a side: its image and its MAKEACCU fragments. *)
Definition rs_Bc (ge : glob_env) (R : rside) : Z -> bool :=
  CodeBound.with_frags (Static.bset ge (rs_lam R)) (makeaccu_bounds (rs_P ge R)).

(** The boundaries that are good entries for the array literals: those
    of the code pointers of the values compared. *)
Definition rs_B (ge : glob_env) (R : rside) (q : Z) : bool :=
  rs_Bc ge R q && ProgCheck.lit_goodB (rs_prog ge R) q.

(** The positions of the labels of the image (and 0, that of a label
    the image does not define). *)
Definition label_starts (ge : glob_env) (lam : lambda) : list Z :=
  0%Z :: map snd (label_positions 0 (prog_items ge lam)).

Lemma label_starts_lpos ge lam l : In (prog_lpos ge lam l) (label_starts ge lam).
Proof using.
rw /prog_lpos /label_starts.
case: (Static.assoc_label_in l (label_positions 0 (prog_items ge lam))) => [->|[l' H]]; first by left.
by right; apply: (in_map snd _ (l', _) H).
Qed.

(** The checks of the code of a side, for an atom table of [na] entries. *)
Record pre_ok (ge : glob_env) (R : rside) (na : nat) : Prop := {
  po_wf : exists n, wf_lam n (rs_lam R);
  po_branches : StaticSyn.wf_branches (rs_lam R);
  po_link : Static.link_wf ge;
  po_vb : forall kn, CodeBound.vb (Static.bset ge (rs_lam R)) (ge_const_val ge kn);
  po_small : Boundary.prog_small (rs_prog ge R);
  po_stack : StackCheck.stack_ok (rs_prog ge R) (pg_globals (rs_P ge R)) = true;
  po_reentry : ProgCheck.reentry_check (rs_prog ge R) (Static.image_bounds ge (rs_lam R))
    (makeaccu_bounds (rs_P ge R)) na = true;
  po_lit : ProgCheck.lit_check (rs_prog ge R) (pg_globals (rs_P ge R)) = true;
  po_reentry_lit : ProgCheck.reentry_lit_check (rs_prog ge R)
    (label_starts ge (rs_lam R) ++ makeaccu_bounds (rs_P ge R)) = true;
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

(** The heap of a snapshot: good cells, a good store whose mapped cells
    have inert foreign words, as have the globals, an atom table of at
    least [na] entries, and no block with a dangling pointer. *)
Definition rgood (ge : glob_env) (R : rside) (na : nat) (X : snap) (h : heap) : Prop :=
  cells_ok (rs_B ge R) (sn_m X) h /\ forallb (CodeBound.cb (rs_B ge R)) (sn_sto X) /\
  fgn_store (rs_fw R) (sn_m X) h (sn_sto X) /\
  Forall (fgn_inert (rs_fw R) h) (pg_globals (rs_P ge R)) /\
  SimSwitch.repr_gd_n (pg_globals (rs_P ge R)) (rs_acc R) (rs_fw R) (rs_gdp R) na (sn_m X) h /\
  GC.heap_ptrs h.

End Pre.
End PrimTable.
