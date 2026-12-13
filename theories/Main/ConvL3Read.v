(** * Reading the words of the L3 conversion test as L1 values

    The definitions shared by the refinement of Refine/ConvL3.v (the L3
    model of [vconv.ml]) into Main/ConvM.v's [conv_val_m]:

    - [rside]: one side of the comparison as the refinement sees it: the
      program [compile_program ge rs_lam] the words come from, the atom-key
      map [rs_ak] (of [Sim.vrel]), the L3 representation parameters
      [rs_acc], [rs_fw] (of [Repr.repr_val]), [rocq_global_data] at
      [rs_gdp], and the code fragments of vm.ml ([rs_stop],
      [rs_popstop]); [rs_side] is the L3 [side] it runs.
    - [rreads R h w v]: the word [w] in the heap [h] represents an L2 value
      related to the L1 value [v] ([Main.reads] on a heap).
    - [side_ok]: the hypotheses on a side: the code facts of the
      refinement ([prog_acc], [prog_int32]), vm.ml's code fragments
      ([stop_at], [popstop_at], as in Main/Reentry.v), the OCaml payloads
      of atoms read as the L1 atoms the foreign words stand for
      ([so_rel_key], [so_rel_fw], [so_ind], [so_sort]), and the reloc
      table of every switch annotation is the one of its inductive type
      in [ge] ([so_annot]: true of the compiler, Bytegen.v's
      [mk_annot_switch (ge_rtbl env (ci_ind ci)) ...]; [Sim.switch_code]
      does not record it).
    - [conv_ready Σ k v]: the L1 value [v] is a value of the fragment the
      L3 model reads (no fixpoint; every stuck match is stuck on an
      accumulator; the non-constant constructors of matched inductive
      types have tags below 245, as [Sim.vr_block] requires), and every
      re-entry [vconv.ml] may make on it, and on the results, recursively,
      terminates in L1 with an [_ok] run (an evaluation respecting block
      arities, which the machine can carry out): the application of a
      closure to [m] fresh variables ([m] at most its arity), of an
      accumulator to one, the return type of a stuck match, and the
      branches of a stuck match on each constructor applied to fresh
      variables. It is the counterpart, for the re-entries of the
      comparison, of the hypothesis [Hterm] (L1 termination) of the main
      theorem; it is coinductive since the re-entries of the results are
      re-entries again.
    - [whd_reads], [atom_reads], [zip_reads]: the head normal forms of
      Refine/ConvL3.v read as the L1 values, atoms and zippers of
      Lambda/Conv.v. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch.
From VMC.Lambda Require Import Syntax Eval Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** L1 readiness of a value for the comparison *)

Section Ready.
Context {cf : checker_flags} (Σ : global_env_ext).

CoInductive conv_ready : nat -> value -> Prop :=
| cr_int k n : conv_ready k (Vint n)
| cr_block k tag vs :
    (forall v, In v vs -> conv_ready k v) -> conv_ready k (Vblock tag vs)
| cr_clos k ρ n b :
    (forall m, 0 < m -> m <= n -> exists w, apply_ok (Vclos ρ n b) (fresh k m) w) ->
    (forall m w, 0 < m -> m <= n -> apply_ok (Vclos ρ n b) (fresh k m) w ->
       conv_ready (k + m) w) ->
    conv_ready k (Vclos ρ n b)
| cr_accu k a args :
    atom_ready k a -> (forall v, In v args -> conv_ready k v) ->
    (forall w, apply_ok (Vaccu a args) [fresh_var k] w -> conv_ready (S k) w) ->
    conv_ready k (Vaccu a args)

with atom_ready : nat -> atom -> Prop :=
| ar_rel k n : atom_ready k (Arel n)
| ar_sort k s : atom_ready k (Asort s)
| ar_ind k ind : atom_ready k (Aind ind)
| ar_switch k a args ci ρ pt brs :
    conv_ready k (Vaccu a args) ->
    (exists vt, eval_ok ρ pt vt) ->
    (forall vt, eval_ok ρ pt vt -> conv_ready k vt) ->
    (forall tag ar, In (tag, ar) (Conv.rtbl Σ ci) -> 0 < ar -> tag < last_non_constant_constructor_tag) ->
    (forall tag ar, In (tag, ar) (Conv.rtbl Σ ci) ->
       exists w, run_switch_ok ρ brs (branch_arg k tag ar) w) ->
    (forall tag ar w, In (tag, ar) (Conv.rtbl Σ ci) ->
       run_switch_ok ρ brs (branch_arg k tag ar) w -> conv_ready (k + ar) w) ->
    atom_ready k (Aswitch (Vaccu a args) ci ρ pt brs).

(** The clauses of [ar_switch] on a zipper. *)
Definition switch_ready (k : nat) (ci : case_info) (ρ : env) (pt : lambda) (brs : lam_branches)
    : Prop :=
  (exists vt, eval_ok ρ pt vt) /\
  (forall vt, eval_ok ρ pt vt -> conv_ready k vt) /\
  (forall tag ar, In (tag, ar) (Conv.rtbl Σ ci) -> 0 < ar -> tag < last_non_constant_constructor_tag) /\
  (forall tag ar, In (tag, ar) (Conv.rtbl Σ ci) ->
     exists w, run_switch_ok ρ brs (branch_arg k tag ar) w) /\
  (forall tag ar w, In (tag, ar) (Conv.rtbl Σ ci) ->
     run_switch_ok ρ brs (branch_arg k tag ar) w -> conv_ready (k + ar) w).

Definition zip_ready (k : nat) (z : zipper) : Prop :=
  match z with
  | Zapp vs => forall v, In v vs -> conv_ready k v
  | Zswitch ci ρ pt brs => switch_ready k ci ρ pt brs
  | Zfix _ _ _ _ => False
  end.

End Ready.

(** ** A side of the comparison *)

Record rside := mk_rside {
  rs_lam : lambda;
  rs_ak : nat -> nat;
  rs_acc : Z;
  rs_fw : nat -> Model.word;
  rs_gdp : Model.word;
  rs_stop : Z;
  rs_popstop : nat -> option Z }.

Section Side.
Variables (ge : glob_env) (D : odec).

Definition rs_P (R : rside) : program := compile_program ge (rs_lam R).
Definition rs_prog (R : rside) : list Z := pg_code (rs_P R).

Definition rs_side (R : rside) : side :=
  mk_side (rs_prog R) (rs_acc R) (rs_gdp R) (rs_stop R) (rs_popstop R).

Definition rs_vrel (R : rside) : value -> Values.value -> Prop :=
  Sim.vrel ge (rs_prog R) (pg_globals (rs_P R)) (prog_lpos ge (rs_lam R)) (rs_ak R).
Definition rs_arel (R : rside) : atom -> Values.value -> Prop :=
  Sim.arel ge (rs_prog R) (pg_globals (rs_P R)) (prog_lpos ge (rs_lam R)) (rs_ak R).

Definition rrepr (R : rside) (h : heap) : Values.value -> Model.word -> Prop :=
  Repr.repr_val (rs_acc R) (rs_fw R) h.

(** [w] in [h] reads as the L1 value [v]. *)
Definition rreads (R : rside) (h : heap) (w : Model.word) (v : value) : Prop :=
  exists x, rrepr R h x w /\ rs_vrel R v x.

(** [h] loads the global data of the program at [rs_gdp]. *)
Definition rgd (R : rside) (h : heap) : Prop :=
  repr_gd (rs_acc R) (rs_fw R) (pg_globals (rs_P R)) (rs_gdp R) h.

(** The L2 zipper of a switch atom of the program. *)
Definition switch_atom (acc : Values.value) (typ swp : Z) (annot : Values.value)
    (saved : list Values.value) (envv : Values.value) : Values.value :=
  Values.Vblock Values.atom_switch_tag
    [acc; Values.Vblock Values.default_tag
            [Values.Vcode (Values.Cpos typ); Values.Vcode (Values.Cpos swp); annot;
             Values.Vblock Values.default_tag saved; envv]].

Record side_ok (R : rside) : Prop := {
  so_acc : prog_acc (rs_acc R) (rs_prog R);
  so_int32 : prog_int32 (rs_prog R);
  so_stop : stop_at (rs_prog R) (rs_stop R);
  so_popstop : forall n p, rs_popstop R n = Some p -> popstop_at (rs_prog R) n p;
  so_rel_key : forall key n, dec_rel D (rs_fw R key) = Some n -> rs_ak R key = n;
  so_rel_fw : forall p n, dec_rel D p = Some n -> exists key, p = rs_fw R key /\ rs_ak R key = n;
  so_ind : forall ind i, dec_ind D (rs_fw R (ge_ind_key ge ind)) = Some i -> i = ind;
  so_sort : forall s s', dec_sort D (rs_fw R (ge_sort_key ge s)) = Some s' -> s' = s;
  so_annot : forall acc ci ρ pt brs xacc typ swp annot saved envv an,
    rs_arel R (Aswitch acc ci ρ pt brs) (switch_atom xacc typ swp annot saved envv) ->
    annot = value_of_annot an -> Bytecodes.rtbl an = ge_rtbl ge (ci_ind ci) }.

(** ** Readings of head normal forms *)

Definition atom_reads (R : rside) (a3 : atom3) (a : atom) : Prop :=
  match a3, a with
  | A3id p, Arel n => exists key, p = rs_fw R key /\ rs_ak R key = n
  | A3ind p, Aind ind => p = rs_fw R (ge_ind_key ge ind)
  | A3sort p, Asort s => p = rs_fw R (ge_sort_key ge s)
  | _, _ => False
  end.

Definition zip_reads (R : rside) (h : heap) (z3 : zip3) (z : zipper) : Prop :=
  match z3, z with
  | Z3app ws, Zapp vs => Forall2 (rreads R h) ws vs
  | Z3switch zw, Zswitch ci ρ pt brs =>
      exists acc xacc xz, rs_arel R (Aswitch acc ci ρ pt brs)
                            (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
        rrepr R h xz zw
  | _, _ => False
  end.

Definition whd_reads (R : rside) (h : heap) (d : whd3) (v : value) : Prop :=
  match d with
  | W3const n => v = Vint (Z.to_nat n) /\ (0 <= n)%Z
  | W3prod dw cw => exists vd vc, v = Vblock 0 [vd; vc] /\ rreads R h dw vd /\ rreads R h cw vc
  | W3block t fs =>
      exists vs, v = Vblock (Z.to_nat t) vs /\ (0 < t)%Z /\ Forall2 (rreads R h) fs vs
  | W3fun f => rreads R h f v /\ exists ρ n b, v = Vclos ρ n b
  | W3accu w a stk =>
      rreads R h w v /\ exists la args lh lstk, v = Vaccu la args /\
        whd_accu la args [] = (lh, lstk) /\ atom_reads R a lh /\
        Forall2 (zip_reads R h) stk lstk
  end.

(** The table of a switch annotation as [read_annot] decodes it. *)
Definition rtbl_z (rt : reloc_table) : list (Z * Z) :=
  map (fun p => (Z.of_nat p.1, Z.of_nat p.2)) rt.

End Side.
