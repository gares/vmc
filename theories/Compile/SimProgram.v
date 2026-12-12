(** * Correctness of the whole compiler (M1 slice)

    [compile_program] (Emit.v) compiles a closed lambda term to word code,
    global data and a free-variable table. This file lifts the simulation of
    Sim.v (code in context, labels resolved by an arbitrary [lpos]) to the
    assembled program:
    - [assemble] places every emitted item where [placed] expects it, with
      labels resolved by [assoc_label] on the label table, provided every
      label is defined once ([compile_labels], SimLabels.v) and relocations
      are numbered consistently ([enter]);
    - [compile_program_correct]: if the term evaluates ([eval_ok]), the
      machine started at position 0, with the free variables in [rocq_env],
      reaches STOP with (a representation of) the value in [accu];
      [compile_program_correct_typed] gets [eval_ok] from typing
      (SimTyped.v), i.e. assumes only [eval] and well-typedness;
    - [compile_program_safe]: L2 safety, every state the machine reaches
      from the initial state can make a step (it is never stuck), and
      [run] halts. *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile SimLabels Sim.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.
Set Warnings "-spurious-ssr-injection".

Module L := VMC.Lambda.Eval.

(** ** Labels defined by emitted items *)

Fixpoint ldefs (its : list item) : list label :=
  match its with
  | [] => []
  | Ldef l :: its => l :: ldefs its
  | _ :: its => ldefs its
  end.

Lemma ldefs_app a b : ldefs (a ++ b) = ldefs a ++ ldefs b.
Proof. by elim: a => [|it a IH] //=; case: it => * /=; rw IH. Qed.

Lemma ldefs_concat ls : ldefs (concat ls) = concat (map ldefs ls).
Proof. by elim: ls => [|a ls IH] //=; rw ldefs_app IH. Qed.

Lemma ldefs_table tbl first k :
  ldefs (mapi_rec (fun i l => Lref l (Z.of_nat (first + i))) tbl k) = [].
Proof. by elim: tbl k => [|l tbl IH] k //=. Qed.

Lemma ldefs_emit_instr i : ldefs (emit_instr i) = deflabels [i].
Proof.
case: i => /=; intros; repeat (case: ifP => _ /=); try done.
all: try by match goal with x : structured_constant |- _ =>
  case: x => k /=; repeat (case: ifP => _ /=) end.
all: by rw ldefs_app /out_table /mapi !ldefs_table.
Qed.

Lemma deflabels_fusable l : forallb fusable l -> deflabels l = [].
Proof. by elim: l => [|i l IH] //=; case: i => //= *; apply: IH. Qed.

Lemma step1_ldefs i l : ldefs (step1 (i :: l)).1 = deflabels [i].
Proof.
have Hdef : forall i l, ~~ (match i with Kpush | Kpop _ | Kpushfields _ => true | _ => false end) ->
    step1 (i :: l) = (emit_instr i, l) by case.
case Hi: (match i with Kpush | Kpop _ | Kpushfields _ => true | _ => false end).
- case: i Hi => // [_|n _|n _].
  + case: l => [|i l] //; case: i => // [n|n|[k]] /=.
    * by case: push_acc_chain => nb c'; repeat (case: ifP => _ /=).
    * by case: push_envacc_chain => nb c'; repeat (case: ifP => _ /=).
    * by repeat (case: ifP => _ /=).
  + by case: l => [|[] l].
  + by case: n => [|[|n]] //=; case: is_accu_dead.
- by rw Hdef ?Hi //; apply: ldefs_emit_instr.
Qed.

Lemma step1_labels l : deflabels l = ldefs (step1 l).1 ++ deflabels (step1 l).2.
Proof.
case: l => [|i l] //; rw step1_ldefs.
case Hpf: (match i with Kpushfields 1 => is_accu_dead l | _ => false end).
  by case: i Hpf => // -[|[|n]] // Hd; rw /= Hd.
have Hnpf : ~ (exists c, i :: l = Kpushfields 1 :: c /\ is_accu_dead c).
  by move=> [c [[Ei El] Hd]]; subst; rw Hd in Hpf.
have [W [E [HW0 Hsh]]] := step1_window (i :: l) ltac:(discriminate) Hnpf.
case: W E HW0 Hsh => [|w W'] E HW0 Hsh; first by [].
have Ew : w = i by case: E.
subst w.
have HW : deflabels W' = [] by case: Hsh => [[n [_ ->]]|/deflabels_fusable].
by rw {1}E -app_comm_cons deflabels_cons deflabels_app HW.
Qed.

Lemma emit_ldefs l : ldefs (emit_code l) = deflabels l.
Proof.
have [n Hn] : exists n, need l < n by exists (S (need l)).
elim: n l Hn => [|n IH] l Hn; first lia.
case: l Hn => [|i l] Hn //.
rw emit_code_step ldefs_app (step1_labels (i :: l)) IH //.
have := need_step1 (i :: l) ltac:(discriminate); lia.
Qed.

(** ** Relocations *)

Lemma eqb_reloc_table_eq t1 t2 : eqb_reloc_table t1 t2 -> t1 = t2.
Proof.
rw /eqb_reloc_table => /andP [H _]; elim: t1 t2 H => [|[a b] t1 IH] [|[a' b'] t2] //=.
by move=> /andP [/andP [/Nat.eqb_eq -> /Nat.eqb_eq ->] /IH ->].
Qed.

Lemma eqb_reloc_info_eq r1 r2 : eqb_reloc_info r1 r2 -> r1 = r2.
Proof.
case: r1 r2 => [[t1 c1 m1]|[k1]] [[t2 c2 m2]|[k2]] //=.
- rw /eqb_annot_switch /= => /andP [/andP [/eqb_reloc_table_eq -> /Bool.eqb_prop ->]
    /Nat.eqb_eq ->] //.
- by move=> /Nat.eqb_eq ->.
Qed.

Lemma find_reloc_spec r tbl k i :
  find_reloc r tbl k = Some i -> k <= i /\ nth_error tbl (i - k) = Some r.
Proof.
elim: tbl k => [|r' tbl IH] k //=.
case E: eqb_reloc_info => [|].
- by move=> [<-]; rw Nat.sub_diag (eqb_reloc_info_eq _ _ E).
- move=> /IH [Hk Hn]; split; first lia.
  by rw (_ : i - k = S (i - S k)) //; lia.
Qed.

Lemma enter_spec r relocs id relocs1 :
  enter r relocs = (id, relocs1) ->
  (exists R, relocs1 = relocs ++ R) /\ nth_error relocs1 id = Some r.
Proof.
rw /enter; case E: find_reloc => [i|] [<- <-].
- have [_ Hn] := find_reloc_spec _ _ _ _ E; rw Nat.sub_0_r in Hn.
  by split => //; exists []; rw app_nil_r.
- split; first by exists [r].
  by rw nth_error_app2 // Nat.sub_diag.
Qed.

(** ** Placement by [assemble] *)

Lemma assoc_label_In tbl l p : NoDup (map fst tbl) -> In (l, p) tbl -> assoc_label l tbl = p.
Proof.
elim: tbl => [|[l' p'] tbl IH] //= /NoDup_cons_iff [Hn Hd] [[-> ->]|Hin].
- by rw Nat.eqb_refl.
- case: Nat.eqb_spec => [El|_]; last exact: IH.
  by subst l'; exfalso; apply: Hn; apply/in_map_iff; exists (l, p).
Qed.

Lemma label_positions_fst pos its : map fst (label_positions pos its) = ldefs its.
Proof. by elim: its pos => [|it its IH] pos //=; case: it => * /=; rw IH. Qed.

Lemma assemble_placed c F lbls its : forall pos relocs ws relocs',
  assemble lbls pos its relocs = (ws, relocs') ->
  (forall k, fetch c (pos + Z.of_nat k) = nth_error ws k) ->
  (exists F', F = relocs' ++ F') ->
  (forall l p, In (l, p) (label_positions pos its) -> assoc_label l lbls = p) ->
  placed c (globals F) (fun l => assoc_label l lbls) pos its /\ exists R, relocs' = relocs ++ R.
Proof.
elim: its => [|it its IH] pos relocs ws relocs' /=.
  by case=> _ <- _ _ _; split => //; exists []; rw app_nil_r.
have Hsh : forall ws0 w, (forall k, fetch c (pos + Z.of_nat k) = nth_error (w :: ws0) k) ->
    fetch c pos = Some w /\ forall k, fetch c (pos + 1 + Z.of_nat k) = nth_error ws0 k.
  move=> ws0 w Hc; split; first by have := Hc 0; rw Z.add_0_r.
  by move=> k; have := Hc (S k); rw (_ : (pos + Z.of_nat (S k) = pos + 1 + Z.of_nat k)%Z) //; lia.
case: it => [w|l back|l|r] /=.
- case E: assemble => [ws0 r0] [<- <-] Hc HF Hl.
  have [Hf Hc'] := Hsh _ _ Hc.
  have [Hp HR] := IH _ _ _ _ E Hc' HF Hl.
  by split.
- case E: assemble => [ws0 r0] [<- <-] Hc HF Hl.
  have [Hf Hc'] := Hsh _ _ Hc.
  have [Hp HR] := IH _ _ _ _ E Hc' HF Hl.
  by split.
- move=> E Hc HF Hl.
  have [Hp HR] := IH _ _ _ _ E Hc HF (fun l p H => Hl l p (or_intror H)).
  by split => //; split => //; apply: Hl; left.
- case Ee: enter => [id relocs1]; case E: assemble => [ws0 r0] [<- <-] Hc HF Hl.
  have [Hf Hc'] := Hsh _ _ Hc.
  have [Hp [R2 HR2]] := IH _ _ _ _ E Hc' HF Hl.
  have [[R1 HR1] Hid] := enter_spec _ _ _ _ Ee.
  split; last by exists (R1 ++ R2); rw HR2 HR1 app_assoc.
  split => //; exists id; split => //.
  move: HF => [F' ->]; rw /globals map_app nth_error_app1.
    by rw length_map; apply: nth_error_Some_length (_ : nth_error r0 id = Some r);
      rw HR2 nth_error_app1 //; apply: nth_error_Some_length Hid.
  by rw nth_error_map HR2 nth_error_app1 ?Hid //; apply: nth_error_Some_length Hid.
Qed.

(** The segments of a program, placed one after the other. *)
Lemma placed_segments c gd lpos q segs :
  placed c gd lpos q (concat (map emit_code segs)) ->
  forall seg, In seg segs -> Placed c gd lpos seg.
Proof.
elim: segs q => [|s segs IH] q //= /placed_app [Hs Hr] seg [<-|Hin].
- by exists q.
- exact: IH Hr _ Hin.
Qed.
