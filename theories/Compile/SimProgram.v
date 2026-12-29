(** * Correctness of the whole compiler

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
      [run] halts;
    - [compile_program_dyn], [compile_program_pending]: every such state
      meets the dynamic conditions of the C handlers ([Dyn.dyn]) and has
      its pending arguments ([rocq_extra_args]) on the stack, if the
      initial state has.

    Global constants: evaluation reads the table [G] of the compiled
    bodies of the constants, and the theorems assume the linking
    hypothesis [const_slots] (Sim.v) on the global data. The value of a
    defined constant is a value of its own code (e.g. a closure pointing
    into it), which the linker places outside the code of the term.
    [compile_program] (Emit.v) is therefore the linked code image: the
    program's code at position 0, then the code of the bodies of the
    linked constants ([ge_link ge], Bytegen.image_segments), with one
    global data table; [prog_lpos] resolves the labels of the whole image.
    The program's own items ([term_items]) are placed in it with no
    assumption on the linked bodies ([program_placed]: a label of the
    program is resolved by its first definition), the whole image when the
    bodies satisfy [wf_lam] ([image_placed], [SimLabels.image_labels]).
    The theorems with suffix [_ext] run the program inside any code [c]
    and global data [gd] that extend the image's ([is_prefix (pg_code P) c],
    [is_prefix (pg_globals P) gd]), with any label positions [lpos] that
    agree with the image's on its labels ([prog_labels]). The theorems
    without suffix are the special case of the image itself. *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From Corelib Require Uint63Axioms.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Machine Require Dyn.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile SimLabels Sim.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
Import ListNotations.

Open Scope nat_scope.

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
  case: x => * /=; repeat (case: ifP => _ /=) end.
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
  + case: l => [|i l] //; case: i => // [n|n|n|cst] /=.
    * by case: push_acc_chain => nb c'; repeat (case: ifP => _ /=).
    * by case: push_envacc_chain => nb c'; repeat (case: ifP => _ /=).
    * by repeat (case: ifP => _ /=).
    * by case: cst => * /=; repeat (case: ifP => _ /=).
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
case: W E HW0 Hsh => [|w W'] E HW0 Hsh //.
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

Lemma eqb_sconst_eq c1 c2 : eqb_sconst c1 c2 -> c1 = c2.
Proof.
elim/sconst_ind_all: c1 c2 => [t1|t1 a1 IH|i1] [t2|t2 a2|i2] //=; first by move=> /Nat.eqb_eq ->.
  move=> /andP [/Nat.eqb_eq -> Ha]; congr SCblock.
  elim: a1 a2 IH Ha => [|x1 a1 IHa] [|x2 a2] //= /Forall_cons_iff [Hx IH] /andP [/Hx -> /IHa ->] //.
by move=> /Uint63Axioms.eqb_correct ->.
Qed.

Lemma eqb_structured_constant_eq c1 c2 : eqb_structured_constant c1 c2 -> c1 = c2.
Proof.
case: c1 c2 => [k1|s1|i1|v1|u1|l1|b1] [k2|s2|i2|v2|u2|l2|b2] H; try discriminate H.
- by rw ((proj1 (Nat.eqb_eq k1 k2)) H).
- by rw (eqb_eq s1 s2 H).
- by rw (eqb_eq i1 i2 H).
- by rw (eqb_sconst_eq v1 v2 H).
- by rw (Uint63Axioms.eqb_correct u1 u2 H).
- by rw (eqb_eq l1 l2 H).
- by have [->] := eqb_sconst_eq (SCblock 0 b1) (SCblock 0 b2) H.
Qed.

Lemma eqb_reloc_info_eq r1 r2 : eqb_reloc_info r1 r2 -> r1 = r2.
Proof.
case: r1 r2 => [[t1 c1 m1]|k1|kn1|o1] [[t2 c2 m2]|k2|kn2|o2] //=.
- rw /eqb_annot_switch /= => /andP [/andP [/eqb_reloc_table_eq -> /Bool.eqb_prop ->]
    /Nat.eqb_eq ->] //.
- by move=> /eqb_structured_constant_eq ->.
- by move=> H; rw (eqb_eq kn1 kn2 H).
- by move=> /arr_op_eqb_spec ->.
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

(** The marks of the items agree with the literal table [tbl]. *)
Fixpoint marks_ok (tbl : list Z) (q : Z) (its : list item) : Prop :=
  match its with
  | [] => True
  | Lmark b :: its => existsb (Z.eqb (q - 2)) tbl = b /\ marks_ok tbl q its
  | it :: its => marks_ok tbl (q + item_size it) its
  end.

Lemma marks_ok_app tbl q a b : marks_ok tbl q (a ++ b) -> marks_ok tbl q a.
Proof.
elim: a q => [|it a IH] q //=.
case: it => [w|l bk|l|r|bm] /=; [exact: IH..|by case=> ? /IH].
Qed.

Lemma assemble_placed ge c F lbls its : forall pos relocs ws relocs',
  assemble lbls pos its relocs = (ws, relocs') ->
  (forall k, fetch c (pos + Z.of_nat k) = nth_error ws k) ->
  (exists F', F = relocs' ++ F') ->
  (forall l p, In (l, p) (label_positions pos its) -> assoc_label l lbls = p) ->
  marks_ok (clit c) pos its ->
  placed ge c (globals ge F) (fun l => assoc_label l lbls) pos its /\ exists R, relocs' = relocs ++ R.
Proof.
elim: its => [|it its IH] pos relocs ws relocs' /=.
  by case=> _ <- _ _ _; split => //; exists []; rw app_nil_r.
have Hsh : forall ws0 w, (forall k, fetch c (pos + Z.of_nat k) = nth_error (w :: ws0) k) ->
    fetch c pos = Some w /\ forall k, fetch c (pos + 1 + Z.of_nat k) = nth_error ws0 k.
  move=> ws0 w Hc; split; first by have := Hc 0; rw Z.add_0_r.
  by move=> k; have := Hc (S k); rw (_ : (pos + Z.of_nat (S k) = pos + 1 + Z.of_nat k)%Z) //; lia.
case: it => [w|l back|l|r|b] /=.
- case E: assemble => [ws0 r0] [<- <-] Hc HF Hl Hm.
  have [Hf Hc'] := Hsh _ _ Hc.
  have [Hp HR] := IH _ _ _ _ E Hc' HF Hl Hm.
  by split.
- case E: assemble => [ws0 r0] [<- <-] Hc HF Hl Hm.
  have [Hf Hc'] := Hsh _ _ Hc.
  have [Hp HR] := IH _ _ _ _ E Hc' HF Hl Hm.
  by split.
- move=> E Hc HF Hl; rw Z.add_0_r => Hm.
  have [Hp HR] := IH _ _ _ _ E Hc HF (fun l p H => Hl l p (or_intror H)) Hm.
  by split => //; split => //; apply: Hl; left.
- case Ee: enter => [id relocs1]; case E: assemble => [ws0 r0] [<- <-] Hc HF Hl Hm.
  have [Hf Hc'] := Hsh _ _ Hc.
  have [Hp [R2 HR2]] := IH _ _ _ _ E Hc' HF Hl Hm.
  have [[R1 HR1] Hid] := enter_spec _ _ _ _ Ee.
  split; last by exists (R1 ++ R2); rw HR2 HR1 app_assoc.
  split => //; exists id; split => //.
  move: HF => [F' ->]; rw /globals map_app nth_error_app1.
    by rw length_map; apply: nth_error_Some_length (_ : nth_error r0 id = Some r);
      rw HR2 nth_error_app1 //; apply: nth_error_Some_length Hid.
  by rw nth_error_map HR2 nth_error_app1 ?Hid //; apply: nth_error_Some_length Hid.
- move=> E Hc HF; rw Z.add_0_r => Hl [Hb Hm].
  have [Hp HR] := IH _ _ _ _ E Hc HF Hl Hm.
  by split.
Qed.

(** Assembling a concatenation. *)
Lemma assemble_app lbls pos a b relocs :
  assemble lbls pos (a ++ b) relocs =
  let '(ws1, r1) := assemble lbls pos a relocs in
  let '(ws2, r2) := assemble lbls (pos + isize a) b r1 in (ws1 ++ ws2, r2).
Proof.
elim: a pos relocs => [|it a IH] pos relocs /=.
  by rw Z.add_0_r; case: assemble.
have E1 : (pos + (1 + isize a) = pos + 1 + isize a)%Z by lia.
have E0 : (pos + (0 + isize a) = pos + isize a)%Z by lia.
case: it => [w|l bk|l|r|bm]; cbn [assemble item_size]; rw ?E1 ?E0 ?IH.
- case: (assemble lbls (pos + 1) a relocs) => ws1 r1.
  by case: (assemble lbls (pos + 1 + isize a) b r1).
- case: (assemble lbls (pos + 1) a relocs) => ws1 r1.
  by case: (assemble lbls (pos + 1 + isize a) b r1).
- by [].
- case: enter => id r0. rw IH. case: (assemble lbls (pos + 1) a r0) => ws1 r1.
  by case: (assemble lbls (pos + 1 + isize a) b r1).
- by [].
Qed.

(** [assemble] only adds relocations. *)
Lemma assemble_relocs lbls pos its relocs ws relocs' :
  assemble lbls pos its relocs = (ws, relocs') -> exists R, relocs' = relocs ++ R.
Proof.
elim: its pos relocs ws relocs' => [|it its IH] pos relocs ws relocs' /=.
  by case=> _ <-; exists []; rw app_nil_r.
case: it => [w|l bk|l|r|bm]; cbn [assemble].
- by case E: assemble => [ws0 r0] [_ <-]; exact: IH E.
- by case E: assemble => [ws0 r0] [_ <-]; exact: IH E.
- exact: IH.
- case Ee: enter => [id r1]; case E: assemble => [ws0 r0] [_ <-].
  have [[R1 HR1] _] := enter_spec _ _ _ _ Ee.
  have [R2 ->] := IH _ _ _ _ E. by exists (R1 ++ R2); rw HR1 app_assoc.
- exact: IH.
Qed.

Lemma label_positions_app q a b :
  label_positions q (a ++ b) = label_positions q a ++ label_positions (q + isize a) b.
Proof.
elim: a q => [|it a IH] q /=; first by rw Z.add_0_r.
have E1 : (q + (1 + isize a) = q + 1 + isize a)%Z by lia.
have E0 : (q + (0 + isize a) = q + isize a)%Z by lia.
by case: it => [w|l bk|l|r|bm]; cbn [item_size]; rw ?E1 ?E0 ?Z.add_0_r IH.
Qed.

Lemma assoc_label_app_in l A B :
  In l (map fst A) -> assoc_label l (A ++ B) = assoc_label l A.
Proof.
elim: A => [|[l' p] A IH] //= [El|Hin].
- by subst l'; rw Nat.eqb_refl.
- by case: Nat.eqb => //; exact: IH.
Qed.

(** The segments of a program, placed one after the other. *)
Lemma placed_segments ge c gd lpos q segs :
  placed ge c gd lpos q (concat (map emit_code segs)) ->
  forall seg, In seg segs -> Placed ge c gd lpos seg.
Proof.
elim: segs q => [|s segs IH] q //= /placed_app [Hs Hr] seg [<-|Hin].
- by exists q.
- exact: IH Hr _ Hin.
Qed.

(** ** Placement in extended code *)

(** The labels used by emitted items (defined or referenced). *)
Fixpoint ilabels (its : list item) : list label :=
  match its with
  | [] => []
  | Lref l _ :: its | Ldef l :: its => l :: ilabels its
  | _ :: its => ilabels its
  end.

Lemma ilabels_app a b : ilabels (a ++ b) = ilabels a ++ ilabels b.
Proof. by elim: a => [|it a IH] //=; case: it => * /=; rw IH. Qed.

(** Placement depends on the label positions of the labels used only. *)
Lemma placed_lpos ge c gd lpos lpos' q its :
  (forall l, In l (ilabels its) -> lpos l = lpos' l) ->
  placed ge c gd lpos q its -> placed ge c gd lpos' q its.
Proof.
elim: its q => [|it its IH] q //=.
case: it => [w|l bk|l|r|bm] /= Hl.
- by case=> H1 H2; split => //; apply: IH H2 => l' H; apply: Hl.
- case=> H1 H2; split; first by rw -(Hl l (or_introl erefl)).
  by apply: IH H2 => l' H; apply: Hl; right.
- case=> H1 H2; split; first by rw -(Hl l (or_introl erefl)).
  by apply: IH H2 => l' H; apply: Hl; right.
- by case=> H1 H2; split => //; apply: IH H2.
- by case=> H1 H2; split => //; apply: IH H2.
Qed.

Lemma fetch_prefix (c c' : code) q w : is_prefix c c' -> fetch c q = Some w -> fetch c' q = Some w.
Proof.
move=> [rest E]; rw /fetch E; case: Z.ltb => //.
by move=> H; rw nth_error_app1 //; apply: nth_error_Some_length H.
Qed.

Lemma nth_error_prefix {A} (l l' : list A) i x :
  is_prefix l l' -> nth_error l i = Some x -> nth_error l' i = Some x.
Proof. by move=> [rest ->] H; rw nth_error_app1 //; apply: nth_error_Some_length H. Qed.

(** Placement in a code and global data extending the program's. *)
Lemma placed_prefix ge (c c' : code) gd gd' lpos q its :
  is_prefix c c' -> clit c' = clit c -> is_prefix gd gd' ->
  placed ge c gd lpos q its -> placed ge c' gd' lpos q its.
Proof.
move=> Hc Hcl Hg; elim: its q => [|it its IH] q //=.
case: it => [w|l bk|l|r|bm] /=.
- by case=> H1 H2; split; [exact: fetch_prefix Hc H1|exact: IH].
- by case=> H1 H2; split; [exact: fetch_prefix Hc H1|exact: IH].
- by case=> H1 H2; split => //; exact: IH.
- case=> [[id [H1 H2]] H3]; split; last exact: IH.
  by exists id; split; [exact: fetch_prefix Hc H1|exact: nth_error_prefix Hg H2].
- by case=> H1 H2; split; [rw /is_lit Hcl|exact: IH].
Qed.

(** ** The whole program *)

Lemma star_halt_det c gd s s1 s' :
  star c gd s s1 -> star c gd s s' -> step_rel c gd s' (Halt s') -> star c gd s1 s'.
Proof.
move=> H1; elim: H1 s' => [s0|s0 s2 s3 Hst H23 IH] s' Hs Hh //.
case: Hs Hst Hh => [s4|s4 s5 s6 Hst' H56] Hst Hh.
- by have := step_rel_det _ _ _ _ _ Hst Hh.
- have [E] := step_rel_det _ _ _ _ _ Hst Hst'; subst s5.
  exact: IH H56 Hh.
Qed.

Lemma star_run c gd s s' :
  star c gd s s' -> step_rel c gd s' (Halt s') -> exists n, run n c gd s = Some (Halt s').
Proof.
elim=> [s0|s0 s2 s3 Hst _ IH] Hh.
- by exists 1; rw /= (step_sound _ _ _ _ Hh).
- have [n Hn] := IH Hh; exists (S n).
  by rw /= (step_sound _ _ _ _ Hst).
Qed.

(** Every mark of the emitted items directly follows a word ([lw]: the
    previous item is a word). *)
Fixpoint mgood (lw : bool) (its : list item) : bool :=
  match its with
  | [] => true
  | Lmark _ :: its => lw && mgood false its
  | it :: its => mgood (item_size it =? 1)%Z its
  end.

Lemma mgood_lw lw its : mgood false its -> mgood lw its.
Proof. by case: its => [|[] its] //=. Qed.

Lemma mgood_app lw a b : mgood lw a -> mgood false b -> mgood lw (a ++ b).
Proof.
elim: a lw => [|it a IH] lw /=; first by move=> _; exact: mgood_lw.
case: it => [w|l bk|l|r|bm] /=; try exact: IH.
by case: lw => //= /IH.
Qed.

Lemma mgood_emit_instr i : mgood false (emit_instr i).
Proof.
have Ht : forall l k lw, mgood lw (out_table l k).
  by move=> l k; rw /out_table /mapi; elim: l 0 => [|x l IH] n lw //=.
case: i => *; rw /emit_instr;
  repeat (match goal with |- context [match ?b with _ => _ end] => destruct b end); try reflexivity.
all: by apply: mgood_app => //; apply: mgood_app.
Qed.

Lemma mgood_emit fuel c : mgood false (emit fuel c).
Proof.
elim: fuel c => [|f IH] c; first by [].
cbn [emit].
repeat (match goal with |- context [match ?b with _ => _ end] => let E := fresh "E" in destruct b eqn:E end);
  try reflexivity;
  try (apply: mgood_app; [first [exact: mgood_emit_instr | reflexivity] | exact: IH]).
Qed.

Lemma lit_positions_ge lw q its x :
  mgood lw its -> In x (lit_positions q its) -> (q - 2 < x \/ (x = q - 2 /\ lw = true))%Z.
Proof.
elim: its lw q => [|it its IH] lw q //=.
case: it => [w|l bk|l|r|[]] /=.
1-4: by move=> /IH H /H; lia.
- case: lw => //= /IH H [<-|/H]; [by right|lia].
- by case: lw => //= /IH H; rw Z.add_0_r => /H; lia.
Qed.

Lemma marks_ok_lit lw q its A :
  mgood lw its ->
  (forall x, In x A -> (x < q - 2 \/ (x = q - 2 /\ lw = false))%Z) ->
  marks_ok (A ++ lit_positions q its) q its.
Proof.
elim: its lw q A => [|it its IH] lw q A //=.
case: it => [w|l bk|l|r|b] /=.
1-4: move=> Hg HA; apply: IH Hg _ => x /HA; lia.
case: lw => //= Hg HA.
have HA' : forall x, In x A -> (x < q - 2)%Z by move=> x /HA; lia.
have Hn : existsb (Z.eqb (q - 2)) A = false.
  by apply/negP => /existsb_exists [x [/HA' Hx /Z.eqb_eq]]; lia.
have Hl : existsb (Z.eqb (q - 2)) (lit_positions q its) = false.
  by apply/negP => /existsb_exists [x [/(lit_positions_ge _ _ _ _ Hg) Hx /Z.eqb_eq]]; lia.
case: b; rw ?Z.add_0_r existsb_app.
- split; first by rw /= Z.eqb_refl orbT.
  rw (_ : A ++ (q - 2)%Z :: lit_positions q its = (A ++ [(q - 2)%Z]) ++ lit_positions q its);
    first by rw -app_assoc.
  by apply: (IH false q _ Hg) => x Hx; case: (in_app_or _ _ _ Hx) => [/HA'|[<-|//]]; lia.
- by rw Hn Hl; split => //; apply: (IH false q _ Hg) => x /HA'; lia.
Qed.

Section Program.
Variables (ge : glob_env) (lam : lambda) (ak : nat -> nat).
(** The compiled bodies of the global constants. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.

(** The emitted items of the code image ([Emit.compile_program]: the
    program, then the linked bodies [ge_link ge]) and its label positions;
    the items of the program alone, a prefix. *)
Definition prog_items : list item := concat (map emit_code (image_segments ge lam)).
Definition prog_lpos (l : label) : Z := assoc_label l (label_positions 0 prog_items).
Definition term_items : list item := concat (map emit_code (cp_segments (compile ge lam))).
Definition link_items : list item :=
  concat (map emit_code (link_segments ge (next_label ge lam) (ge_link ge))).

Lemma prog_items_app : prog_items = term_items ++ link_items.
Proof. by rw /prog_items /image_segments map_app concat_app. Qed.

(** The labels of the code image. *)
Definition prog_labels : list label := ilabels prog_items.

(** The code image with its literal table. *)
Definition image_lit : list Z := lit_table (image_segments ge lam).

Lemma image_marks : marks_ok image_lit 0 prog_items.
Proof using.
apply: (marks_ok_lit false 0 prog_items [] _) => //.
rw /prog_items; elim: (image_segments ge lam) => [|sg sgs IH] //=.
by apply: mgood_app => //; exact: mgood_emit.
Qed.

(** The items of the program are placed in the code image, with the label
    positions of the image: a label of the program is resolved by its
    first definition, in the program. *)
Lemma program_placed n code relocs :
  wf_lam n lam -> to_memory (image_segments ge lam) = (code, relocs) ->
  placed ge (mkCode code image_lit) (globals ge relocs) prog_lpos 0 term_items.
Proof.
move=> Hwf E.
have Hnd : NoDup (map fst (label_positions 0 term_items)).
  rw label_positions_fst /term_items ldefs_concat map_map.
  have -> : forall s, map (fun l => ldefs (emit_code l)) s = map deflabels s.
    by elim=> //= s0 s IH; rw IH emit_ldefs.
  exact: compile_labels Hwf.
move: E; rw /to_memory -/prog_items.
have -> : assemble (label_positions 0 prog_items) 0 prog_items [] =
  assemble (label_positions 0 prog_items) 0 (term_items ++ link_items) [] by rw -prog_items_app.
rw assemble_app.
case E1: assemble => [ws1 r1]; case E2: assemble => [ws2 r2] [<- <-].
have [R ->] := assemble_relocs _ _ _ _ _ _ E2.
apply: (placed_prefix _ (mkCode ws1 image_lit) (mkCode (ws1 ++ ws2) image_lit) (globals ge (r1 ++ R)) _ _ _ _
  (ex_intro _ ws2 erefl) erefl (prefix_refl _)).
have Hl : forall l p, In (l, p) (label_positions 0 term_items) ->
    assoc_label l (label_positions 0 prog_items) = p.
{ move=> l p Hin; rw prog_items_app label_positions_app assoc_label_app_in.
  + by apply/in_map_iff; exists (l, p).
  + exact: assoc_label_In Hnd Hin. }
have Hm : marks_ok image_lit 0 term_items.
  by apply: (marks_ok_app _ _ _ link_items); rw -prog_items_app; exact: image_marks.
have [Hp _] := assemble_placed ge (mkCode ws1 image_lit) (r1 ++ R) (label_positions 0 prog_items)
  term_items 0 [] ws1 r1 E1
  ltac:(by move=> k; rw /fetch Z.add_0_l; case: Z.ltb_spec; [lia|rw Nat2Z.id])
  ltac:(by exists R) Hl Hm.
exact: Hp.
Qed.

(** The whole code image is placed, when the linked bodies are well
    scoped (their labels are then distinct from the program's). *)
Lemma image_placed n code relocs :
  wf_lam n lam -> Forall link_ok (ge_link ge) ->
  to_memory (image_segments ge lam) = (code, relocs) ->
  placed ge (mkCode code image_lit) (globals ge relocs) prog_lpos 0 prog_items.
Proof.
move=> Hwf Hl E.
have Hnd : NoDup (map fst (label_positions 0 prog_items)).
  rw label_positions_fst /prog_items ldefs_concat map_map.
  have -> : forall s, map (fun l => ldefs (emit_code l)) s = map deflabels s.
    by elim=> //= s0 s IH; rw IH emit_ldefs.
  exact: image_labels Hwf Hl.
have [Hp _] := assemble_placed ge (mkCode code image_lit) relocs (label_positions 0 prog_items)
  prog_items 0 [] code relocs E
  ltac:(by move=> k; rw /fetch Z.add_0_l; case: Z.ltb_spec; [lia|rw Nat2Z.id])
  ltac:(by exists []; rw app_nil_r) (fun l p => assoc_label_In _ l p Hnd) image_marks.
exact: Hp.
Qed.

(** The program in a code and global data extending the code image, with
    label positions agreeing with the image's on its labels. *)
Lemma program_placed_ext n code relocs (c : Machine.code) gd lpos :
  wf_lam n lam -> to_memory (image_segments ge lam) = (code, relocs) ->
  is_prefix code c -> clit c = image_lit -> is_prefix (globals ge relocs) gd ->
  (forall l, In l prog_labels -> lpos l = prog_lpos l) ->
  placed ge c gd lpos 0 term_items.
Proof.
move=> Hwf E Hc Hcl Hg Hl.
apply: (placed_lpos _ _ _ prog_lpos) => [l Hin|].
  by rw Hl // /prog_labels prog_items_app ilabels_app; apply: in_or_app; left.
exact: (placed_prefix _ (mkCode code image_lit) c _ _ _ _ _ Hc Hcl Hg (program_placed _ _ _ Hwf E)).
Qed.

(** Running the compiled code of a term that evaluates, in a code [c]
    and global data [gd] that extend the program's, with label positions
    [lpos] agreeing with the program's on its labels: from position 0,
    with the values of the free variables [pg_fv] in the fields of
    [rocq_env] (from field 2), the machine reaches STOP with the value of
    the term in [accu]. [off] bounds the number of initial pending
    arguments that are not on the stack ([Dyn.pending]). *)
Theorem compile_program_run_ext off ρ v sp a envv x (c : Machine.code) gd lpos W σ :
  x <= #|sp| + off -> wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  is_prefix (pg_code P) c -> clit c = pg_lit P -> is_prefix (pg_globals P) gd ->
  (forall l, In l prog_labels -> lpos l = prog_lpos l) ->
  const_slotsW ge c gd lpos ak noslot G W ->
  store_invW ge c gd lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge c gd lpos ak noslot W v0 w0) ->
  exists W' w s', wle W W' /\ Dyn.gstar (off:=off) c gd (mkState (Cpos 0) sp a envv x σ) s' /\
    vrelW ge c gd lpos ak noslot W' v w /\
    store_invW ge c gd lpos ak noslot G W' (st_store s') /\ st_accu s' = w /\
    step_rel c gd s' (Halt s') /\ Dyn.pending off s'.
Proof.
move=> Hx Hwf Hev Hρ.
have Hpl := program_placed_ext _ _ _ c gd lpos Hwf.
rw /compile_program.
case Em: to_memory Hpl => [code relocs] Hpl /= Hc Hcl Hg Hl Hcs Hσ HFV.
have {}Hpl := Hpl _ _ erefl (prefix_app_l _ _ _ Hc) Hcl Hg Hl.
move: Hpl HFV; rw /term_items /compile.
case Ecl: (compile_lam ge empty_comp_env lam 0 [Kstop] init_cstate) => [code0 st] /=.
move=> /placed_app [Hp0 Hpf] HFV.
have Hfuns : Sim.Funs ge c gd lpos (cs_funs st) by exists (0 + isize (emit_code (ensure_stack_capacity (cs_max st) code0)))%Z.
set R := mkRegs sp a envv x σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=off) ge c gd lpos _ _ _ R Hp0 Hx.
have Hscope := compile_lam_scope ge empty_comp_env lam 0 [Kstop] init_cstate code0 st #|ρ| ge_global_eq Hwf Ecl
  ltac:(by []).
have Henv : env_relW (off:=off) ge c gd lpos ak noslot W ρ empty_comp_env 0 (List.rev (fv_rev (cs_fv st))) R.
  split; first by split; [rw /=; lia|exact: Hx].
  split; first by move=> i /= Hi; lia.
  split; first by rw /rec_relW /= => j Hj; lia.
  split.
    move=> q j Hq; split; last exact: HFV.
    have Hin : In (FVrel j) (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
    by move: Hscope => /Forall_forall /(_ _ Hin) /=; lia.
  split => // q Hq.
  have Hin : In FVuniv (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
  by move: Hscope => /Forall_forall /(_ _ Hin).
have := (proj1 (sim ge c gd lpos ak G W Hcs)) _ _ _ Hev Global empty_comp_env 0 [Kstop]
  code0 init_cstate st _ 0 s1 R Hρ Hwf Ecl erefl ltac:(by exists []; rw rev_eq app_nil_r) Hfuns
  ltac:(by split => // i pos; rw nth_error_nil) Hm1 Henv Hσ (le_n 0)
  (tail_ret_none [Kstop] 0 erefl).
rw /PostW /= => -[W' [w [s2 [HW [Hs2 [Hvw [Hσ2 Hm2]]]]]]].
have [q [Eq [Hd _]]] := matchk_dec ge c gd lpos _ _ _ _ Istop Hm2 erefl erefl erefl.
exists W', w, s2; split => //; split; first by apply: Dyn.gstar_trans Hs1 Hs2.
split => //; split => //; split; first by rw Eq.
split; last exact: matchk_pending Hm2.
by apply: SR_stop; rw Eq; exact: Hd.
Qed.


(** The program alone. *)
Theorem compile_program_run off ρ v sp a envv x W σ :
  x <= #|sp| + off -> wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W v0 w0) ->
  exists W' w s', wle W W' /\ Dyn.gstar (off:=off) (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) s' /\
    vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W' (st_store s') /\ st_accu s' = w /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s') /\ Dyn.pending off s'.
Proof.
move=> Hx Hwf Hev Hρ P Hcs Hσ HFV.
exact: compile_program_run_ext off ρ v sp a envv x _ _ prog_lpos W σ Hx Hwf Hev Hρ (prefix_refl _)
  erefl (prefix_refl _) (fun _ _ => erefl) Hcs Hσ HFV.
Qed.

Theorem compile_program_correct_ext ρ v sp a envv x (c : Machine.code) gd lpos W σ :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  is_prefix (pg_code P) c -> clit c = pg_lit P -> is_prefix (pg_globals P) gd ->
  (forall l, In l prog_labels -> lpos l = prog_lpos l) ->
  const_slotsW ge c gd lpos ak noslot G W ->
  store_invW ge c gd lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge c gd lpos ak noslot W v0 w0) ->
  exists W' w s', wle W W' /\ star c gd (mkState (Cpos 0) sp a envv x σ) s' /\
    vrelW ge c gd lpos ak noslot W' v w /\
    store_invW ge c gd lpos ak noslot G W' (st_store s') /\ st_accu s' = w /\ step_rel c gd s' (Halt s').
Proof.
move=> Hwf Hev Hρ P Hc Hcl Hg Hl Hcs Hσ HFV.
have [W' [w [s' [HW [Hs [Hvw [Hσ' [Ew [Hh _]]]]]]]]] :=
  compile_program_run_ext x ρ v sp a envv x c gd lpos W σ (Nat.le_add_l _ _) Hwf Hev Hρ Hc Hcl Hg Hl Hcs Hσ HFV.
by exists W', w, s'; split => //; split; first exact: Dyn.gstar_star Hs.
Qed.

Theorem compile_program_correct ρ v sp a envv x W σ :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W v0 w0) ->
  exists W' w s', wle W W' /\ star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) s' /\
    vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W' v w /\
    store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W' (st_store s') /\ st_accu s' = w /\
    step_rel (pg_code P) (pg_globals P) s' (Halt s').
Proof.
move=> Hwf Hev Hρ P Hcs Hσ HFV.
exact: compile_program_correct_ext ρ v sp a envv x _ _ prog_lpos W σ Hwf Hev Hρ
  (prefix_refl _) erefl (prefix_refl _) (fun _ _ => erefl) Hcs Hσ HFV.
Qed.

(** The dynamic conditions of the C handlers ([Dyn.dyn]) hold on every
    state of the run: the run of the simulation meets them, and L2 is
    deterministic. *)
Theorem compile_program_dyn_ext ρ v sp a envv x (c : Machine.code) gd lpos W σ :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  is_prefix (pg_code P) c -> clit c = pg_lit P -> is_prefix (pg_globals P) gd ->
  (forall l, In l prog_labels -> lpos l = prog_lpos l) ->
  const_slotsW ge c gd lpos ak noslot G W ->
  store_invW ge c gd lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge c gd lpos ak noslot W v0 w0) ->
  forall s1, star c gd (mkState (Cpos 0) sp a envv x σ) s1 -> Dyn.dyn c s1.
Proof.
move=> Hwf Hev Hρ P Hc Hcl Hg Hl Hcs Hσ HFV.
have [W' [w [s' [_ [Hs [_ [_ [_ [Hh _]]]]]]]]] :=
  compile_program_run_ext x ρ v sp a envv x c gd lpos W σ (Nat.le_add_l _ _) Hwf Hev Hρ Hc Hcl Hg Hl Hcs Hσ HFV.
exact: Dyn.gstar_halt_dyn Hs Hh.
Qed.

Theorem compile_program_dyn ρ v sp a envv x W σ :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W v0 w0) ->
  forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) s1 ->
    Dyn.dyn (pg_code P) s1.
Proof.
move=> Hwf Hev Hρ P Hcs Hσ HFV.
exact: compile_program_dyn_ext ρ v sp a envv x _ _ prog_lpos W σ Hwf Hev Hρ
  (prefix_refl _) erefl (prefix_refl _) (fun _ _ => erefl) Hcs Hσ HFV.
Qed.

(** The condition of CHECKCAMLCALL* ([Dyn.ccall_dyn]) on every state of
    the run. Its proof follows [ok_camlprim] (the operation evaluates, so
    the tested arguments are arrays and integers) and [ok_camlprim_accu]
    (no tested argument is an inner function of a fixpoint block). *)
Theorem compile_program_ccall ρ v sp a envv x W σ :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W v0 w0) ->
  forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) s1 ->
    Dyn.ccall_dyn (pg_code P) s1.
Proof using. Admitted. (* INTERFACE: to prove *)

(** The pending arguments are on the stack in every state of the run, when
    they are on it at the start. *)
Theorem compile_program_pending_ext ρ v sp a envv x (c : Machine.code) gd lpos W σ :
  x <= #|sp| -> wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  is_prefix (pg_code P) c -> clit c = pg_lit P -> is_prefix (pg_globals P) gd ->
  (forall l, In l prog_labels -> lpos l = prog_lpos l) ->
  const_slotsW ge c gd lpos ak noslot G W ->
  store_invW ge c gd lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge c gd lpos ak noslot W v0 w0) ->
  forall s1, star c gd (mkState (Cpos 0) sp a envv x σ) s1 -> st_extra s1 <= #|st_sp s1|.
Proof.
move=> Hx Hwf Hev Hρ P Hc Hcl Hg Hl Hcs Hσ HFV s1 Hs1.
have [W' [w [s' [_ [Hs [_ [_ [_ [Hh Hp]]]]]]]]] :=
  compile_program_run_ext 0 ρ v sp a envv x c gd lpos W σ ltac:(lia) Hwf Hev Hρ Hc Hcl Hg Hl Hcs Hσ HFV.
have := Dyn.gstar_halt_pending _ _ _ _ Hs Hh Hp _ Hs1.
by rw /Dyn.pending Nat.add_0_r.
Qed.

Theorem compile_program_pending ρ v sp a envv x W σ :
  x <= #|sp| -> wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W v0 w0) ->
  forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) s1 ->
    st_extra s1 <= #|st_sp s1|.
Proof.
move=> Hx Hwf Hev Hρ P Hcs Hσ HFV.
exact: compile_program_pending_ext ρ v sp a envv x _ _ prog_lpos W σ Hx Hwf Hev Hρ
  (prefix_refl _) erefl (prefix_refl _) (fun _ _ => erefl) Hcs Hσ HFV.
Qed.

(** L2 safety: the machine started on the compiled code of a term that
    evaluates is never stuck (every reachable state makes a step, until
    STOP), and [run] reaches STOP. *)
Theorem compile_program_safe_ext ρ v sp a envv x (c : Machine.code) gd lpos W σ :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  is_prefix (pg_code P) c -> clit c = pg_lit P -> is_prefix (pg_globals P) gd ->
  (forall l, In l prog_labels -> lpos l = prog_lpos l) ->
  const_slotsW ge c gd lpos ak noslot G W ->
  store_invW ge c gd lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge c gd lpos ak noslot W v0 w0) ->
  (forall s1, star c gd (mkState (Cpos 0) sp a envv x σ) s1 -> exists o, step c gd s1 = Some o) /\
  exists n s', run n c gd (mkState (Cpos 0) sp a envv x σ) = Some (Halt s').
Proof.
move=> Hwf Hev Hρ P Hc Hcl Hg Hl Hcs Hσ HFV.
have [W' [w [s' [_ [Hs [_ [_ [_ Hh]]]]]]]] :=
  compile_program_correct_ext ρ v sp a envv x c gd lpos W σ Hwf Hev Hρ Hc Hcl Hg Hl Hcs Hσ HFV.
split; last by have [n Hn] := star_run _ _ _ _ Hs Hh; exists n, s'.
move=> s1 Hs1; have Hd := star_halt_det _ _ _ _ _ Hs1 Hs Hh; move: Hd Hh.
case=> [s0|s0 s2 s3 Hst _] Hh.
- by exists (Halt s0); apply: step_sound.
- by exists (Continue s2); apply: step_sound.
Qed.

Theorem compile_program_safe ρ v sp a envv x W σ :
  wf_lam #|ρ| lam -> eval_ok G ρ lam v -> Sim.L.cur_inst ρ = None ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W ->
  store_invW ge (pg_code P) (pg_globals P) prog_lpos ak noslot G W σ ->
  (forall q j, nth_error (pg_fv P) q = Some (FVrel j) ->
     exists v0 w0, nth_error ρ (j - 1) = Some v0 /\ field envv (2 + q) = Some w0 /\
       vrelW ge (pg_code P) (pg_globals P) prog_lpos ak noslot W v0 w0) ->
  (forall s1, star (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) s1 ->
     exists o, step (pg_code P) (pg_globals P) s1 = Some o) /\
  exists n s', run n (pg_code P) (pg_globals P) (mkState (Cpos 0) sp a envv x σ) = Some (Halt s').
Proof.
move=> Hwf Hev Hρ P Hcs Hσ HFV.
exact: compile_program_safe_ext ρ v sp a envv x _ _ prog_lpos W σ Hwf Hev Hρ
  (prefix_refl _) erefl (prefix_refl _) (fun _ _ => erefl) Hcs Hσ HFV.
Qed.

End Program.
