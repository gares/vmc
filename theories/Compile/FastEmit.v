(** * The emission of large programs

    [Emit.to_memory] finds the position of a label in an association list,
    and [Emit.compile_program] computes the segments of the program three
    times: fine as a specification, too slow to compute the image of a
    program of twenty thousand words. The versions below find the labels in
    a binary tree and compute the segments once. They are equal to the
    originals ([to_memory_fast_ok], [compile_program_fast_ok]), and no
    statement mentions them: only computations use them. *)

From Stdlib Require Import List ZArith FMapPositive.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope Z_scope.

Module PM := PositiveMap.

Definition find_label (m : PM.t Z) (l : label) : Z :=
  match PM.find (Pos.of_succ_nat l) m with Some p => p | None => 0 end.

(** [label_positions] as a tree. As in [assoc_label], the first definition
    of a label counts. *)
Fixpoint label_map (pos : Z) (its : list item) : PM.t Z :=
  match its with
  | [] => PM.empty Z
  | Ldef l :: its => PM.add (Pos.of_succ_nat l) pos (label_map pos its)
  | it :: its => label_map (pos + item_size it) its
  end.

Lemma find_label_ok its l : forall pos,
  find_label (label_map pos its) l = assoc_label l (label_positions pos its).
Proof.
elim: its => [|it its IH] pos; first by rw /find_label /= PM.gempty.
case: it => [w|l' b|l'|r] /=; rw -?IH //.
case: Nat.eqb_spec => [->|N]; first by rw /find_label PM.gss.
by rw /find_label PM.gso // => /SuccNat2Pos.inj.
Qed.

(** [assemble] with any function that finds the labels. *)
Fixpoint assemble_with (lpos : label -> Z) (pos : Z) (its : list item)
    (relocs : list reloc_info) : list Z * list reloc_info :=
  match its with
  | [] => ([], relocs)
  | Word w :: its =>
      let '(ws, relocs) := assemble_with lpos (pos + 1) its relocs in (w :: ws, relocs)
  | Lref l back :: its =>
      let w := lpos l - (pos - back) in
      let '(ws, relocs) := assemble_with lpos (pos + 1) its relocs in (w :: ws, relocs)
  | Ldef _ :: its => assemble_with lpos pos its relocs
  | Slot r :: its =>
      let '(id, relocs) := enter r relocs in
      let '(ws, relocs) := assemble_with lpos (pos + 1) its relocs in
      (Z.of_nat id :: ws, relocs)
  end.

Lemma assemble_with_ok lpos lbls its : (forall l, lpos l = assoc_label l lbls) ->
  forall pos relocs, assemble_with lpos pos its relocs = assemble lbls pos its relocs.
Proof.
move=> H; elim: its => [|it its IH] pos relocs //.
by case: it => [w|l b|l|r] /=; rw ?H ?IH //; case: enter => id relocs'; rw IH.
Qed.

Definition to_memory_fast (segments : list bytecodes) : list Z * list reloc_info :=
  let its := concat (map emit_code segments) in
  let m := label_map 0 its in
  assemble_with (find_label m) 0 its [].

Lemma to_memory_fast_ok segments : to_memory_fast segments = to_memory segments.
Proof. by apply: assemble_with_ok => l; exact: find_label_ok. Qed.

Definition compile_program_fast (env : glob_env) (lam : lambda) : program :=
  let cp := compile env lam in
  let segs := cp_segments cp ++ link_segments env (next_label env lam) (ge_link env) in
  let '(code, relocs) := to_memory_fast segs in
  let N := max_saved segs in
  let M := ge_makeaccu env in
  mk_program (cp_fv cp) (code ++ static_code N M) (globals env relocs) N M.

Theorem compile_program_fast_ok env lam : compile_program_fast env lam = compile_program env lam.
Proof. by rw /compile_program_fast /compile_program to_memory_fast_ok. Qed.
