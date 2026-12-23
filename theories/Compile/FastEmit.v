(** * The emission of large programs

    [Emit.to_memory] finds the position of a label in an association list,
    and [Emit.compile_program] computes the segments of the program three
    times: fine as a specification, too slow to compute the image of a
    program of twenty thousand words. The versions below find the labels in
    a binary tree and compute the segments once. They are equal to the
    originals ([to_memory_fast_ok], [compile_program_fast_ok]), and no
    statement mentions them: only computations use them.

    The last section gives [to_memory_tr], the version of [to_memory] that
    the extracted compiler runs (tools/vmcompiler): every recursion on the
    items or on the code is a tail call (no stack overflow on large terms),
    and the relocation table is hashed (no quadratic search). It is equal
    to [to_memory] ([to_memory_tr_ok]). *)

From Stdlib Require Import List ZArith NArith FMapPositive.
From Stdlib Require PArray Uint63.
From Stdlib.Strings Require Import Byte.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Machine Require Import Opcodes.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit.
(* [eqb_reloc_info_eq] *)
From VMC.Compile Require SimProgram.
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

(** ** Tail calls and a hashed relocation table

    [emit_rev], [label_map_tr] and [assemble_tr] are [emit], [label_map]
    and [assemble_with] with accumulators: each recursive call is a tail
    call, so that the extracted code runs in constant stack. The relocation
    table [rtable] keeps the relocations met so far (newest first, and
    their number) and, in a [PositiveMap] indexed by [hash_reloc], the
    identifier of each one: [Emit.enter] searches the whole list, as
    [Vmemitcodes.enter] searches its hash table. Since [eqb_reloc_info] is
    Leibniz equality, a relocation can only be found in the bucket of its
    own hash; the hash itself can be any function. *)

(** [rev_append (emit_instr i) acc], with the items consed onto [acc]
    directly: the extracted code builds no list per instruction. *)
Definition emit_instr_rev (i : instruction) (acc : list item) : list item :=
  match i with
  | Klabel lbl => Ldef lbl :: acc
  | Kacc n =>
      if (n <? 8)%nat then Word (op ACC0 + Z.of_nat n) :: acc else Zn n :: Word (op ACC) :: acc
  | Kenvacc n =>
      if (n <=? 3)%nat then Word (op ENVACC0 + Z.of_nat n) :: acc
      else Zn n :: Word (op ENVACC) :: acc
  | Koffsetclosure ofs =>
      if (ofs <=? 1)%nat then Word (op OFFSETCLOSURE0 + Z.of_nat ofs) :: acc
      else Zn ofs :: Word (op OFFSETCLOSURE) :: acc
  | Kpush => Word (op PUSH) :: acc
  | Kpop n => Zn n :: Word (op POP) :: acc
  | Kpush_retaddr lbl => out_label lbl :: Word (op PUSH_RETADDR) :: acc
  | Kshort_apply n => Word (op APPLY1 + Z.of_nat n - 1) :: acc
  | Kapply n => Zn n :: Word (op APPLY) :: acc
  | Kappterm n sz =>
      if (n <? 4)%nat then Zn sz :: Word (op APPTERM1 + Z.of_nat n - 1) :: acc
      else Zn sz :: Zn n :: Word (op APPTERM) :: acc
  | Kreturn n => Zn n :: Word (op RETURN) :: acc
  | Kjump => Word 0 :: Word (op RETURN) :: acc
  | Krestart => Word (op RESTART) :: acc
  | Kgrab n => Word n :: Word (op GRAB) :: acc
  | Kgrabrec rec_arg => Zn rec_arg :: Word (op GRABREC) :: acc
  | Kclosure lbl n => out_label lbl :: Zn n :: Word (op CLOSURE) :: acc
  | Kclosurerec nfv init lbl_types lbl_bodies =>
      rev_append (out_table lbl_bodies 0) (rev_append (out_table lbl_types 0)
        (Zn init :: Zn nfv :: Zn #|lbl_bodies| :: Word (op CLOSUREREC) :: acc))
  | Kclosurecofix nfv init lbl_types lbl_bodies =>
      rev_append (out_table lbl_bodies 0) (rev_append (out_table lbl_types 0)
        (Zn init :: Zn nfv :: Zn #|lbl_bodies| :: Word (op CLOSURECOFIX) :: acc))
  | Kconst (Const_b0 i) =>
      if is_immed i then
        if (i <=? 3)%nat then Word (op CONST0 + Z.of_nat i) :: acc
        else Zn i :: Word (op CONSTINT) :: acc
      else Slot (Reloc_const (Const_b0 i)) :: Word (op GETGLOBAL) :: acc
  | Kconst c => Slot (Reloc_const c) :: Word (op GETGLOBAL) :: acc
  | Kmakeblock n t =>
      if (0 <? n)%nat && (n <? 4)%nat then Zn t :: Word (op MAKEBLOCK1 + Z.of_nat n - 1) :: acc
      else Zn t :: Zn n :: Word (op MAKEBLOCK) :: acc
  | Kmakeswitchblock typlbl swlbl annot sz =>
      Zn sz :: Slot (Reloc_annot annot) :: out_label swlbl :: out_label typlbl
        :: Word (op MAKESWITCHBLOCK) :: acc
  | Kswitch tbl_const tbl_block =>
      let lenb := #|tbl_block| in
      let lenc := #|tbl_const| in
      rev_append (out_table tbl_block lenc) (rev_append (out_table tbl_const 0)
        (Word (Z.of_nat lenb + 256 * Z.of_nat lenc) :: Word (op SWITCH) :: acc))
  | Kpushfields n => Zn n :: Word (op PUSHFIELDS) :: acc
  | Kfield n =>
      if (n <=? 1)%nat then Word (op GETFIELD0 + Z.of_nat n) :: acc
      else Zn n :: Word (op GETFIELD) :: acc
  | Ksetfield n => Zn n :: Word (op SETFIELD) :: acc
  | Kensurestackcapacity size => Zn size :: Word (op ENSURESTACKCAPACITY) :: acc
  | Kproj n => Zn n :: Word (op PROJ) :: acc
  | Kgetglobal kn => Slot (Reloc_getglobal kn) :: Word (op GETGLOBAL) :: acc
  | Kstop => Word (op STOP) :: acc
  end.

Lemma rev_append_app {A} (l1 l2 acc : list A) :
  rev_append (l1 ++ l2) acc = rev_append l2 (rev_append l1 acc).
Proof. by elim: l1 acc => [|x l1 IH] acc //=. Qed.

Lemma emit_instr_rev_ok i acc : emit_instr_rev i acc = rev_append (emit_instr i) acc.
Proof.
case: i => /=; intros;
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
  by rw ?rev_append_app.
Qed.

Fixpoint emit_rev (fuel : nat) (insns : bytecodes) (acc : list item) : list item :=
  match fuel with
  | O => acc
  | S fuel =>
  match insns with
  | [] => acc
  | Kpush :: Kacc n :: c =>
      let '(nb, c') := push_acc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (7 <? n)%nat) then
        emit_rev fuel c' (Zn nb :: Zn n :: Word (op PUSHACCMANY) :: acc)
      else
        emit_rev fuel c
          (if (n =? 0)%nat then Word (op PUSH) :: acc
           else if (n <? 8)%nat then Word (op PUSHACC1 + Z.of_nat n - 1) :: acc
           else Zn n :: Word (op PUSHACC) :: acc)
  | Kpush :: Kenvacc n :: c =>
      let '(nb, c') := push_envacc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (3 <? n)%nat) then
        emit_rev fuel c' (Zn nb :: Zn (n + 1 - nb) :: Word (op PUSHENVACCMANY) :: acc)
      else
        emit_rev fuel c
          (if (n <=? 3)%nat then Word (op PUSHENVACC0 + Z.of_nat n) :: acc
           else Zn n :: Word (op PUSHENVACC) :: acc)
  | Kpush :: Koffsetclosure ofs :: c =>
      emit_rev fuel c
        (if (ofs <=? 1)%nat then Word (op PUSHOFFSETCLOSURE0 + Z.of_nat ofs) :: acc
         else Zn ofs :: Word (op PUSHOFFSETCLOSURE) :: acc)
  | Kpush :: Kgetglobal kn :: c =>
      emit_rev fuel c (Slot (Reloc_getglobal kn) :: Word (op PUSHGETGLOBAL) :: acc)
  | Kpush :: Kconst cst :: c =>
      emit_rev fuel c
        (match cst with
         | Const_b0 i =>
             if is_immed i then
               if (i <=? 3)%nat then Word (op PUSHCONST0 + Z.of_nat i) :: acc
               else Zn i :: Word (op PUSHCONSTINT) :: acc
             else Slot (Reloc_const (Const_b0 i)) :: Word (op PUSHGETGLOBAL) :: acc
         | _ => Slot (Reloc_const cst) :: Word (op PUSHGETGLOBAL) :: acc
         end)
  | Kpushfields 1 :: c =>
      if is_accu_dead c then emit_rev fuel (Kpush :: c) (Word (op GETFIELD0) :: acc)
      else emit_rev fuel c (emit_instr_rev (Kpushfields 1) acc)
  | Kpop n :: Kjump :: c => emit_rev fuel c (Zn n :: Word (op RETURN) :: acc)
  | i :: c => emit_rev fuel c (emit_instr_rev i acc)
  end
  end.

Lemma emit_rev_ok fuel insns acc : emit_rev fuel insns acc = rev_append (emit fuel insns) acc.
Proof.
elim: fuel insns acc => [|fuel IH] [|i c] acc //.
(* both sides take the same branches: unfold one step, split every match,
   and push the items of the instruction onto the accumulator *)
cbn [emit_rev emit].
by repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
  rw ?emit_instr_rev_ok ?rev_append_app IH.
Qed.

(** The items of the segments, newest first. *)
Definition items_rev (segments : list bytecodes) : list item :=
  fold_left (fun acc seg => emit_rev (2 * #|seg| + 1)%nat seg acc) segments [].

Lemma items_rev_ok segments :
  rev_append (items_rev segments) [] = concat (map emit_code segments).
Proof.
have H acc : rev_append (fold_left (fun acc seg => emit_rev (2 * #|seg| + 1)%nat seg acc) segments acc) [] =
  rev_append acc [] ++ concat (map emit_code segments).
  elim: segments acc => [|s segs IH] acc /=; first by rw app_nil_r.
  rw IH emit_rev_ok -/(emit_code s) !rev_append_rev !app_nil_r rev_app_distr rev_involutive.
  by rw app_assoc.
exact: H.
Qed.

(** [label_map] with an accumulator: a label is added only if it is not
    there yet, so that the first definition counts, as in [label_map]. *)
Fixpoint label_map_tr (pos : Z) (its : list item) (m : PM.t Z) : PM.t Z :=
  match its with
  | [] => m
  | Ldef l :: its =>
      let k := Pos.of_succ_nat l in
      label_map_tr pos its (match PM.find k m with Some _ => m | None => PM.add k pos m end)
  | it :: its => label_map_tr (pos + item_size it) its m
  end.

Lemma label_map_tr_ok its pos m k :
  PM.find k (label_map_tr pos its m) =
  match PM.find k m with Some p => Some p | None => PM.find k (label_map pos its) end.
Proof.
elim: its pos m => [|it its IH] pos m /=; first by rw PM.gempty; case: PM.find.
case: it => [w|l b|l|r] /=; rw IH //.
case: (Pos.eq_dec k (Pos.of_succ_nat l)) => [->|N].
- by case E: (PM.find _ m) => [p|]; rw ?E ?PM.gss.
- by case: (PM.find (Pos.of_succ_nat l) m) => [p|]; rw ?PM.gso.
Qed.

Corollary find_label_tr_ok its l :
  find_label (label_map_tr 0 its (PM.empty Z)) l = assoc_label l (label_positions 0 its).
Proof. by rw -find_label_ok /find_label label_map_tr_ok PM.gempty. Qed.

(** The hash of a relocation: any function would do (see above); this one
    reads the fields that tell relocations apart cheaply. *)
Definition hmix (h x : N) : N := ((h * 31 + x) mod 1073741824)%N.

Definition hash_sconst (c : sconst) : N :=
  match c with
  | SCint n => hmix 1 (N.of_nat n)
  | SCblock t args => hmix (hmix 2 (N.of_nat t)) (N.of_nat #|args|)
  end.

Fixpoint hash_bytes (h : N) (s : String.t) : N :=
  match s with
  | String.EmptyString => h
  | String.String b s => hash_bytes (hmix h (Byte.to_N b)) s
  end.

Definition hash_reloc (r : reloc_info) : positive :=
  N.succ_pos
    match r with
    | Reloc_annot a =>
        fold_left (fun h '(t, ar) => hmix (hmix h (N.of_nat t)) (N.of_nat ar)) (rtbl a)
          (hmix (hmix 3 (if tailcall a then 1 else 0)) (N.of_nat (max_stack_size a)))
    | Reloc_const (Const_b0 t) => hmix 4 (N.of_nat t)
    | Reloc_const (Const_sort _) => 5
    | Reloc_const (Const_ind ind) => hmix 6 (N.of_nat (inductive_ind ind))
    | Reloc_const (Const_val c) => hmix 7 (hash_sconst c)
    | Reloc_getglobal kn => hash_bytes 8 kn.2
    end%N.

Record rtable := mk_rtable {
  rt_rev : list reloc_info;                    (* the relocations, newest first *)
  rt_size : nat;                               (* their number *)
  rt_buckets : PM.t (list (reloc_info * nat)) }. (* by hash: each with its identifier *)

Definition rt_empty : rtable := mk_rtable [] 0 (PM.empty _).

Fixpoint find_bucket (r : reloc_info) (b : list (reloc_info * nat)) : option nat :=
  match b with
  | [] => None
  | (r', i) :: b => if eqb_reloc_info r r' then Some i else find_bucket r b
  end.

Definition rt_find (r : reloc_info) (t : rtable) : option nat :=
  match PM.find (hash_reloc r) (rt_buckets t) with
  | Some b => find_bucket r b
  | None => None
  end.

(** [Emit.enter] *)
Definition rt_enter (r : reloc_info) (t : rtable) : nat * rtable :=
  match rt_find r t with
  | Some i => (i, t)
  | None =>
      let h := hash_reloc r in
      let b := match PM.find h (rt_buckets t) with Some b => b | None => [] end in
      (rt_size t, mk_rtable (r :: rt_rev t) (S (rt_size t)) (PM.add h ((r, rt_size t) :: b) (rt_buckets t)))
  end.

(** [t] represents the list [tbl] of [Emit.enter]. *)
Definition rt_inv (t : rtable) (tbl : list reloc_info) : Prop :=
  rev_append (rt_rev t) [] = tbl /\ rt_size t = #|tbl| /\
  forall r, rt_find r t = find_reloc r tbl 0.

Lemma rt_inv_empty : rt_inv rt_empty [].
Proof. by split=> //; split=> // r; rw /rt_find PM.gempty. Qed.

Lemma find_reloc_app r tbl r0 i : find_reloc r (tbl ++ [r0]) i =
  match find_reloc r tbl i with
  | Some j => Some j
  | None => if eqb_reloc_info r r0 then Some (i + #|tbl|)%nat else None
  end.
Proof.
elim: tbl i => [|r' tbl IH] i /=; first by rw Nat.add_0_r.
by case: eqb_reloc_info => //; rw IH Nat.add_succ_r.
Qed.

Lemma rt_enter_ok r t tbl : rt_inv t tbl ->
  (rt_enter r t).1 = (enter r tbl).1 /\ rt_inv (rt_enter r t).2 (enter r tbl).2.
Proof.
move=> [Hrev [Hsize Hfind]]; rw /rt_enter /enter -Hfind.
case F: (rt_find r t) => [i|] //=.
split; first by rw Hsize.
rw /rt_inv /=; split; first by rw rev_append_rev -Hrev rev_append_rev app_nil_r.
split; first by rw length_app Hsize /= Nat.add_1_r.
move=> r'; rw find_reloc_app -Hfind {1}/rt_find /=.
case: (Pos.eq_dec (hash_reloc r') (hash_reloc r)) => [Eh|Nh].
- rw Eh PM.gss /=; case E: eqb_reloc_info.
  + by move/SimProgram.eqb_reloc_info_eq: E => ->; rw F Hsize.
  + by rw /rt_find Eh; case: PM.find => [b|] //=; case: find_bucket.
- rw PM.gso //; case E: eqb_reloc_info.
  + by move/SimProgram.eqb_reloc_info_eq: E Nh => ->.
  + by rw /rt_find; case: PM.find => [b|] //; case: find_bucket.
Qed.

(** [assemble_with] with accumulators: the words and the word positions of
    the relocation slots, newest first. The positions are for the glue of
    tools/vmcompiler, which gives them to Rocq ([Vmemitcodes.of_words]). *)
Fixpoint assemble_tr (lpos : label -> Z) (pos : Z) (its : list item) (t : rtable)
    (ws : list Z) (slots : list Z) : list Z * rtable * list Z :=
  match its with
  | [] => (ws, t, slots)
  | Word w :: its => assemble_tr lpos (pos + 1) its t (w :: ws) slots
  | Lref l back :: its => assemble_tr lpos (pos + 1) its t ((lpos l - (pos - back)) :: ws) slots
  | Ldef _ :: its => assemble_tr lpos pos its t ws slots
  | Slot r :: its =>
      let '(id, t) := rt_enter r t in
      assemble_tr lpos (pos + 1) its t (Z.of_nat id :: ws) (pos :: slots)
  end.

Lemma assemble_tr_ok lpos pos its t tbl ws slots : rt_inv t tbl ->
  let '(ws', tbl') := assemble_with lpos pos its tbl in
  let '(ws2, t2, _) := assemble_tr lpos pos its t ws slots in
  ws2 = rev_append ws' ws /\ rt_inv t2 tbl'.
Proof.
elim: its pos t tbl ws slots => [|it its IH] pos t tbl ws slots Ht //=.
case: it => [w|l b|l|r] /=.
- by move: (IH (pos + 1) t tbl (w :: ws) slots Ht); case: assemble_with.
- by move: (IH (pos + 1) t tbl ((lpos l - (pos - b)) :: ws) slots Ht); case: assemble_with.
- exact: IH.
- move: (rt_enter_ok r t tbl Ht); case: rt_enter => id t' /=; case: enter => id' tbl' /= [-> Ht'].
  by move: (IH (pos + 1) t' tbl' (Z.of_nat id' :: ws) (pos :: slots) Ht'); case: assemble_with.
Qed.

(** The positions of the labels in a primitive array, as
    [Vmemitcodes.define_label] keeps them in an OCaml array: [label_arr_tr]
    writes [pos + 1] at the index of each label not met yet (0: not
    defined), so that the first definition counts. The array has
    [max_label its 0] cells (1 + the largest label defined); if that is
    more than [PArray.max_length], [label_pos] falls back to the map of
    [label_map_tr]. *)
Definition label_index (l : label) : PrimInt63.int := Uint63.of_Z (Z.of_nat l).

Fixpoint max_label (its : list item) (acc : nat) : nat :=
  match its with
  | [] => acc
  | Ldef l :: its => max_label its (Nat.max acc (S l))
  | _ :: its => max_label its acc
  end.

Fixpoint label_arr_tr (pos : Z) (its : list item) (a : PArray.array Z) : PArray.array Z :=
  match its with
  | [] => a
  | Ldef l :: its =>
      let i := label_index l in
      label_arr_tr pos its (if (PArray.get a i =? 0)%Z then PArray.set a i (pos + 1) else a)
  | it :: its => label_arr_tr (pos + item_size it) its a
  end.

Definition find_label_arr (n : nat) (a : PArray.array Z) (l : label) : Z :=
  if (l <? n)%nat then
    let v := PArray.get a (label_index l) in if (v =? 0)%Z then 0 else v - 1
  else 0.

Definition label_pos (its : list item) : label -> Z :=
  let n := max_label its 0 in
  if (Z.of_nat n <=? Uint63.to_Z PArray.max_length)%Z then
    find_label_arr n (label_arr_tr 0 its (PArray.make (label_index n) 0))
  else find_label (label_map_tr 0 its (PM.empty Z)).

Lemma max_label_acc its acc : (acc <= max_label its acc)%nat.
Proof.
elim: its acc => [|it its IH] acc //=.
case: it => [w|l b|l|r] //; apply: Nat.le_trans (IH _); lia.
Qed.

Lemma max_label_def its acc l : In (Ldef l) its -> (l < max_label its acc)%nat.
Proof.
elim: its acc => [|it its IH] acc //= [->|/IH H] /=.
- apply: Nat.lt_le_trans (max_label_acc _ _); lia.
- by case: it.
Qed.

Lemma label_index_spec l :
  (Z.of_nat l < Uint63.wB)%Z -> Uint63.to_Z (label_index l) = Z.of_nat l.
Proof. by move=> H; rw /label_index Uint63.of_Z_spec Z.mod_small //; lia. Qed.

Lemma label_arr_tr_ok pos its a l :
  (0 <= pos)%Z ->
  (forall l', In (Ldef l') its -> PrimInt63.ltb (label_index l') (PArray.length a) = true) ->
  (forall l', In (Ldef l') its -> label_index l' = label_index l -> l' = l) ->
  let v := PArray.get (label_arr_tr pos its a) (label_index l) in
  (if (v =? 0)%Z then 0 else v - 1) =
  let w := PArray.get a (label_index l) in
  if (w =? 0)%Z then assoc_label l (label_positions pos its) else w - 1.
Proof.
elim: its pos a => [|it its IH] pos a /= Hpos Hlen Hinj.
  by case: (_ =? 0)%Z.
have Hinj' l' : In (Ldef l') its -> label_index l' = label_index l -> l' = l.
  by move=> H; apply: Hinj; right.
have Hlen' l' : In (Ldef l') its -> PrimInt63.ltb (label_index l') (PArray.length a) = true.
  by move=> H; apply: Hlen; right.
case: it Hlen Hinj => [w|l' b|l'|r] /= Hlen Hinj; try (rw IH //; lia).
case E: (PArray.get a (label_index l') =? 0)%Z.
- case: (Nat.eq_dec l l') => [El|N].
  + subst l'; rw IH //; first by move=> l'' H; rw PArray.length_set; apply: Hlen'.
    rw /= PArray.get_set_same; first by apply: Hlen; left.
    move: E => /Z.eqb_eq ->; rw Nat.eqb_refl /=.
    have /Z.eqb_neq -> : (pos + 1 <> 0)%Z by lia.
    lia.
  + rw IH //; first by move=> l'' H; rw PArray.length_set; apply: Hlen'.
    rw /= PArray.get_set_other; first by move=> /(Hinj l' (or_introl erefl)) /esym.
    by have /Nat.eqb_neq -> := N; case: (_ =? 0)%Z.
- rw IH //; case F: (PArray.get a (label_index l) =? 0)%Z; rw /= F //.
  case: (Nat.eqb_spec l l') => [El|//]; by move: E; rw -El F.
Qed.

Lemma assoc_label_undef pos its l :
  (forall l', In (Ldef l') its -> l' <> l) -> assoc_label l (label_positions pos its) = 0%Z.
Proof.
elim: its pos => [|it its IH] pos //= H.
have H' l' : In (Ldef l') its -> l' <> l by move=> ?; apply: H; right.
case: it H => [w|l' b|l'|r] /= H; try exact: IH.
case: (Nat.eqb_spec l l') => [El|_]; last exact: IH.
by case: (H l' (or_introl erefl)).
Qed.

Lemma label_pos_ok its l : label_pos its l = assoc_label l (label_positions 0 its).
Proof.
rw /label_pos; case: ifP => [/Z.leb_le Hn|_]; last exact: find_label_tr_ok.
have Hdef l' : In (Ldef l') its -> (l' < max_label its 0)%nat by exact: max_label_def.
move: Hdef Hn; set n := max_label its 0 => Hdef Hn.
have Hmax : Uint63.to_Z PArray.max_length = 4194303%Z by [].
have HwB : (4194303 < Uint63.wB)%Z by [].
have Hidx m : (m <= n)%nat -> Uint63.to_Z (label_index m) = Z.of_nat m.
  by move=> Hm; apply: label_index_spec; lia.
rw /find_label_arr; case: (Nat.ltb_spec l n) => Hl; last first.
  by rw assoc_label_undef // => l' /Hdef; lia.
have Hlen : PArray.length (PArray.make (label_index n) 0%Z) = label_index n.
  rw PArray.length_make; have -> // : PrimInt63.leb (label_index n) PArray.max_length = true.
  by apply/Uint63.leb_spec; rw Hidx ?Hmax; lia.
move: (label_arr_tr_ok 0 its (PArray.make (label_index n) 0%Z) l) => /=.
rw PArray.get_make /= => -> //.
- move=> l' /Hdef H; rw Hlen; apply/Uint63.ltb_spec; rw !Hidx; lia.
- move=> l' /Hdef H /(f_equal Uint63.to_Z); rw !Hidx; lia.
Qed.

(** [to_memory], and the word positions of the relocation slots. *)
Definition to_memory_tr (segments : list bytecodes) : list Z * list reloc_info * list Z :=
  let its := rev_append (items_rev segments) [] in
  let '(ws, t, slots) := assemble_tr (label_pos its) 0 its rt_empty [] [] in
  (rev_append ws [], rev_append (rt_rev t) [], rev_append slots []).

Theorem to_memory_tr_ok segments :
  let '(ws, relocs, _) := to_memory_tr segments in (ws, relocs) = to_memory segments.
Proof.
rw /to_memory_tr items_rev_ok /to_memory.
set its := concat _; set lpos := label_pos _.
rw -(assemble_with_ok lpos _ its (label_pos_ok its)).
move: (assemble_tr_ok lpos 0 its rt_empty [] [] [] rt_inv_empty).
case: assemble_with => ws' tbl'; case: assemble_tr => [[ws2 t2] sl] [-> [Hrev _]].
by rw Hrev !rev_append_rev !app_nil_r rev_involutive.
Qed.

(** ** One pass, with back-patching

    [to_memory_one] computes what [to_memory_tr] computes in one pass over
    the instructions, as [Vmemitcodes.emit] does, without building the list
    of the items. [emit1] mirrors [emit_rev] case by case, but instead of
    consing items it advances the state of the assembly directly: the
    position [pos], the words [ws] (newest first), the array [lab] of the
    positions of the labels (as [label_arr_tr]), the relocation table [rt]
    and the positions of the slots [sl] (as [assemble_tr]). The state is
    passed as separate arguments, so that the extracted code allocates
    nothing per word but the cons of the word. A reference to a label is
    emitted as 0 and recorded in the list of patches [ps] (its position,
    the label and its [back]), as [Vmemitcodes.out_label_with_orig] records
    the references to labels not defined yet; [finish] then writes the
    offsets while it reverses the words. The array of the labels has one
    cell per label up to the largest [Klabel] of the code
    ([max_label_code]); if that is more than [PArray.max_length],
    [to_memory_one] falls back to [to_memory_tr]. *)

(** A patch: the position of a reference, its label and its [back] (one
    OCaml block, where a triple would be two). *)
Record patch := mk_patch { p_pos : Z; p_label : label; p_back : Z }.
Definition estate : Type := Z * list Z * PArray.array Z * list patch * rtable * list Z.

(** [label_arr_tr]'s update for [Ldef l] at [pos]. *)
Definition set_label (lab : PArray.array Z) (l : label) (pos : Z) : PArray.array Z :=
  let i := label_index l in
  if (PArray.get lab i =? 0)%Z then PArray.set lab i (pos + 1) else lab.

(** The items of [out_table lbls first], from the [k]-th one: references
    to labels, emitted as 0 and recorded as patches. *)
Fixpoint put_table (lbls : list label) (k : nat) (pos : Z) (ws : list Z) (ps : list patch)
    : Z * list Z * list patch :=
  match lbls with
  | [] => (pos, ws, ps)
  | l :: lbls => put_table lbls (S k) (pos + 1) (0 :: ws) (mk_patch pos l (Z.of_nat k) :: ps)
  end.

Fixpoint emit1 (fuel : nat) (insns : bytecodes) (pos : Z) (ws : list Z)
    (lab : PArray.array Z) (ps : list patch) (rt : rtable) (sl : list Z) : estate :=
  match fuel with
  | O => (pos, ws, lab, ps, rt, sl)
  | S fuel =>
  match insns with
  | [] => (pos, ws, lab, ps, rt, sl)
  | Kpush :: Kacc n :: c =>
      let '(nb, c') := push_acc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (7 <? n)%nat) then
        emit1 fuel c' (pos + 3) (Z.of_nat (nb) :: Z.of_nat (n) :: (op PUSHACCMANY) :: ws) lab (ps) rt (sl)
      else if (n =? 0)%nat then emit1 fuel c (pos + 1) ((op PUSH) :: ws) lab (ps) rt (sl)
      else if (n <? 8)%nat then emit1 fuel c (pos + 1) ((op PUSHACC1 + Z.of_nat n - 1) :: ws) lab (ps) rt (sl)
      else emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op PUSHACC) :: ws) lab (ps) rt (sl)
  | Kpush :: Kenvacc n :: c =>
      let '(nb, c') := push_envacc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (3 <? n)%nat) then
        emit1 fuel c' (pos + 3) (Z.of_nat (nb) :: Z.of_nat (n + 1 - nb) :: (op PUSHENVACCMANY) :: ws) lab (ps) rt (sl)
      else if (n <=? 3)%nat then emit1 fuel c (pos + 1) ((op PUSHENVACC0 + Z.of_nat n) :: ws) lab (ps) rt (sl)
      else emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op PUSHENVACC) :: ws) lab (ps) rt (sl)
  | Kpush :: Koffsetclosure ofs :: c =>
      if (ofs <=? 1)%nat then emit1 fuel c (pos + 1) ((op PUSHOFFSETCLOSURE0 + Z.of_nat ofs) :: ws) lab (ps) rt (sl)
      else emit1 fuel c (pos + 2) (Z.of_nat (ofs) :: (op PUSHOFFSETCLOSURE) :: ws) lab (ps) rt (sl)
  | Kpush :: Kgetglobal kn :: c =>
      let '(id, rt1) := rt_enter (Reloc_getglobal kn) rt in emit1 fuel c (pos + 2) (Z.of_nat id :: (op PUSHGETGLOBAL) :: ws) lab (ps) rt1 ((pos + 1) :: sl)
  | Kpush :: Kconst cst :: c =>
      match cst with
      | Const_b0 i =>
          if is_immed i then
            if (i <=? 3)%nat then emit1 fuel c (pos + 1) ((op PUSHCONST0 + Z.of_nat i) :: ws) lab (ps) rt (sl)
            else emit1 fuel c (pos + 2) (Z.of_nat (i) :: (op PUSHCONSTINT) :: ws) lab (ps) rt (sl)
          else let '(id, rt1) := rt_enter (Reloc_const (Const_b0 i)) rt in emit1 fuel c (pos + 2) (Z.of_nat id :: (op PUSHGETGLOBAL) :: ws) lab (ps) rt1 ((pos + 1) :: sl)
      | _ => let '(id, rt1) := rt_enter (Reloc_const cst) rt in emit1 fuel c (pos + 2) (Z.of_nat id :: (op PUSHGETGLOBAL) :: ws) lab (ps) rt1 ((pos + 1) :: sl)
      end
  | Kpushfields 1 :: c =>
      if is_accu_dead c then emit1 fuel (Kpush :: c) (pos + 1) ((op GETFIELD0) :: ws) lab (ps) rt (sl)
      else emit1 fuel c (pos + 2) (Z.of_nat (1) :: (op PUSHFIELDS) :: ws) lab (ps) rt (sl)
  | Kpop n :: Kjump :: c =>
      emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op RETURN) :: ws) lab (ps) rt (sl)
  | i :: c =>
      match i with
      | Klabel lbl =>
          emit1 fuel c pos ws (set_label lab lbl pos) ps rt sl
      | Kacc n =>
          (if (n <? 8)%nat then emit1 fuel c (pos + 1) ((op ACC0 + Z.of_nat n) :: ws) lab (ps) rt (sl) else emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op ACC) :: ws) lab (ps) rt (sl))
      | Kenvacc n =>
          (if (n <=? 3)%nat then emit1 fuel c (pos + 1) ((op ENVACC0 + Z.of_nat n) :: ws) lab (ps) rt (sl) else emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op ENVACC) :: ws) lab (ps) rt (sl))
      | Koffsetclosure ofs =>
          (if (ofs <=? 1)%nat then emit1 fuel c (pos + 1) ((op OFFSETCLOSURE0 + Z.of_nat ofs) :: ws) lab (ps) rt (sl) else emit1 fuel c (pos + 2) (Z.of_nat (ofs) :: (op OFFSETCLOSURE) :: ws) lab (ps) rt (sl))
      | Kpush =>
          emit1 fuel c (pos + 1) ((op PUSH) :: ws) lab (ps) rt (sl)
      | Kpop n =>
          emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op POP) :: ws) lab (ps) rt (sl)
      | Kpush_retaddr lbl =>
          emit1 fuel c (pos + 2) (0 :: (op PUSH_RETADDR) :: ws) lab (mk_patch (pos + 1) lbl 0 :: ps) rt (sl)
      | Kshort_apply n =>
          emit1 fuel c (pos + 1) ((op APPLY1 + Z.of_nat n - 1) :: ws) lab (ps) rt (sl)
      | Kapply n =>
          emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op APPLY) :: ws) lab (ps) rt (sl)
      | Kappterm n sz =>
          (if (n <? 4)%nat then emit1 fuel c (pos + 2) (Z.of_nat (sz) :: (op APPTERM1 + Z.of_nat n - 1) :: ws) lab (ps) rt (sl) else emit1 fuel c (pos + 3) (Z.of_nat (sz) :: Z.of_nat (n) :: (op APPTERM) :: ws) lab (ps) rt (sl))
      | Kreturn n =>
          emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op RETURN) :: ws) lab (ps) rt (sl)
      | Kjump =>
          emit1 fuel c (pos + 2) ((0) :: (op RETURN) :: ws) lab (ps) rt (sl)
      | Krestart =>
          emit1 fuel c (pos + 1) ((op RESTART) :: ws) lab (ps) rt (sl)
      | Kgrab n =>
          emit1 fuel c (pos + 2) ((n) :: (op GRAB) :: ws) lab (ps) rt (sl)
      | Kgrabrec rec_arg =>
          emit1 fuel c (pos + 2) (Z.of_nat (rec_arg) :: (op GRABREC) :: ws) lab (ps) rt (sl)
      | Kclosure lbl n =>
          emit1 fuel c (pos + 3) (0 :: Z.of_nat (n) :: (op CLOSURE) :: ws) lab (mk_patch (pos + 2) lbl 0 :: ps) rt (sl)
      | Kclosurerec nfv init lbl_types lbl_bodies =>
          let '(pos1, ws1, ps1) := put_table lbl_types 0 (pos + 4) (Z.of_nat (init) :: Z.of_nat (nfv) :: Z.of_nat (#|lbl_bodies|) :: (op CLOSUREREC) :: ws) (ps) in let '(pos2, ws2, ps2) := put_table lbl_bodies 0 pos1 ws1 ps1 in emit1 fuel c pos2 ws2 lab ps2 rt (sl)
      | Kclosurecofix nfv init lbl_types lbl_bodies =>
          let '(pos1, ws1, ps1) := put_table lbl_types 0 (pos + 4) (Z.of_nat (init) :: Z.of_nat (nfv) :: Z.of_nat (#|lbl_bodies|) :: (op CLOSURECOFIX) :: ws) (ps) in let '(pos2, ws2, ps2) := put_table lbl_bodies 0 pos1 ws1 ps1 in emit1 fuel c pos2 ws2 lab ps2 rt (sl)
      | Kconst cst =>
          match cst with
          | Const_b0 i =>
              if is_immed i then
                if (i <=? 3)%nat then emit1 fuel c (pos + 1) ((op CONST0 + Z.of_nat i) :: ws) lab (ps) rt (sl)
                else emit1 fuel c (pos + 2) (Z.of_nat (i) :: (op CONSTINT) :: ws) lab (ps) rt (sl)
              else let '(id, rt1) := rt_enter (Reloc_const (Const_b0 i)) rt in emit1 fuel c (pos + 2) (Z.of_nat id :: (op GETGLOBAL) :: ws) lab (ps) rt1 ((pos + 1) :: sl)
          | _ => let '(id, rt1) := rt_enter (Reloc_const cst) rt in emit1 fuel c (pos + 2) (Z.of_nat id :: (op GETGLOBAL) :: ws) lab (ps) rt1 ((pos + 1) :: sl)
          end
      | Kmakeblock n t =>
          (if (0 <? n)%nat && (n <? 4)%nat then emit1 fuel c (pos + 2) (Z.of_nat (t) :: (op MAKEBLOCK1 + Z.of_nat n - 1) :: ws) lab (ps) rt (sl) else emit1 fuel c (pos + 3) (Z.of_nat (t) :: Z.of_nat (n) :: (op MAKEBLOCK) :: ws) lab (ps) rt (sl))
      | Kmakeswitchblock typlbl swlbl annot sz =>
          let '(id, rt1) := rt_enter (Reloc_annot annot) rt in emit1 fuel c (pos + 5) (Z.of_nat (sz) :: Z.of_nat id :: 0 :: 0 :: (op MAKESWITCHBLOCK) :: ws) lab (mk_patch (pos + 2) swlbl 0 :: mk_patch (pos + 1) typlbl 0 :: ps) rt1 ((pos + 3) :: sl)
      | Kswitch tbl_const tbl_block =>
          let '(pos1, ws1, ps1) := put_table tbl_const 0 (pos + 2) ((Z.of_nat #|tbl_block| + 256 * Z.of_nat #|tbl_const|) :: (op SWITCH) :: ws) (ps) in let '(pos2, ws2, ps2) := put_table tbl_block #|tbl_const| pos1 ws1 ps1 in emit1 fuel c pos2 ws2 lab ps2 rt (sl)
      | Kpushfields n =>
          emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op PUSHFIELDS) :: ws) lab (ps) rt (sl)
      | Kfield n =>
          (if (n <=? 1)%nat then emit1 fuel c (pos + 1) ((op GETFIELD0 + Z.of_nat n) :: ws) lab (ps) rt (sl) else emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op GETFIELD) :: ws) lab (ps) rt (sl))
      | Ksetfield n =>
          emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op SETFIELD) :: ws) lab (ps) rt (sl)
      | Kensurestackcapacity size =>
          emit1 fuel c (pos + 2) (Z.of_nat (size) :: (op ENSURESTACKCAPACITY) :: ws) lab (ps) rt (sl)
      | Kproj n =>
          emit1 fuel c (pos + 2) (Z.of_nat (n) :: (op PROJ) :: ws) lab (ps) rt (sl)
      | Kgetglobal kn =>
          let '(id, rt1) := rt_enter (Reloc_getglobal kn) rt in emit1 fuel c (pos + 2) (Z.of_nat id :: (op GETGLOBAL) :: ws) lab (ps) rt1 ((pos + 1) :: sl)
      | Kstop =>
          emit1 fuel c (pos + 1) ((op STOP) :: ws) lab (ps) rt (sl)
      end
  end
  end.


Fixpoint emit_segs (segs : list bytecodes) (pos : Z) (ws : list Z) (lab : PArray.array Z)
    (ps : list patch) (rt : rtable) (sl : list Z) : estate :=
  match segs with
  | [] => (pos, ws, lab, ps, rt, sl)
  | seg :: segs =>
      let '(pos, ws, lab, ps, rt, sl) := emit1 (2 * #|seg| + 1)%nat seg pos ws lab ps rt sl in
      emit_segs segs pos ws lab ps rt sl
  end.

(** 1 + the largest label defined by a [Klabel] of the code. *)
Definition max_label_code (segments : list bytecodes) : nat :=
  fold_left (fun n seg =>
    fold_left (fun n i => match i with Klabel l => Nat.max n (S l) | _ => n end) seg n)
    segments 0%nat.

(** The words, oldest first: [ws] holds the words from position [p] down
    to 0, newest first, and [ps] the patches of the references among
    them, in the same order. *)
Fixpoint finish (lpos : label -> Z) (ws : list Z) (ps : list patch) (p : Z) (acc : list Z)
    : list Z :=
  match ws with
  | [] => acc
  | w :: ws =>
      match ps with
      | mk_patch q l back :: ps' =>
          if (q =? p)%Z then finish lpos ws ps' (p - 1) ((lpos l - (q - back)) :: acc)
          else finish lpos ws ps (p - 1) (w :: acc)
      | [] => finish lpos ws [] (p - 1) (w :: acc)
      end
  end.

Definition to_memory_one (segments : list bytecodes) : list Z * list reloc_info * list Z :=
  let n := max_label_code segments in
  if (Z.of_nat n <=? Uint63.to_Z PArray.max_length)%Z then
    let '(pos, ws, lab, ps, rt, sl) :=
      emit_segs segments 0 [] (PArray.make (label_index n) 0) [] rt_empty [] in
    (finish (find_label_arr n lab) ws ps (pos - 1) [], rev_append (rt_rev rt) [], rev_append sl [])
  else to_memory_tr segments.

(** The specification of [emit1]: the fold of one step of the assembly
    over the items that [emit] produces. *)
Definition estep (st : estate) (it : item) : estate :=
  let '(pos, ws, lab, ps, rt, sl) := st in
  match it with
  | Word w => (pos + 1, w :: ws, lab, ps, rt, sl)
  | Lref l back => (pos + 1, 0 :: ws, lab, mk_patch pos l back :: ps, rt, sl)
  | Ldef l => (pos, ws, set_label lab l pos, ps, rt, sl)
  | Slot r => let '(id, rt1) := rt_enter r rt in (pos + 1, Z.of_nat id :: ws, lab, ps, rt1, pos :: sl)
  end.

(** [put_table] folds [estep] over the references of a table. *)
Lemma put_table_ok lbls first i pos ws lab ps rt sl :
  fold_left estep (mapi_rec (fun i l => Lref l (Z.of_nat (first + i))) lbls i)
    (pos, ws, lab, ps, rt, sl) =
  let '(pos', ws', ps') := put_table lbls (first + i) pos ws ps in (pos', ws', lab, ps', rt, sl).
Proof.
elim: lbls i pos ws ps => [|l lbls IH] i pos ws ps //=.
by rw IH Nat.add_succ_r.
Qed.

Lemma out_table_ok lbls first pos ws lab ps rt sl :
  fold_left estep (out_table lbls first) (pos, ws, lab, ps, rt, sl) =
  let '(pos', ws', ps') := put_table lbls first pos ws ps in (pos', ws', lab, ps', rt, sl).
Proof. by rw /out_table /mapi put_table_ok Nat.add_0_r. Qed.

Lemma emit1_ok fuel insns pos ws lab ps rt sl :
  emit1 fuel insns pos ws lab ps rt sl = fold_left estep (emit fuel insns) (pos, ws, lab, ps, rt, sl).
Proof.
have E2 p : p + 1 + 1 = p + 2 by lia.
have E3 p : p + 1 + 1 + 1 = p + 3 by lia.
have E4 p : p + 1 + 1 + 1 + 1 = p + 4 by lia.
have E5 p : p + 1 + 1 + 1 + 1 + 1 = p + 5 by lia.
elim: fuel insns pos ws lab ps rt sl => [|fuel IH] [|i c] pos ws lab ps rt sl //.
(* as in [emit_rev_ok]: both sides take the same branches; the tables and
   the relocations are handled after the items are folded. The first two
   instructions are split before [emit1] is unfolded: unfolded on a
   variable, its large body makes the kernel check slow. *)
case: i; intros; case: c => [|j c]; cbn [emit1 emit emit_instr].
all: repeat (match goal with |- context [match ?x with _ => _ end] =>
  lazymatch x with put_table _ _ _ _ _ => fail | rt_enter _ _ => fail | _ => destruct x end end;
  cbn [emit_instr]).
all: rw ?fold_left_app; cbn [fold_left estep app Zn out_label].
all: try (case: rt_enter => id rt1).
all: rw ?out_table_ok; cbn [fold_left estep Zn].
all: rw ?E5 ?E4 ?E3 ?E2.
all: try (case: put_table => [[p1 w1] q1]; rw out_table_ok; case: put_table => [[p2 w2] q2]).
all: exact: IH.
Qed.

Lemma emit_segs_ok segs pos ws lab ps rt sl :
  emit_segs segs pos ws lab ps rt sl =
  fold_left estep (concat (map emit_code segs)) (pos, ws, lab, ps, rt, sl).
Proof.
elim: segs pos ws lab ps rt sl => [|seg segs IH] pos ws lab ps rt sl //=.
rw emit1_ok fold_left_app /emit_code.
case: (fold_left estep _ _) => [[[[[pos' ws'] lab'] ps'] rt'] sl'].
exact: IH.
Qed.

(** The words [finish] writes, newest first. *)
Fixpoint patched (lpos : label -> Z) (ws : list Z) (ps : list patch) (p : Z) : list Z :=
  match ws with
  | [] => []
  | w :: ws =>
      match ps with
      | mk_patch q l back :: ps' =>
          if (q =? p)%Z then (lpos l - (q - back)) :: patched lpos ws ps' (p - 1)
          else w :: patched lpos ws ps (p - 1)
      | [] => w :: patched lpos ws [] (p - 1)
      end
  end.

Lemma finish_patched lpos ws ps p acc :
  finish lpos ws ps p acc = rev_append (patched lpos ws ps p) acc.
Proof.
elim: ws ps p acc => [|w ws IH] [|[q l b] ps] p acc //=.
by case: (q =? p)%Z; rw IH.
Qed.

Lemma patched_cons lpos w ws ps pos : Forall (fun q => p_pos q < pos) ps ->
  patched lpos (w :: ws) ps pos = w :: patched lpos ws ps (pos - 1).
Proof.
case: ps => [|[q l b] ps] //= /Forall_cons_iff [/= Hq _].
by have /Z.eqb_neq -> : q <> pos by lia.
Qed.

(** The fold of [estep] computes what [assemble_tr] computes, with the
    references patched afterwards, and the array of [label_arr_tr]. *)
Lemma fold_estep_ok lpos its pos ws lab ps rt sl :
  Forall (fun q => p_pos q < pos) ps ->
  let '(pos', ws', lab', ps', rt', sl') := fold_left estep its (pos, ws, lab, ps, rt, sl) in
  let '(wsA, tA, slA) := assemble_tr lpos pos its rt (patched lpos ws ps (pos - 1)) sl in
  patched lpos ws' ps' (pos' - 1) = wsA /\ rt' = tA /\ sl' = slA /\
  lab' = label_arr_tr pos its lab.
Proof.
elim: its pos ws lab ps rt sl => [|it its IH] pos ws lab ps rt sl Hps; first by [].
have Hps' : Forall (fun q => p_pos q < pos + 1) ps.
  by apply: (Forall_impl Hps) => q /=; lia.
case: it => [w|l b|l|r] /=.
- by move: (IH (pos + 1) (w :: ws) lab ps rt sl Hps'); rw Z.add_simpl_r patched_cons.
- have Hps2 : Forall (fun q => p_pos q < pos + 1) (mk_patch pos l b :: ps).
    by constructor => //=; lia.
  move: (IH (pos + 1) (0 :: ws) lab (mk_patch pos l b :: ps) rt sl Hps2).
  by rw Z.add_simpl_r /= Z.eqb_refl.
- exact: IH.
- case: rt_enter => id rt1.
  by move: (IH (pos + 1) (Z.of_nat id :: ws) lab ps rt1 (pos :: sl) Hps');
    rw Z.add_simpl_r patched_cons.
Qed.

Lemma assemble_tr_ext f g pos its t ws sl : (forall l, f l = g l) ->
  assemble_tr f pos its t ws sl = assemble_tr g pos its t ws sl.
Proof.
move=> H; elim: its pos t ws sl => [|it its IH] pos t ws sl //=.
case: it => [w|l b|l|r] /=; rw ?H ?IH //.
by case: rt_enter => id t'; rw IH.
Qed.

(** The labels: an [Ldef l] of the items comes from a [Klabel l] of the
    code. *)
Lemma push_acc_chain_sub n c nb x : In x (push_acc_chain n c nb).2 -> In x c.
Proof.
elim: {c}(S #|c|) {-2}c (Nat.lt_succ_diag_r #|c|) nb => [|k IH] c Hc nb; first lia.
case: c Hc => [|i c] //= Hc; case: i Hc => // Hc; case: c Hc => [|j c] //= Hc.
case: j Hc => // j Hc; case: (j =? n)%nat => //= /IH H.
by right; right; apply: H => /=; lia.
Qed.

Lemma push_envacc_chain_sub n c nb x : In x (push_envacc_chain n c nb).2 -> In x c.
Proof.
elim: {c}(S #|c|) {-2}c (Nat.lt_succ_diag_r #|c|) nb => [|k IH] c Hc nb; first lia.
case: c Hc => [|i c] //= Hc; case: i Hc => // Hc; case: c Hc => [|j c] //= Hc.
case: j Hc => // j Hc; case: (_ && _) => //= /IH H.
by right; right; apply: H => /=; lia.
Qed.

Lemma out_table_ldef lbls first l : ~ In (Ldef l) (out_table lbls first).
Proof.
rw /out_table /mapi; elim: lbls 0%nat => [|l' lbls IH] i //= [] //; exact: IH.
Qed.

Lemma emit_ldef fuel insns l : In (Ldef l) (emit fuel insns) -> In (Klabel l) insns.
Proof.
elim: fuel insns => [|fuel IH] [|i c] //.
cbn [emit].
(* split every match; the chains keep the code they skip *)
repeat (match goal with |- context [match ?x with _ => _ end] =>
  lazymatch x with
  | push_acc_chain ?n ?c ?k => move: (push_acc_chain_sub n c k); destruct x
  | push_envacc_chain ?n ?c ?k => move: (push_envacc_chain_sub n c k); destruct x
  | _ => destruct x end end; cbn [emit_instr]).
all: rw ?in_app_iff; cbn [In out_label Zn].
all: try (move=> Hsub /= [|]; [intuition discriminate | move=> /IH /Hsub; cbn; tauto]).
all: try (move=> [|]; [intuition (try discriminate; exfalso; apply: out_table_ldef; eassumption)
                      | move=> /IH; cbn; tauto]).
all: try (lazymatch goal with |- (forall _, _) -> _ => move=> _ end).
all: case=> [H|/IH /= H]; rw /Zn in H; intuition congruence.
Qed.

Definition klabel_max (n : nat) (i : instruction) : nat :=
  match i with Klabel l => Nat.max n (S l) | _ => n end.

Lemma klabel_max_ge seg n : (n <= fold_left klabel_max seg n)%nat.
Proof.
elim: seg n => [|i seg IH] n //=.
apply: Nat.le_trans (IH _); case: i => //= *; lia.
Qed.

Lemma klabel_max_in seg l n : In (Klabel l) seg -> (l < fold_left klabel_max seg n)%nat.
Proof.
elim: seg n => [|i seg IH] n //= [->|/IH //].
apply: Nat.lt_le_trans (klabel_max_ge _ _) => /=; lia.
Qed.

Lemma max_label_code_ok segs seg l n : In seg segs -> In (Klabel l) seg ->
  (l < fold_left (fun n seg => fold_left klabel_max seg n) segs n)%nat.
Proof.
have Hge segs' m : (m <= fold_left (fun n seg => fold_left klabel_max seg n) segs' m)%nat.
  elim: segs' m => [|s segs' IH] m //=; exact: Nat.le_trans (klabel_max_ge s m) (IH _).
elim: segs n => [|s segs IH] n //= [->|Hs] Hl; last exact: IH.
exact: Nat.lt_le_trans (klabel_max_in _ _ n Hl) (Hge _ _).
Qed.

(** [label_pos_ok], for an array of [n] cells. *)
Lemma find_label_arr_ok its n l :
  (forall l', In (Ldef l') its -> (l' < n)%nat) ->
  (Z.of_nat n <= Uint63.to_Z PArray.max_length)%Z ->
  find_label_arr n (label_arr_tr 0 its (PArray.make (label_index n) 0)) l =
  assoc_label l (label_positions 0 its).
Proof.
move=> Hdef Hn.
have Hmax : Uint63.to_Z PArray.max_length = 4194303%Z by [].
have HwB : (4194303 < Uint63.wB)%Z by [].
have Hidx m : (m <= n)%nat -> Uint63.to_Z (label_index m) = Z.of_nat m.
  by move=> Hm; apply: label_index_spec; lia.
rw /find_label_arr; case: (Nat.ltb_spec l n) => Hl; last first.
  by rw assoc_label_undef // => l' /Hdef; lia.
have Hlen : PArray.length (PArray.make (label_index n) 0%Z) = label_index n.
  rw PArray.length_make; have -> // : PrimInt63.leb (label_index n) PArray.max_length = true.
  by apply/Uint63.leb_spec; rw Hidx ?Hmax; lia.
move: (label_arr_tr_ok 0 its (PArray.make (label_index n) 0%Z) l) => /=.
rw PArray.get_make /= => -> //.
- move=> l' /Hdef H; rw Hlen; apply/Uint63.ltb_spec; rw !Hidx; lia.
- move=> l' /Hdef H /(f_equal Uint63.to_Z); rw !Hidx; lia.
Qed.

Theorem to_memory_one_ok segments : to_memory_one segments = to_memory_tr segments.
Proof.
rw /to_memory_one; case: ifP => [/Z.leb_le Hn|_] //.
rw emit_segs_ok /to_memory_tr items_rev_ok.
set its := concat _; set n := max_label_code segments.
case E: (fold_left estep its _) => [[[[[pos ws] lab] ps] rt] sl].
have := fold_estep_ok (find_label_arr n lab) its 0 [] (PArray.make (label_index n) 0) [] rt_empty []
  (Forall_nil _).
rw E.
have Hdef l : In (Ldef l) its -> (l < n)%nat.
  move=> /in_concat [its' [/in_map_iff [seg [<- Hseg]] /emit_ldef Hl]].
  exact: max_label_code_ok Hseg Hl.
case A: assemble_tr => [[wsA tA] slA] [Hw [-> [-> Hlab]]].
move: A; rw (assemble_tr_ext _ (label_pos its)) => [l|->].
  by rw Hlab label_pos_ok; apply: find_label_arr_ok.
by rw finish_patched Hw.
Qed.

Corollary to_memory_one_ok' segments :
  let '(ws, relocs, _) := to_memory_one segments in (ws, relocs) = to_memory segments.
Proof. by rw to_memory_one_ok; exact: to_memory_tr_ok. Qed.
