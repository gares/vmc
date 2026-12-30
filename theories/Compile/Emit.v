(** * Emission of the bytecode: a port of [Vmemitcodes]

    A port of [emit_instr] and of the peephole optimiser [emit]
    (rocq/kernel/vmemitcodes.ml:454-597) and of the label and relocation
    handling of [to_memory] (vmemitcodes.ml:325-372, 619-668), producing
    the word-level code of theories/Machine/Machine.v.

    ** Layout

    OCaml writes 32-bit little-endian words into a byte buffer and
    back-patches labels. Here a word is a [Z] (the value the C code reads
    with [*pc]); positions and label offsets count words, not bytes (OCaml
    divides byte displacements by 4 in [out_label_with_orig] and
    [backpatch]). The emission is done in two passes: [emit] produces a list
    of [item]s (words, label references, label definitions, relocation
    slots), [assemble] then places them and resolves labels and slots. The
    result is the same as OCaml's back-patching: an instruction's size never
    depends on label positions.

    ** Relocations

    [slot_for_*] write the identifier of a relocation (vmemitcodes.ml:
    360-372); [enter] gives equal relocations the same identifier, numbered
    from 0 in order of first occurrence. At link time ([Vmsymtable]) each
    identifier is replaced by an index in the global data
    [rocq_global_data]. The port keeps the identifiers in the code and
    returns the relocation table; [globals] encodes it as the global data
    array of Machine.v, i.e. the port assumes identifier [i] is linked to
    global slot [i].

    ** Deviations
    - [Ksequence] is not an instruction (Bytecodes.v): the program is a list
      of segments emitted one after the other, as [emit] does for
      [init_code @ [Ksequence c1; ...]]: the peephole patterns never span
      two segments.
    - [Kconst] of a non-immediate constant emits [GETGLOBAL] (or
      [PUSHGETGLOBAL]) with a relocation, as in OCaml. The global data of a
      sort or an inductive type is the accumulator OCaml's linker builds
      ([Vmvalues.obj_of_str_const]), whose atom holds the OCaml sort or
      inductive as a foreign value named by the compilation environment
      ([ge_sort_key], [ge_ind_key], Bytegen.v). The global data of a
      pre-built value ([Lval]) is the block it stands for.
    - [Kprim op kn] emits the opcode [CHECK<OP>INT63] of [op]
      ([PrimInt.opcode_of_prim_op], [Vmemitcodes.check_prim_op]) and the
      relocation [Reloc_getglobal kn] of the constant (its global data is
      the closure called when an argument is not an immediate).
    - [Kgetglobal kn] (a global constant) emits [GETGLOBAL] (or
      [PUSHGETGLOBAL] after [Kpush]) with the relocation
      [Reloc_getglobal kn], shared by all occurrences of [kn] as in
      OCaml's [RelocTable]. Its global data is [ge_const_val ge kn], the
      linking model of Bytegen.v ([Vmsymtable.slot_for_getglobal]).
    - [Kcamlprim o lbl] emits [CHECKCAMLCALL*], the label and the
      relocation [Reloc_caml_prim o], whose global data is the OCaml
      closure [Vcamlprim o] (vmsymtable.ml:213-252). The VM puts the 12
      OCaml primitives in fixed slots, first in the global data
      ([make_static_prim], [slot_for_caml_prim]); here the slot is
      allocated like any relocation. The difference is immaterial: only
      [gd[slot] = Vcamlprim o] matters, and the code and the global data
      are produced together. [Const_blob es] is the block of tag 0 of the
      elements.
    - [Kmkparray] emits [MAKEBLOCK1 0] followed by the ghost item
      [Lmark true], and [Kmakeblock 1 t] emits [MAKEBLOCK1 t] followed by
      [Lmark false]; [lit_table] lists the positions of the former
      ([Machine.clit]). *)

From Stdlib Require Import List ZArith Arith Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Values PrimInt PrimArray Machine.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope Z_scope.

Definition op (o : opcode) : Z := Z.of_nat (opcode_number o).

Lemma op_inj o1 o2 : op o1 = op o2 -> o1 = o2.
Proof.
rw /op => /Nat2Z.inj E; have := opcode_of_number_number o1.
by rw E opcode_of_number_number => -[].
Qed.

(** Relocations of the slice ([Vmemitcodes.reloc_info]). *)
Inductive reloc_info :=
| Reloc_annot (a : annot_switch)
| Reloc_const (c : structured_constant)
| Reloc_getglobal (kn : kername)
| Reloc_caml_prim (o : arr_op).

Definition eqb_reloc_info (r1 r2 : reloc_info) : bool :=
  match r1, r2 with
  | Reloc_annot a1, Reloc_annot a2 => eqb_annot_switch a1 a2
  | Reloc_const c1, Reloc_const c2 => eqb_structured_constant c1 c2
  | Reloc_getglobal kn1, Reloc_getglobal kn2 => eqb kn1 kn2
  | Reloc_caml_prim o1, Reloc_caml_prim o2 => arr_op_eqb o1 o2
  | _, _ => false
  end.

(** The output of the first pass. *)
Inductive item :=
| Word (w : Z)                (* [out env w], [out_int env w] *)
| Lref (l : label) (back : Z) (* [out_label_with_orig env orig l]:
                                 the offset of [l] from the word [back]
                                 words before this one *)
| Ldef (l : label)            (* [define_label env l]: no word *)
| Slot (r : reloc_info)       (* [slot_for env r] *)
| Lmark (b : bool).           (* ghost, no word: the two words before are
                                 a MAKEBLOCK1, of a literal handle iff [b] *)

(** [out_label env l]: relative to the label word itself. *)
Definition out_label (l : label) : item := Lref l 0.

(** [Kswitch] tables: relative to the start of the table ([org]). *)
Definition out_table (lbls : list label) (first : nat) : list item :=
  mapi (fun i l => Lref l (Z.of_nat (first + i))) lbls.

(** [Vmemitcodes.is_immed]: [0 <= i <= maxuint31] for the [nat] tags. *)
Definition is_immed (i : nat) : bool := (Z.of_nat i <=? 2147483647).

(** [Vmemitcodes.is_accu_dead] *)
Definition is_accu_dead (c : bytecodes) : bool :=
  match c with
  | (Kacc _ | Kenvacc _ | Kconst _ | Koffsetclosure _ | Kgetglobal _) :: _ => true
  | _ => false
  end.

Definition Zn (n : nat) : item := Word (Z.of_nat n).

(** [Vmemitcodes.emit_instr] (vmemitcodes.ml:454-553), slice cases. *)
Definition emit_instr (i : instruction) : list item :=
  match i with
  | Klabel lbl => [Ldef lbl]
  | Kacc n =>
      if (n <? 8)%nat then [Word (op ACC0 + Z.of_nat n)] else [Word (op ACC); Zn n]
  | Kenvacc n =>
      if (n <=? 3)%nat then [Word (op ENVACC0 + Z.of_nat n)]
      else [Word (op ENVACC); Zn n]
  | Koffsetclosure ofs =>
      if (ofs <=? 1)%nat then [Word (op OFFSETCLOSURE0 + Z.of_nat ofs)]
      else [Word (op OFFSETCLOSURE); Zn ofs]
  | Kpush => [Word (op PUSH)]
  | Kpop n => [Word (op POP); Zn n]
  | Kpush_retaddr lbl => [Word (op PUSH_RETADDR); out_label lbl]
  | Kshort_apply n =>
      (* assert (1 <= n && n <= 4) *)
      [Word (op APPLY1 + Z.of_nat n - 1)]
  | Kapply n => [Word (op APPLY); Zn n]
  | Kappterm n sz =>
      if (n <? 4)%nat then [Word (op APPTERM1 + Z.of_nat n - 1); Zn sz]
      else [Word (op APPTERM); Zn n; Zn sz]
  | Kreturn n => [Word (op RETURN); Zn n]
  | Kjump => [Word (op RETURN); Word 0]
  | Krestart => [Word (op RESTART)]
  | Kgrab n => [Word (op GRAB); Word n]
  | Kgrabrec rec_arg => [Word (op GRABREC); Zn rec_arg]
  | Kclosure lbl n => [Word (op CLOSURE); Zn n; out_label lbl]
  | Kclosurerec nfv init lbl_types lbl_bodies =>
      (* the labels of the types relative to the first of them, those of
         the bodies relative to the first of them *)
      [Word (op CLOSUREREC); Zn #|lbl_bodies|; Zn nfv; Zn init]
      ++ out_table lbl_types 0 ++ out_table lbl_bodies 0
  | Kclosurecofix nfv init lbl_types lbl_bodies =>
      [Word (op CLOSURECOFIX); Zn #|lbl_bodies|; Zn nfv; Zn init]
      ++ out_table lbl_types 0 ++ out_table lbl_bodies 0
  | Kconst (Const_b0 i) =>
      if is_immed i then
        if (i <=? 3)%nat then [Word (op CONST0 + Z.of_nat i)]
        else [Word (op CONSTINT); Zn i]
      else [Word (op GETGLOBAL); Slot (Reloc_const (Const_b0 i))]
  | Kconst c => [Word (op GETGLOBAL); Slot (Reloc_const c)]
  | Kmakeblock n t =>
      if (0 <? n)%nat && (n <? 4)%nat then
        Word (op MAKEBLOCK1 + Z.of_nat n - 1) :: Zn t :: (if (n =? 1)%nat then [Lmark false] else [])
      else [Word (op MAKEBLOCK); Zn n; Zn t]
  | Kmakeswitchblock typlbl swlbl annot sz =>
      [Word (op MAKESWITCHBLOCK); out_label typlbl; out_label swlbl;
       Slot (Reloc_annot annot); Zn sz]
  | Kswitch tbl_const tbl_block =>
      let lenb := #|tbl_block| in
      let lenc := #|tbl_const| in
      (* assert (lenb < 0x100 && lenc < 0x1000000);
         out_word env lenb lenc (lenc asr 8) (lenc asr 16) *)
      [Word (op SWITCH); Word (Z.of_nat lenb + 256 * Z.of_nat lenc)]
      ++ out_table tbl_const 0 ++ out_table tbl_block lenc
  | Kpushfields n => [Word (op PUSHFIELDS); Zn n]
  | Kfield n =>
      if (n <=? 1)%nat then [Word (op GETFIELD0 + Z.of_nat n)]
      else [Word (op GETFIELD); Zn n]
  | Ksetfield n => [Word (op SETFIELD); Zn n]
  | Kensurestackcapacity size => [Word (op ENSURESTACKCAPACITY); Zn size]
  | Kproj n => [Word (op PROJ); Zn n]
  | Ksubstinstance u => [Word (op SUBSTINSTANCE); Slot (Reloc_const (Const_univ_instance u))]
  | Kgetglobal kn => [Word (op GETGLOBAL); Slot (Reloc_getglobal kn)]
  | Kprim o kn =>
      (* [out env (check_prim_op op); slot_for_getglobal env q] *)
      [Word (op (opcode_of_prim_op o)); Slot (Reloc_getglobal kn)]
  | Kbranch lbl => [Word (op BRANCH); out_label lbl]
  | Kcamlprim o lbl =>
      (* [out env (check_caml_prim_op op); out_label env lbl;
         slot_for_caml_prim env op] *)
      [Word (op (opcode_of_arr_op o)); out_label lbl; Slot (Reloc_caml_prim o)]
  | Kmkparray => [Word (op MAKEBLOCK1); Zn 0; Lmark true]
  | Kstop => [Word (op STOP)]
  end.

(** The [aux] loop of the [Kpush :: Kacc n] peephole rule: the number of
    consecutive [Kpush; Kacc n] (the first one included) and the rest. *)
Fixpoint push_acc_chain (n : nat) (c : bytecodes) (nb : nat) : nat * bytecodes :=
  match c with
  | Kpush :: Kacc j :: c' => if (j =? n)%nat then push_acc_chain n c' (S nb) else (nb, c)
  | _ => (nb, c)
  end.

(** The [aux] loop of the [Kpush :: Kenvacc n] rule: [Kpush; Kenvacc j]
    with [j = n - nb] (OCaml's [int]s: never true for [nb > n]). *)
Fixpoint push_envacc_chain (n : nat) (c : bytecodes) (nb : nat) : nat * bytecodes :=
  match c with
  | Kpush :: Kenvacc j :: c' =>
      if (nb <=? n)%nat && (j =? n - nb)%nat then push_envacc_chain n c' (S nb)
      else (nb, c)
  | _ => (nb, c)
  end.

(** [Vmemitcodes.emit] (vmemitcodes.ml:557-597) on one code segment. The
    OCaml function recurses on suffixes of its argument, except for the
    [Kpushfields 1] rule, which continues on [Kpush :: c]; [fuel] bounds
    the recursion ([emit_code] gives enough). *)
Fixpoint emit (fuel : nat) (insns : bytecodes) : list item :=
  match fuel with
  | O => []
  | S fuel =>
  match insns with
  | [] => []
  (* Peephole optimizations *)
  | Kpush :: Kacc n :: c =>
      let '(nb, c') := push_acc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (7 <? n)%nat) then
        [Word (op PUSHACCMANY); Zn n; Zn nb] ++ emit fuel c'
      else
        (if (n =? 0)%nat then [Word (op PUSH)]
         else if (n <? 8)%nat then [Word (op PUSHACC1 + Z.of_nat n - 1)]
         else [Word (op PUSHACC); Zn n]) ++ emit fuel c
  | Kpush :: Kenvacc n :: c =>
      let '(nb, c') := push_envacc_chain n c 1 in
      if (3 <=? nb)%nat || ((2 <=? nb)%nat && (3 <? n)%nat) then
        [Word (op PUSHENVACCMANY); Zn (n + 1 - nb); Zn nb] ++ emit fuel c'
      else
        (if (n <=? 3)%nat then [Word (op PUSHENVACC0 + Z.of_nat n)]
         else [Word (op PUSHENVACC); Zn n]) ++ emit fuel c
  | Kpush :: Koffsetclosure ofs :: c =>
      (if (ofs <=? 1)%nat then [Word (op PUSHOFFSETCLOSURE0 + Z.of_nat ofs)]
       else [Word (op PUSHOFFSETCLOSURE); Zn ofs]) ++ emit fuel c
  | Kpush :: Kgetglobal kn :: c =>
      [Word (op PUSHGETGLOBAL); Slot (Reloc_getglobal kn)] ++ emit fuel c
  | Kpush :: Kconst cst :: c =>
      (match cst with
       | Const_b0 i =>
           if is_immed i then
             if (i <=? 3)%nat then [Word (op PUSHCONST0 + Z.of_nat i)]
             else [Word (op PUSHCONSTINT); Zn i]
           else [Word (op PUSHGETGLOBAL); Slot (Reloc_const (Const_b0 i))]
       | _ => [Word (op PUSHGETGLOBAL); Slot (Reloc_const cst)]
       end)
      ++ emit fuel c
  | Kpushfields 1 :: c =>
      if is_accu_dead c then [Word (op GETFIELD0)] ++ emit fuel (Kpush :: c)
      else emit_instr (Kpushfields 1) ++ emit fuel c
  | Kpop n :: Kjump :: c => [Word (op RETURN); Zn n] ++ emit fuel c
  (* Default case *)
  | i :: c => emit_instr i ++ emit fuel c
  end
  end.

Definition emit_code (insns : bytecodes) : list item := emit (2 * #|insns| + 1) insns.

(** ** Second pass: placement, labels and relocations *)

Definition item_size (it : item) : Z :=
  match it with Ldef _ | Lmark _ => 0 | _ => 1 end.

(** The position of each label definition, as an association list. *)
Fixpoint label_positions (pos : Z) (its : list item) : list (label * Z) :=
  match its with
  | [] => []
  | Ldef l :: its => (l, pos) :: label_positions pos its
  | it :: its => label_positions (pos + item_size it) its
  end.

Fixpoint assoc_label (l : label) (tbl : list (label * Z)) : Z :=
  match tbl with
  | [] => 0   (* undefined label: OCaml's [to_memory] asserts there is none *)
  | (l', p) :: tbl => if (l =? l')%nat then p else assoc_label l tbl
  end.

(** [Vmemitcodes.enter]: the identifier of relocation [r] in [tbl] (the
    relocations met so far, in order of identifiers), adding it if new. *)
Fixpoint find_reloc (r : reloc_info) (tbl : list reloc_info) (i : nat) : option nat :=
  match tbl with
  | [] => None
  | r' :: tbl => if eqb_reloc_info r r' then Some i else find_reloc r tbl (S i)
  end.

Definition enter (r : reloc_info) (tbl : list reloc_info) : nat * list reloc_info :=
  match find_reloc r tbl 0 with
  | Some i => (i, tbl)
  | None => (#|tbl|, tbl ++ [r])
  end.

(** Places the items from position [pos]: the words and the relocation
    table. *)
Fixpoint assemble (lbls : list (label * Z)) (pos : Z) (its : list item)
    (relocs : list reloc_info) : list Z * list reloc_info :=
  match its with
  | [] => ([], relocs)
  | Word w :: its =>
      let '(ws, relocs) := assemble lbls (pos + 1) its relocs in (w :: ws, relocs)
  | Lref l back :: its =>
      let w := assoc_label l lbls - (pos - back) in
      let '(ws, relocs) := assemble lbls (pos + 1) its relocs in (w :: ws, relocs)
  | Ldef _ :: its | Lmark _ :: its => assemble lbls pos its relocs
  | Slot r :: its =>
      let '(id, relocs) := enter r relocs in
      let '(ws, relocs) := assemble lbls (pos + 1) its relocs in
      (Z.of_nat id :: ws, relocs)
  end.

(** [Vmemitcodes.to_memory] on the segments of a program: the code and the
    relocation table. *)
Definition to_memory (segments : list bytecodes) : list Z * list reloc_info :=
  let its := concat (map emit_code segments) in
  assemble (label_positions 0 its) 0 its [].

(** The ghost table of the literal handles: the positions of the
    [MAKEBLOCK1 0] instructions of the [Kmkparray]s (Bytecodes.v), two
    words before their [Lmark true]. *)
Fixpoint lit_positions (pos : Z) (its : list item) : list Z :=
  match its with
  | [] => []
  | Lmark true :: its => (pos - 2)%Z :: lit_positions pos its
  | it :: its => lit_positions (pos + item_size it) its
  end.

Definition lit_table (segments : list bytecodes) : list Z :=
  lit_positions 0 (concat (map emit_code segments)).

(** ** Global data

    The values of the relocations, as the OCaml runtime represents them:
    an [annot_switch] record is a block of tag 0 with fields [rtbl]
    (an array of pairs, i.e. a block of tag 0 of blocks of tag 0, or the
    atom [Atom(0)] when empty), [tailcall] ([Val_true] is [Val_int 1]) and
    [max_stack_size]; [Const_b0 t] is [Val_int t]; [Const_sort s] and
    [Const_ind ind] are accumulators of atoms [Asort s], [Aind ind] and no
    argument ([Vmvalues.obj_of_atom]), whose OCaml payload is named by the
    compilation environment [ge]; [Const_val c] is the pre-built block
    ([value_of_sconst]); [Const_uint i] is the immediate [i]
    ([Vmvalues.val_of_uint]: never emitted as a
    [CONSTINT], vmemitcodes.ml:467-473, but loaded by GETGLOBAL);
    [Const_univ_instance u] is the OCaml instance of [u] ([level_val]);
    [Reloc_getglobal kn] is what the linker puts in
    the slot of [kn], [ge_const_val ge kn]. *)
Definition value_of_reloc_table (t : reloc_table) : value :=
  Vblock 0 (map (fun '(tag, ar) => Vblock 0 [Vint (int_of_nat tag); Vint (int_of_nat ar)]) t).

Definition value_of_annot (a : annot_switch) : value :=
  Vblock 0 [value_of_reloc_table (rtbl a);
            Vint (if tailcall a then 1%uint63 else 0%uint63);
            Vint (int_of_nat (max_stack_size a))].

(** The representation of a constructor with fields: the block of tag
    [t] below [last_non_constant_constructor_tag]; above, the block of
    tag 245 whose field 0 is the integer [t - 245], followed by the fields
    ([Vmbytegen.nest_block], [Vmlambda.as_value], [Vmvalues.branch_arg]). *)
Definition block_val (t : nat) (ws : list value) : value :=
  if (t <? last_non_constant_constructor_tag)%nat then Vblock (Z.of_nat t) ws
  else Vblock (Z.of_nat last_non_constant_constructor_tag)
         (Vint (int_of_nat (t - last_non_constant_constructor_tag)) :: ws).

(** [block_val t ws] is a block of tag at most 245: closes a goal with a
    hypothesis that equates it with another kind of value. *)
Ltac block_val_absurd :=
  match goal with
  | H : block_val _ _ = _ |- _ => by move: H; rw /block_val; case: Nat.ltb
  | H : _ = block_val _ _ |- _ => by move: H; rw /block_val; case: Nat.ltb
  end.

(** The block [Vmlambda.as_value] builds for a structured constant: as
    [val_of_block], with tags above [last_non_constant_constructor_tag]
    nested as [code_makeblock] nests them ([block_val]). *)
Fixpoint value_of_sconst (c : sconst) : value :=
  match c with
  | SCint t => Vint (int_of_nat t)
  | SCuint i => Vint i
  | SCblock t args => block_val t (map value_of_sconst args)
  end.

(** The OCaml level [l] (Values.v): its hash, and the name of a global
    level, are the OCaml data named by [ge_level_key ge l]. *)
Definition level_val (ge : glob_env) (l : Universes.Level.t) : value :=
  let h := Vforeign (ge_level_key ge l) in
  match l with
  | Universes.Level.lzero => set_level h
  | Universes.Level.level _ => glob_level h h
  | Universes.Level.lvar n => var_level h n
  end.

Definition value_of_const (ge : glob_env) (c : structured_constant) : value :=
  match c with
  | Const_b0 t => Vint (int_of_nat t)
  | Const_sort s => accu_of (atom_sort (ge_sort_key ge s)) []
  | Const_ind ind => accu_of (atom_ind (ge_ind_key ge ind)) []
  | Const_val v => value_of_sconst v
  | Const_uint i => Vint i
  | Const_univ_instance u => inst_block (map (level_val ge) u)
  | Const_blob es => Vblock 0 (map value_of_sconst es)
  end.

Definition value_of_reloc (ge : glob_env) (r : reloc_info) : value :=
  match r with
  | Reloc_annot a => value_of_annot a
  | Reloc_const c => value_of_const ge c
  | Reloc_getglobal kn => ge_const_val ge kn
  | Reloc_caml_prim o => Vcamlprim o
  end.

Definition globals (ge : glob_env) (relocs : list reloc_info) : list value :=
  map (value_of_reloc ge) relocs.

(** ** The whole compiler, and the linked code image

    [compile_program env lam] is the code image of [lam]: the code of [lam]
    ([Vmbytegen.compile] followed by [to_memory]) at position 0, followed
    by the code of the bodies of the constants the linker loads
    ([ge_link env], [Bytegen.image_segments]), with one relocation table
    for the whole image (the global data, shared as [Vmsymtable]'s global
    table shares equal relocations); its free variables are the term's.
    The code of [lam] starts at position 0 and expects in [rocq_env] a
    closure whose fields from 2 on hold the values of [cp_fv], in order.
    With [ge_link env = []] it is the code of [lam] alone.

    The image ends with [static_code N M], code that the VM allocates outside
    any program and that the model puts after the code of the program,
    where no label points, because it has one code memory:
    - the fragments [popstop_code n] of vm.ml:14-29, [POP n; STOP]
      ([rocq_pushpop], rocq_fix_code.c:79-99; STOP alone for [n = 0], the
      fragment [stop]). A re-entry of the conversion test on the branches
      of a stuck match not in tail position returns through
      [popstop_code n], with [n] the size of the stack the match saved.
      The VM allocates them on demand; the image has those the program can
      need, for [n] from 0 to [N], the largest size operand of its
      MAKESWITCHBLOCKs ([max_saved]; Main/Popstop.v proves that it is
      enough);
    - the fragments [relaccu_code n] of vmvalues.ml:541-556, [MAKEACCU n]
      ([rocq_makeaccu], rocq_fix_code.c:68-77). To compare two fixpoints at
      level [k], the conversion test replaces the code of the function [j]
      by [relaccu_code (k + j)]. The VM allocates them on demand, in a table
      that grows; the image has those of the levels [n < M], with [M] given
      by the environment ([ge_makeaccu]), since the program does not bound
      the levels. Only the re-entries of the conversion test run this code
      (Compile/Static.v keeps it out of the instructions that a run of the
      program can reach; Main/Popstop.v proves where it is);
    - the code of the C global [accumulate] (rocq_fix_code.c,
      [init_static]): one ACCUMULATE, the last word. *)
Definition popstop_frag (n : nat) : list Z :=
  match n with
  | O => [op STOP]
  | S _ => [op POP; Z.of_nat n; op STOP]
  end.

Definition popstop_frags (N : nat) : list Z := concat (map popstop_frag (seq 0 (S N))).

Definition makeaccu_frags (M : nat) : list Z :=
  concat (map (fun n => [op MAKEACCU; Z.of_nat n]) (seq 0 M)).

Definition static_code (N M : nat) : list Z :=
  popstop_frags N ++ makeaccu_frags M ++ [op ACCUMULATE].

(** The number of stack words an instruction saves in a blocked match. *)
Definition saved_size (i : instruction) : nat :=
  match i with Kmakeswitchblock _ _ _ sz => sz | _ => O end.

Definition max_saved (segments : list bytecodes) : nat :=
  list_max (map saved_size (concat segments)).

Record program := mk_program {
  pg_fv : list fv_elem;
  pg_code : code;     (* the words, and the ghost table [lit_table] *)
  pg_globals : list value;
  pg_popstop : nat;  (* the last [n] with a [popstop_code n] in the image *)
  pg_makeaccu : nat  (* the number of fragments [MAKEACCU n] in the image *) }.

Definition compile_program (env : glob_env) (lam : lambda) : program :=
  let cp := compile env lam in
  let '(code, relocs) := to_memory (image_segments env lam) in
  let N := max_saved (image_segments env lam) in
  let M := ge_makeaccu env in
  mk_program (cp_fv cp) (mkCode (code ++ static_code N M) (lit_table (image_segments env lam)))
    (globals env relocs) N M.

Definition pg_lit (P : program) : list Z := clit (pg_code P).

(** The position of [accumulate] in the code image. *)
Definition accumulate_pos (P : program) : Z := Z.of_nat (length (pg_code P)) - 1.

(** The position of [MAKEACCU n] in the code image; [None] if the image
    does not have the fragment. *)
Definition makeaccu_pos (P : program) (n : nat) : option Z :=
  if (n <? pg_makeaccu P)%nat
  then Some (accumulate_pos P - 2 * Z.of_nat (pg_makeaccu P) + 2 * Z.of_nat n) else None.

(** The positions of the fragments [MAKEACCU n] in the code image. *)
Definition makeaccu_bounds (P : program) : list Z :=
  map (fun n => accumulate_pos P - 2 * Z.of_nat (pg_makeaccu P) + 2 * Z.of_nat n)%Z (seq 0 (pg_makeaccu P)).

Lemma makeaccu_pos_bounds P n p : makeaccu_pos P n = Some p -> In p (makeaccu_bounds P).
Proof.
unfold makeaccu_pos, makeaccu_bounds. case: Nat.ltb_spec => // Hn [<-].
apply: in_map. apply/in_seq. split; [exact: Nat.le_0_l|exact: Hn].
Qed.

(** The positions of [stop] and of [popstop_code n] in the code image;
    [None] if the image does not have the fragment. *)
Definition stop_pos (P : program) : Z :=
  accumulate_pos P - 2 * Z.of_nat (pg_makeaccu P) - (3 * Z.of_nat (pg_popstop P) + 1).

(** The position of the fragment [n] from that of the fragment 0. *)
Definition popstop_ofs (n : nat) : Z :=
  match n with O => 0 | S m => 3 * Z.of_nat m + 1 end.

Definition popstop_pos (P : program) (n : nat) : option Z :=
  if (n <=? pg_popstop P)%nat then Some (stop_pos P + popstop_ofs n) else None.
