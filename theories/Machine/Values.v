(** * Abstract values of the Rocq bytecode VM (layer L2)

    The values the interpreter [rocq_interprete] (rocq/kernel/byterun/
    rocq_interp.c) manipulates are OCaml heap words. This file abstracts them
    while keeping the shape of the memory layout, so that the representation
    relation of layer L3 is a direct, field-by-field correspondence:

    - an immediate [Val_long n] is [Vint i], [i : PrimInt63.int] the 63
      bits of the word above its tag bit (on a 64-bit machine); Rocq uses
      them for constant constructors (SWITCH on [Long_val],
      rocq_interp.c:1106-1110) and for primitive integers. The C reads an
      immediate either signed, [Long_val]/[Int_val] ([imm_of_int]), or as
      a raw word; it builds one with [Val_long]/[Val_int] ([int_of_imm]).
      Each instruction of Machine.v says which reading it uses;
    - a structured block of tag [t] and fields [f0 .. fk] is [Vblock t fs];
      Rocq uses them for non-constant constructors (MAKEBLOCK*,
      rocq_interp.c:971-1042) and for atoms (see below);
    - a block of tag [Closure_tag] (247) is [Vclos cp info env]: field 0 is the
      code pointer [cp], field 1 the closure info [info] (always [Val_int(2)]:
      the environment starts at offset 2), fields 2.. are [env]
      (vmbytegen.ml:30-35, vmvalues.ml:208-210);
    - a bytecode wrapper, a block of tag [Abstract_tag] (251) and size 1
      whose field is a raw code pointer [cp], is [Vcode cp]; MAKESWITCHBLOCK
      builds them for the two labels of a switch (rocq_interp.c:1297-1302:
      [Rocq_alloc_small(accu, 1, Abstract_tag); Code_val(accu) = typlbl]);
    - a return address [StoreRA(cp)] (a stack word, see [stack_item] below)
      copied into a heap block is [Vretaddr cp]: MAKESWITCHBLOCK copies raw
      stack words, which may include return frames, into the block saving
      the stack of a blocked match (rocq_interp.c:1279-1295);
    - an OCaml value that the VM only stores and moves, and never inspects
      (e.g. the [id_key] carried by an [ATOM_ID_TAG] atom) is [Vforeign k];
      [k] names it in a table kept by the OCaml side.

    [field v i] is OCaml's [Field(v, i)] and [tag_of v] its [Tag_val(v)], on
    the values where they denote a value.

    Accumulators are not a separate constructor: as in C, they are closures
    whose code pointer is the static [accumulate] code (rocq_fix_code.c:55-56)
    and whose fields are [atom; arg1; ...; argn]
    (vmvalues.ml:229-237: [At_[accumulate | envofs=2 | accu | arg1 ... argn]]).

    - a block of mutually recursive closures built by CLOSUREREC
      (rocq_interp.c:846-875, vmbytegen.ml:46-57),
      [[clos_t|C0|info0|infix_t|C1|info1| ... |infix_t|Cn-1|infon-1=2|fv0|...|fvm-1|type]],
      pointed to at its function [i] (the field holding [Ci], after the
      [Infix_tag] header for [i > 0]), is [Vinfix cps env i]: [cps] are the
      code pointers [C0 .. Cn-1], [env] the fields after the last function
      ([fv0 .. fvm-1] and the type vector). Field [k] of the pointer is the
      field [3i + k] of the block ([field]); its tag is [Closure_tag] for
      [i = 0], [Infix_tag] otherwise. [Vclos] is the case of a block with a
      single code pointer, pointed to at its start;
    - the type vector of CLOSUREREC, an [Abstract_tag] block whose fields
      are raw code pointers, is [Vcodes cps].

    - a cofixpoint accumulator, the only mutable block of the VM
      ([[accumulate | 2 | atom | arg1 ... argn]] whose atom is
      [[Cfx_t | fcofix]] or, once forced, [[Cfxe_t | fcofix | result]]:
      vmbytegen.ml:66-98; CLOSURECOFIX, rocq_interp.c:916-972, and SETFIELD,
      1143-1148), is [Vref l]: a pointer to the cell [l] of the store (see
      "The store" below), which holds its atom and its arguments. Every
      other value is immutable, and a tree.

    - a primitive array, an OCaml ['a Parray.t] handle (a block of tag 0
      and size 1, parray.ml:82-87) whose logical value has the elements
      [es] and the default [d], is [Varray es d]: the result of an OCaml
      call (make, set, copy), or the handle of a non-constant literal once
      built ([Imkparray], Machine.v). Its internals belong to the OCaml
      side, which mutates them (rerooting), so it has no field and no tag
      here: the instructions that read a header or a field are stuck on
      it, as the VM never reads them on a well-typed array;
    - the OCaml closure of an operation on arrays that the linker puts in
      the global data ([Vmvalues.parray_*], vmsymtable.ml:213-252) is
      [Vcamlprim op]. Only CHECKCAMLCALL calls it; it has no field, no
      tag and no code pointer here. GETGLOBAL loads it as any slot, as the
      VM does, but the compiler never emits a GETGLOBAL on such a slot, and
      every other instruction is stuck on it.

    Room left for later extensions (not defined here):
    - the atoms with tags 3-7 ([ATOM_PROJ_TAG] .. [ATOM_COFIXEVALUATED_TAG],
      rocq_values.h:24-28) are [Vblock]s whose fields are VM values. The
      switch atom built by MAKESWITCHBLOCK is
      [Vblock atom_switch_tag [accu; zipper]], where the zipper (a
      [vswitch] record, vmvalues.ml:196-202) is
      [Vblock default_tag [Vcode typlbl; Vcode swlbl; annot; stk; env]].
    - boxed primitive values ([float64] with [Double_tag]) will be new
      constructors of [value]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From Corelib Require Import PrimInt63.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Export PrimInt.
Import ListNotations.

Open Scope Z_scope.

(** ** Code pointers *)

(** A code pointer is either a position in the code being executed (a word
    index, see Machine.v) or the static one-word code [accumulate], which
    holds the single instruction [ACCUMULATE] (rocq_fix_code.c:55-65). The
    latter lives outside every compiled code segment, hence its own
    constructor. *)
Inductive codeptr : Type :=
| Cpos (p : Z)
| Caccumulate.

(** ** Values *)

(** Lets Rocq derive a nested induction principle for [value]
    (its fields are lists of values). *)
Scheme All for list.

Inductive value : Type :=
| Vint (i : int)
| Vblock (tag : Z) (fields : list value)
| Vclos (cp : codeptr) (info : Z) (env : list value)
| Vcode (cp : codeptr)
| Vretaddr (cp : codeptr)
| Vforeign (k : nat)
| Vinfix (cps : list codeptr) (env : list value) (i : nat)
| Vcodes (cps : list codeptr)
| Vref (l : nat)
| Vextra (n : nat)
| Varray (es : list value) (d : value)
| Vcamlprim (op : arr_op).

(** Immediates are written as [int] literals: [Vint 3] is [Vint 3%uint63]. *)
Arguments Vint i%_uint63_scope.

(** ** Tags (rocq_values.h, OCaml's mlvalues.h) *)

Definition default_tag : Z := 0.     (* rocq_values.h:19 *)
Definition closure_tag : Z := 247.
Definition infix_tag : Z := 249.
Definition abstract_tag : Z := 251.  (* OCaml's mlvalues.h *)

(** Largest tag of an OCaml non-constant constructor
    ([Obj.last_non_constant_constructor_tag], 245 with the OCaml of the opam
    switch). The compiler never emits larger [MAKEBLOCK] tags: it nests the
    remaining constructors under this tag (vmbytegen.ml:466-479). Larger tags
    have a meaning for the OCaml runtime (e.g. [Forward_tag], [Closure_tag]),
    so a [Vblock] with such a tag would not be an ordinary block. *)
Definition max_block_tag : Z := 245.

(** Atom tags (rocq_values.h:21-28). The comment in vmvalues.ml:230-235 gives
    stale numbers; the code (vmvalues.ml:37-43) uses these. *)
Definition atom_id_tag : Z := 0.
Definition atom_inductive_tag : Z := 1.
Definition atom_type_tag : Z := 2.
Definition atom_proj_tag : Z := 3.
Definition atom_fix_tag : Z := 4.
Definition atom_switch_tag : Z := 5.
Definition atom_cofix_tag : Z := 6.
Definition atom_cofixevaluated_tag : Z := 7.

(** The closure info word written by every closure allocation in the slice
    ([Field(accu, 1) = Val_int(2)], e.g. rocq_interp.c:753, 835): the
    environment starts at field 2. *)
Definition closure_info : Z := 2.

(** ** Fields and tags *)

(** The field [a] of a block of mutually recursive closures with [n]
    functions (see [Vinfix]): code pointers and [Infix_tag] headers are not
    values; the info word of the function [j] is
    [Val_int((n - j) * 3 - 1)] (the offset from its code pointer to the
    environment, rocq_interp.c:861-866). *)
Definition rec_field (n : nat) (env : list value) (a : nat) : option value :=
  if (a <? 3 * n - 1)%nat then
    if (a mod 3 =? 1)%nat then Some (Vint (int_of_nat ((n - a / 3) * 3 - 1)%nat)) else None
  else nth_error env (a - (3 * n - 1))%nat.

Lemma rec_field_info n e j :
  (j < n)%nat -> rec_field n e (3 * j + 1) = Some (Vint (int_of_nat ((n - j) * 3 - 1))).
Proof.
move=> Hj. rw /rec_field.
have -> : (3 * j + 1 <? 3 * n - 1)%nat = true by apply/Nat.ltb_lt; lia.
have E3 : (3 * j + 1 = 1 + j * 3)%nat by lia.
have Em : Nat.modulo (3 * j + 1) 3 = 1%nat by rw E3 Nat.Div0.mod_add.
have Ed : Nat.div (3 * j + 1) 3 = j by rw E3 Nat.div_add.
by rw Em Ed.
Qed.

(** [Field(v, i)]. Field 0 of a closure is its raw code pointer, which is
    not a value; field 0 of a [Vcode] is a raw code pointer too. The
    fields of a cofixpoint accumulator [Vref l] are in the store: see
    [sfield]. *)
Definition field (v : value) (i : nat) : option value :=
  match v with
  | Vblock _ fs => nth_error fs i
  | Vclos _ info fs =>
      match i with
      | O => None
      | S O => Some (Vint (int_of_imm info))
      | S (S i) => nth_error fs i
      end
  | Vinfix cps env j => rec_field (length cps) env (3 * j + i)%nat
  | _ => None
  end.

(** [Tag_val(v)], on blocks. *)
Definition tag_of (v : value) : option Z :=
  match v with
  | Vblock t _ => Some t
  | Vclos _ _ _ => Some closure_tag
  | Vcode _ => Some abstract_tag
  | Vinfix _ _ j => Some (if (j =? 0)%nat then closure_tag else infix_tag)
  | Vcodes _ => Some abstract_tag
  | Vref _ => Some closure_tag
  | _ => None
  end.

(** A value with a field has a tag. *)
Lemma field_tag_of v k u : field v k = Some u -> exists t, tag_of v = Some t.
Proof. case: v => //= *; by eexists. Qed.

(** ** Atoms and accumulators *)

(** The inert atoms of [vmvalues.ml:262-265] ([Aid], [Aind], [Asort]) are
    OCaml variants, i.e. blocks of tag 0, 1, 2 with one field holding the
    OCaml payload, which the VM never inspects. *)
Definition atom_id (k : nat) : value := Vblock atom_id_tag [Vforeign k].

(** The atom of the variable of level [n], [Aid (RelKey n)], as it lies in
    the atom table [rocq_atom_tbl] that vm.ml passes to every run of the
    interpreter ([Vmsymtable.vm_interp]: [get_atom_rel ()], whose entry [n]
    is [Aid (RelKey n)], vmvalues.ml:528-556) and that MAKEACCU reads
    (rocq_interp.c:1386). Its payload is not opaque to the model: [RelKey n]
    is the third constructor of [id_key] (vmvalues.ml:248-252), a block of
    tag 2 holding the immediate [n]. *)
Definition relkey_tag : Z := 2.
Definition rel_atom (n : nat) : value :=
  Vblock atom_id_tag [Vblock relkey_tag [Vint (int_of_nat n)]].
Definition atom_ind (k : nat) : value := Vblock atom_inductive_tag [Vforeign k].
Definition atom_sort (k : nat) : value := Vblock atom_type_tag [Vforeign k].

(** The atom of a projection blocked on the accumulator [acc], built by
    PROJ (rocq_interp.c:1186-1190): [ATOM_PROJ_TAG | Val_int(n) | acc],
    [n] the index of the projection (vmvalues.ml: [proj_tag],
    [atom_of_proj], read back as the zipper [Zproj n]). *)
Definition proj_atom (n : nat) (acc : value) : value :=
  Vblock atom_proj_tag [Vint (int_of_nat n); acc].

(** ** Universe instances

    A universe instance [UVars.Instance.t = Quality.t array * Level.t array]
    (uVars.ml:98) is the OCaml pair block of tag 0 holding its two arrays;
    an empty array is the static [Atom(0)], i.e. [Vblock default_tag []].
    MetaRocq has no sort qualities: the quality array is always empty. A
    level [Level.t = { hash : int; data : RawLevel.t }] (univ.ml:133-135)
    is a block of tag 0 with two fields; its [data] is [Set] (the immediate
    [Vint 0]), [Level g] (a block of tag 0 holding the OCaml name [g]) or
    [Var n] (a block of tag [var_level_tag] holding [Vint n]). The hash is
    never read by the VM. *)
Definition inst_block (levels : list value) : value :=
  Vblock default_tag [Vblock default_tag []; Vblock default_tag levels].

Definition var_level_tag : Z := 1.

Definition set_level (hash : value) : value := Vblock default_tag [hash; Vint 0].
Definition glob_level (hash g : value) : value := Vblock default_tag [hash; Vblock default_tag [g]].
Definition var_level (hash : value) (n : nat) : value :=
  Vblock default_tag [hash; Vblock var_level_tag [Vint (int_of_nat n)]].

(** An accumulator: atom [a] applied to [args]. *)
Definition accu_of (a : value) (args : list value) : value :=
  Vclos Caccumulate closure_info (a :: args).

Definition is_accumulator (v : value) : bool :=
  match v with
  | Vclos Caccumulate _ (_ :: _) => true
  | _ => false
  end.

(** ** The store

    The mutable part of the heap: one cell for each cofixpoint accumulator
    (CLOSURECOFIX, and ACCUMULATE applied to one), holding the atom (field
    2 of the block) and the arguments (fields 3..). A location is an index
    in the list. The only operations are appending cells (allocation) and
    overwriting the atom of a cell ([set_atom]: SETFIELD 2, the update of
    a forced cofixpoint by the code [cont_cofix] of vmbytegen.ml). *)
Record cell : Type := mkCell {
  cell_atom : value;
  cell_args : list value }.

Definition store : Type := list cell.

(** [Field(v, i)] in the store [σ]: as [field], and the fields of the
    accumulator block of a cell ([accumulate | 2 | atom | args]). *)
Definition sfield (σ : store) (v : value) (i : nat) : option value :=
  match v with
  | Vref l =>
      match nth_error σ l with
      | Some c =>
          match i with
          | O => None
          | S O => Some (Vint (int_of_imm closure_info))
          | S (S i) => nth_error (cell_atom c :: cell_args c) i
          end
      | None => None
      end
  | _ => field v i
  end.

Lemma sfield_field σ v i x : field v i = Some x -> sfield σ v i = Some x.
Proof. by case: v. Qed.

(** The arguments of an accumulator: its fields from 3
    ([Wosize_val(accu) - 3] words, rocq_interp.c:1170, 1293). *)
Definition accu_args (σ : store) (v : value) : option (list value) :=
  match v with
  | Vref l => option_map cell_args (nth_error σ l)
  | Vclos _ _ (_ :: args) => Some args
  | _ => None
  end.

(** The words of a closure block: code pointer, info, fields from 2. *)
Definition closure_words (σ : store) (v : value)
    : option (codeptr * Z * list value) :=
  match v with
  | Vclos cp info fs => Some (cp, info, fs)
  | Vref l =>
      match nth_error σ l with
      | Some c => Some (Caccumulate, closure_info, cell_atom c :: cell_args c)
      | None => None
      end
  | _ => None
  end.

(** An atom of a cofixpoint ([ATOM_COFIX_TAG] or
    [ATOM_COFIXEVALUATED_TAG]). *)
Definition is_cofix_atom (a : value) : bool :=
  match tag_of a with
  | Some t => (t =? atom_cofix_tag) || (t =? atom_cofixevaluated_tag)
  | None => false
  end.

(** The accumulator block [cp | info | fs] that ACCUMULATE allocates.
    DEVIATION from the C code, which allocates the same kind of block in
    every case: the model must decide whether the new block is a cell of
    the store (it may be mutated later) or an immutable [Vclos]. It is a
    cell exactly when its atom (the first of [fs]) is a cofixpoint atom:
    the only accumulators that SETFIELD mutates are those. (A cell does
    not record [cp] and [info]: they are [accumulate] and 2 whenever
    ACCUMULATE runs on an accumulator.) *)
Definition alloc_accu (σ : store) (cp : codeptr) (info : Z) (fs : list value)
    : value * store :=
  match fs with
  | a :: args =>
      if is_cofix_atom a then (Vref (length σ), σ ++ [mkCell a args])
      else (Vclos cp info fs, σ)
  | [] => (Vclos cp info fs, σ)
  end.

(** ACCUMULATE that leaves the store unchanged builds an immutable
    accumulator. *)
Lemma alloc_accu_same (st : store) cp info fs v :
  alloc_accu st cp info fs = (v, st) -> v = Vclos cp info fs.
Proof.
rw /alloc_accu. case: fs => [|a args]; first by case.
case: is_cofix_atom; last by case.
case=> _ /(f_equal (@length _)). rw length_app /=. lia.
Qed.

(** Overwrites the atom of the cell [l]. *)
Definition set_atom (σ : store) (l : nat) (a : value) : option store :=
  match nth_error σ l with
  | Some c => Some (firstn l σ ++ mkCell a (cell_args c) :: skipn (S l) σ)
  | None => None
  end.

(** ** Stack items *)

(** The VM stack is an array of words. Besides values it holds return
    frames: [StoreRA(p)] is the code pointer [p] with its lowest bit set,
    so that the GC skips it (rocq_interp.c:257-262). A return frame, as
    pushed by PUSH_RETADDR (rocq_interp.c:511-519) or by APPLY1..APPLY4, is
    three words: return address, saved [env], saved [extra_args] as the
    immediate [Val_long(rocq_extra_args)]. We keep the word granularity
    because compiled code indexes through frames: e.g. the branches of a
    non-tail [match] are compiled at stack depth [sz + 3] (vmbytegen.ml:722).

    DEVIATION: the saved [extra_args] word of a frame is its own item
    [SExtra n], holding the natural number [n], instead of the immediate
    [Vint (int_of_nat n)]. It is control data of the machine, as the return
    address ([SRetAddr]). L2 idealises the stack, hence the count of
    pending arguments, as unbounded; the VM stores the count as a
    [Val_long] and reads it back with [Long_val] (rocq_interp.c:725),
    which agree only below [2^62]. That bound comes from the stack
    capacity, which is modelled on the L2–L3 side (Refine/Safe.v,
    [l2_extra]), where the item is related to the word [WInt n]. When
    MAKESWITCHBLOCK copies the item into a heap block it becomes the value
    [Vextra n] ([Machine.item_value]), not the immediate
    [Vint (int_of_nat n)] of C: the copy keeps the natural number, so
    that no bound is needed there, and [Vextra n] is related to the same
    word [WInt n] as [SExtra n] (Refine/Repr.v). As the return address
    [Vretaddr] of the same copy, it is never a value of a term (no L1
    value is related to it, Compile/Sim.v), and the instructions that
    inspect an immediate are stuck on it, where the C would read the word
    [Val_long(n)] as an integer: SWITCH, CHECK<OP>INT63 ([is_opaque]) and
    [is_tailrec_switch] (Machine.v). *)
Inductive stack_item : Type :=
| SVal (v : value)
| SRetAddr (cp : codeptr)
| SExtra (n : nat).

Definition stack : Type := list stack_item.

Definition frame (ra : codeptr) (env : value) (extra : nat) : stack :=
  [SRetAddr ra; SVal env; SExtra extra].
