(** * The abstract bytecode machine (layer L2)

    A small-step semantics of [rocq_interprete] (rocq/kernel/byterun/
    rocq_interp.c) on the abstract values of Values.v. The state mirrors the
    C registers (rocq_interp.c:58-66): [pc], [sp] (the stack, top first),
    [accu], [rocq_env] and [rocq_extra_args], and adds the store
    [st_store] of the cofixpoint accumulators (Values.v), the only blocks
    of the heap the VM mutates; every instruction but CLOSURECOFIX,
    ACCUMULATE (when it builds a cofixpoint accumulator) and SETFIELD
    leaves it unchanged. The argument
    [rocq_global_data] of [rocq_interprete] (rocq_interp.c:288), read-only
    for the opcodes we model, is a parameter [gd] of [exec], [step], [run],
    [step_rel] and [star]: slot [i] is [nth_error gd i]. The code is a list
    of words, as produced by [rocq_tcode_of_code] (rocq_fix_code.c:119-158)
    in switch mode: opcodes numbered as in Opcodes.v, operands inline,
    labels stored as offsets relative to the word holding them
    (vmemitcodes.ml:347-357).

    One step decodes the instruction at [pc] ([decode], which plays the role
    of [curr_instr = *pc++] and of the operand reads) and executes it
    ([exec]). The step is [None] when the C code would read outside the
    data it is given (stack underflow, a field of a non-block, a missing
    operand, an out-of-range switch index ...), i.e. on behaviours that
    well-formed compiled code never exhibits; and on every opcode outside
    this list of the opcodes it models:
    ACC0..ACC7, ACC, PUSH, PUSHACC1..PUSHACC7, PUSHACC, PUSHACCMANY, POP,
    ENVACC0..ENVACC3, ENVACC, PUSHENVACC0..PUSHENVACC3, PUSHENVACC,
    PUSHENVACCMANY, PUSH_RETADDR, APPLY, APPLY1..APPLY4, APPTERM,
    APPTERM1..APPTERM3, RETURN, RESTART, GRAB (with a signed operand: GRAB
    -1 for fixpoint bodies without a leading lambda), CLOSURE, MAKEBLOCK,
    MAKEBLOCK1..MAKEBLOCK4, SWITCH, PUSHFIELDS, GETFIELD0, GETFIELD1,
    GETFIELD, ENSURESTACKCAPACITY, CONST0..CONST3, CONSTINT,
    PUSHCONST0..PUSHCONST3, PUSHCONSTINT, GETGLOBAL, PUSHGETGLOBAL,
    ACCUMULATE, MAKESWITCHBLOCK, BRANCH, MAKEACCU, PROJ, STOP; for
    fixpoints, CLOSUREREC, GRABREC, OFFSETCLOSURE0, OFFSETCLOSURE1,
    OFFSETCLOSURE, PUSHOFFSETCLOSURE0, PUSHOFFSETCLOSURE1,
    PUSHOFFSETCLOSURE; for cofixpoints, CLOSURECOFIX and SETFIELD
    (on field 2 of a cofixpoint accumulator only); SUBSTINSTANCE, for
    universe instances (Values.v); and, for primitive
    integers, the 30 instructions [CHECK<OP>INT63] of the operations of
    [PrimOps.prim_op] ([Icheckint63] for the 20 binary operations with an
    immediate result, [Icheckint63g] for the 10 others, PrimInt.v).
    Immediates are [Vint i], [i : PrimInt63.int] (Values.v, PrimInt.v).
    Each instruction reads them as the C does: SWITCH ([Long_val]) and
    GRABREC ([Int_val] of the closure info) take the signed reading
    [imm_of_int]; CONST/CONSTINT build [Val_int(n)] from the [Z] operand
    of the code ([int_of_imm]: the code's operand becomes an [int] here);
    [is_tailrec_switch] compares words ([PrimInt63.eqb] with [Val_true]);
    [CHECK<OP>INT63] computes on the 63 bits ([prim_exec]). The saved
    [rocq_extra_args] of a return frame ([Val_long]/[Long_val] in C) is
    the stack item [SExtra], and [Vextra] once MAKESWITCHBLOCK copied it
    into a block (a deviation, see Values.v).
    Primitive integers (64-bit VM): an integer is an immediate [Vint i]
    (PrimInt.v). [CHECK<OP>INT63 n] (rocq_interp.c:1423-1750, with
    [CheckInt2], 224-236) computes [prim_exec op] when the accumulator and
    [sp[0]] are both immediates, popping [sp[0]]; otherwise it pushes the
    accumulator, loads the global data slot [n] (the constant of the
    operation) and continues as APPLY2 ([goto apply2], 551-566): the
    arguments are the old accumulator and [sp[0]], below them a return
    frame for the next instruction, [rocq_extra_args = 1].
    [Icheckint63g] is the same for an operation of arity [k + 1]
    ([CheckInt1], [CheckInt3]; [goto apply1], [apply3], 527-587;
    [rocq_extra_args = k]): on immediates it pops the [k] stack arguments
    and its result is [prim_value r], an immediate or, for a carry or a
    pair, a block of immediates of tag 1 or 2 ([AllocCarry],
    [AllocPair], rocq_interp.c:240-241; [Rocq_alloc_small], which L2's
    blocks, values without addresses, do not show).
    Deviation: the step is stuck when one of the two arguments is a
    [Vforeign] value. The C tests [Is_long] only, and a foreign OCaml
    value may be an immediate word, on which it would compute; the model
    cannot tell, so it makes the VM's assumption explicit: compiled code
    never passes a foreign value (an atom's payload, never a value of a
    term) to a primitive operation. The obligation is discharged by the
    compiler's simulation (Compile/Sim.v, [sim_prim], [sim_prim_accu]:
    the L1 values never denote a bare [Vforeign]). It is stuck for the
    same reason on a saved count [Vextra n] (the word [Val_long(n)] of a
    return frame that MAKESWITCHBLOCK copied into a block, Values.v),
    which no L1 value denotes either ([is_opaque]).
    Primitive arrays (PrimArray.v): [CHECKCAMLCALL1], [CHECKCAMLCALL2],
    [CHECKCAMLCALL2_1] and [CHECKCAMLCALL3_1] (rocq_interp.c:1990-2079)
    are [Icamlcall]. When one of the arguments the handler tests
    ([camlcall_ntested]) is a block of [Closure_tag] ([is_accu], the
    [Is_accu] of rocq_interp.c:222), the handler jumps to its label (the
    fallback code). Otherwise it calls the OCaml closure of the global data
    slot ([Vcamlprim op]) on [accu] and its [camlcall_nargs - 1] stack
    arguments, whose result ([arr_exec], the logical semantics of [Parray])
    goes to [accu]; the stack arguments are popped. A call that raises
    (out of memory, a signal) does not return to the interpreter: it is not
    a step. The [MAKEBLOCK1 0] of a non-constant array literal is
    [Imkparray] (see the code below).

    Cofixpoints, deviations from the C code:
    - ACCUMULATE decides by the tag of the atom whether the accumulator
      it allocates is a cell of the store ([Values.alloc_accu]);
    - the cells of CLOSURECOFIX are numbered in the order of the
      cofixpoints (the C code allocates the accumulator of the last one
      first); locations are abstract, so this is not observable;
    - PROJ on an evaluated cofixpoint ([goto do_proj], rocq_interp.c:1176-
      1181, a loop inside the handler) is a step that replaces [accu] by
      the memoised result and stays on the instruction.

    Not modelled, on purpose:
    - stack capacity ([CHECK_STACK], rocq_interp.c:103-109, the
      [check_stack] block, rocq_interp.c:611-643, and ENSURESTACKCAPACITY):
      the abstract stack is unbounded; the stack capacity is modelled
      separately (Machine/Capacity.v, Machine/StackCheck.v);
    - GC and pending signals/actions polled at [check_stack]: they do not
      change the abstract state (GC moves are handled in layer L3);
    - [Max_young_wosize] vs [caml_alloc_shr] allocation paths
      (e.g. rocq_interp.c:977-988): both build the same abstract block. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import Bool ZArith List Lia.
From VMC.Spec Require Import PrimOps.
From Corelib Require Import PrimInt63.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Values PrimInt PrimArray.
Import ListNotations.

Open Scope Z_scope.

Local Notation "'let*' x ':=' e1 'in' e2" :=
  (match e1 with Some x => e2 | None => None end)
  (at level 10, x pattern, e1 at level 100, e2 at level 200).

(** ** Code and state *)

(** The code: its words, and a ghost table [clit] of the positions of the
    [MAKEBLOCK1 0] instructions that build the handle of a non-constant
    array literal (Compile/Emit.v, [lit_table]).

    Deviation: the VM, the C and L3 see only the words. At a position of
    [clit], [MAKEBLOCK1 0] decodes as [Imkparray], which turns the block
    it builds (the handle, whose field is the block [[elements; default]]
    that the two preceding instructions built) into the OCaml array
    [Varray] (Values.v): from there on, the handle belongs to OCaml,
    which mutates its internals. The table is validated on the words by
    [lit_check] (Machine/StackCheck.v); elsewhere [MAKEBLOCK1 0] is
    [Imakeblock 1 0]. *)
Record code : Type := mkCode {
  cwords : list Z;
  clit : list Z }.
#[global] Coercion cwords : code >-> list.

(** A code without array literals. *)
Definition plain_code (ws : list Z) : code := mkCode ws [].

(** [p] is in the table of the literal handles. *)
Definition is_lit (c : code) (p : Z) : bool := existsb (Z.eqb p) (clit c).
Arguments is_lit : simpl never.

Record state : Type := mkState {
  st_pc : codeptr;
  st_sp : stack;
  st_accu : value;
  st_env : value;
  st_extra : nat;   (* rocq_extra_args *)
  st_store : store; (* the cofixpoint accumulators *)
}.

(** The result of a step: either the machine continues, or it executed
    STOP, which returns [accu] to the caller (rocq_interp.c:2034-2038);
    [Halt s] carries the state at the STOP instruction. *)
Inductive outcome : Type :=
| Continue (s : state)
| Halt (s : state).

(** ** Reading code and stack *)

Definition fetch (c : code) (p : Z) : option Z :=
  if p <? 0 then None else nth_error c (Z.to_nat p).

Definition opcode_of_word (w : Z) : option opcode :=
  if w <? 0 then None else opcode_of_number (Z.to_nat w).

(** A count operand (number of arguments, stack slots, free variables ...).
    The C code reads them as [int] and uses them as sizes or indices; a
    negative one would make it read or write outside the stack, so it makes
    the step undefined. *)
Definition fetch_count (c : code) (p : Z) : option nat :=
  let* w := fetch c p in if w <? 0 then None else Some (Z.to_nat w).

(** [sp[n]] used as a value. *)
Definition nth_val (sp : stack) (n : nat) : option value :=
  match nth_error sp n with Some (SVal v) => Some v | _ => None end.

(** Pops [n] values: [sp[0] .. sp[n-1]]. *)
Fixpoint pop_vals (n : nat) (sp : stack) : option (list value * stack) :=
  match n, sp with
  | O, _ => Some ([], sp)
  | S n, SVal v :: sp =>
      let* (vs, sp) := pop_vals n sp in Some (v :: vs, sp)
  | S _, _ => None
  end.
Arguments pop_vals : simpl nomatch.

(** [sp += n]. *)
Definition drop (n : nat) (sp : stack) : option stack :=
  if (n <=? length sp)%nat then Some (skipn n sp) else None.

(** The words [sp[k] .. sp[k+n-1]]. *)
Definition slice (sp : stack) (k n : nat) : option stack :=
  let l := firstn n (skipn k sp) in
  if (length l =? n)%nat then Some l else None.

(** Pops a return frame: [pc = LoadRA(sp[0]); rocq_env = sp[1];
    rocq_extra_args = Long_val(sp[2]); sp += 3] (rocq_interp.c:723-726, and
    the same sequence in GRAB and ACCUMULATE); the saved count is the item
    [SExtra x] (Values.v). *)
Definition pop_frame (sp : stack) : option (codeptr * value * nat * stack) :=
  match sp with
  | SRetAddr ra :: SVal e :: SExtra x :: sp => Some (ra, e, x, sp)
  | _ => None
  end.

Lemma opcode_of_word_number op : opcode_of_word (Z.of_nat (opcode_number op)) = Some op.
Proof.
rw /opcode_of_word. have -> : (Z.of_nat (opcode_number op) <? 0) = false by apply Z.ltb_ge; lia.
by rw Nat2Z.id opcode_of_number_number.
Qed.

Lemma opcode_of_word_number_inv w op : opcode_of_word w = Some op -> w = Z.of_nat (opcode_number op).
Proof. rw /opcode_of_word. case: Z.ltb_spec => // Hw /opcode_of_number_inv ->. lia. Qed.

Lemma opcode_of_word_nat k : opcode_of_word (Z.of_nat k) = opcode_of_number k.
Proof.
rw /opcode_of_word. have -> : (Z.of_nat k <? 0) = false by apply/Z.ltb_ge; lia.
by rw Nat2Z.id.
Qed.

Lemma nth_val_app_r l1 l2 n :
  (length l1 <= n)%nat -> nth_val (l1 ++ l2) n = nth_val l2 (n - length l1).
Proof. by move=> H; rw /nth_val nth_error_app2. Qed.

Lemma nth_val_app_add l1 l2 n : nth_val (l1 ++ l2) (length l1 + n) = nth_val l2 n.
Proof. rw nth_val_app_r; first lia. by have -> : (length l1 + n - length l1 = n)%nat by lia. Qed.

Lemma nth_val_map l stk n :
  (n < length l)%nat -> nth_val (map SVal l ++ stk) n = nth_error l n.
Proof.
move=> Hn; rw /nth_val nth_error_app1 ?length_map // nth_error_map.
by case: (nth_error l n).
Qed.

Lemma pop_vals_S n v sp :
  pop_vals (S n) (SVal v :: sp) =
  match pop_vals n sp with Some (vs, sp) => Some (v :: vs, sp) | None => None end.
Proof. reflexivity. Qed.

Lemma pop_vals_inv n sp vs sp' :
  pop_vals n sp = Some (vs, sp') -> sp = map SVal vs ++ sp' /\ length vs = n.
Proof.
elim: n sp vs sp' => [|n IH] sp vs sp'; first by case=> <- <-.
case: sp => [|[v|ra|xx] sp] //. rw pop_vals_S.
case E: (pop_vals n sp) => [[vs1 sp1]|] // [<- <-]. case: (IH _ _ _ E) => -> <-. done.
Qed.

Lemma pop_vals_map vs sp : pop_vals (length vs) (map SVal vs ++ sp) = Some (vs, sp).
Proof. by elim: vs => [|v vs IH] //=; rw pop_vals_S IH. Qed.

Lemma pop_vals_app vs1 vs2 sp :
  pop_vals (length vs1) (map SVal (vs1 ++ vs2) ++ sp) = Some (vs1, map SVal vs2 ++ sp).
Proof. by rw map_app -app_assoc pop_vals_map. Qed.

Lemma drop_inv n sp sp' : drop n sp = Some sp' -> sp' = skipn n sp /\ (n <= length sp)%nat.
Proof. rw /drop. case: Nat.leb_spec => // H [<-]. done. Qed.

Lemma slice_inv sp k n l :
  slice sp k n = Some l -> l = firstn n (skipn k sp) /\ length l = n.
Proof. rw /slice. case: Nat.eqb_spec => // ? [<-]. by split. Qed.

Lemma pop_frame_inv sp ra e x sp' :
  pop_frame sp = Some (ra, e, x, sp') ->
  sp = SRetAddr ra :: SVal e :: SExtra x :: sp'.
Proof.
by case: sp => [|[v|ra'|?] [|[e'|?|?] [|[?|?|x'] sp]]] //= [<- <- <- <-].
Qed.

(** The SWITCH index of a block tag: [Closure_tag] (accumulators) is mapped
    to 0 (rocq_interp.c:1051-1052). *)
Definition block_index (tag : Z) : Z := if tag =? closure_tag then 0 else tag.

(** [Code_val(v)], defined on closures only (a pointer into a block of
    mutually recursive closures included; the code of a cofixpoint
    accumulator is [accumulate]). *)
Definition code_val (v : value) : option codeptr :=
  match v with
  | Vclos cp _ _ => Some cp
  | Vinfix cps _ i => nth_error cps i
  | Vref _ => Some Caccumulate
  | _ => None
  end.

(** [v + ofs * sizeof(value)] for a pointer [v] to a closure: OFFSETCLOSURE
    and GRABREC move such pointers inside a block of mutually recursive
    closures by multiples of 3 words (one function); a zero offset leaves
    any closure pointer unchanged. Other offsets would not point to a
    function. *)
Definition offset_closure (v : value) (ofs : Z) : option value :=
  if ofs =? 0 then
    match v with Vclos _ _ _ | Vinfix _ _ _ => Some v | _ => None end
  else
    match v with
    | Vinfix cps env i =>
        let j := Z.of_nat i + ofs / 3 in
        if (ofs mod 3 =? 0) && (0 <=? j) && (j <? Z.of_nat (length cps))
        then Some (Vinfix cps env (Z.to_nat j)) else None
    | _ => None
    end.

Lemma offset_closure_0 v v' : offset_closure v 0 = Some v' -> v' = v.
Proof. rw /offset_closure /=. case: v => //= *; congruence. Qed.

(** The offset of OFFSETCLOSURE n, in words: [-3n]. *)
Definition closure_ofs (n : nat) : Z := - 3 * Z.of_nat n.
Arguments closure_ofs : simpl never.

(** An immediate ([Is_long]): what [CHECK<OP>INT63] tests. *)
Definition is_imm (v : value) : bool := if v is Vint _ then true else false.

(** A value on which [CHECK<OP>INT63] is stuck: a foreign value (see the
    header) or a saved count [Vextra n] (Values.v), both of which may be
    immediate words for the C. *)
Definition is_opaque (v : value) : bool :=
  match v with Vforeign _ | Vextra _ => true | _ => false end.

(** The integers of immediates, when all the values are immediates: the
    arguments of [CHECK<OP>INT63] after the check [CheckInt<n>()]. *)
Fixpoint imm_ints (vs : list value) : option (list int) :=
  match vs with
  | [] => Some []
  | Vint i :: vs => let* l := imm_ints vs in Some (i :: l)
  | _ :: _ => None
  end.
Arguments imm_ints : simpl nomatch.

Lemma imm_ints_vint i vs :
  imm_ints (Vint i :: vs) = match imm_ints vs with Some l => Some (i :: l) | None => None end.
Proof. by rw /imm_ints -/imm_ints. Qed.

Lemma imm_ints_opaque vs xs : imm_ints vs = Some xs -> existsb is_opaque vs = false.
Proof.
elim: vs xs => [|[i|||||||||||] vs IH] xs //. rw imm_ints_vint.
case E: (imm_ints vs) => [ys|] // _. exact: IH E.
Qed.

(** The value of the result of an operation: an immediate (an integer, or
    the constant constructor of a boolean or a comparison: [int_of_res]),
    or the block that the handler allocates, of tag [rocq_tag_C0 = 1],
    [rocq_tag_C1 = 2] ([AllocCarry]) or [rocq_tag_pair = 1] ([AllocPair])
    (rocq_interp.c:240-241, rocq_values.h:34-36). *)
Definition prim_value (r : prim_res) : value :=
  match r with
  | PRcarry (C0 i) => Vblock 1 [Vint i]
  | PRcarry (C1 i) => Vblock 2 [Vint i]
  | PRpair (i, j) => Vblock 1 [Vint i; Vint j]
  | r => Vint (int_of_res r)
  end.

(** [Is_accu(v)] of GRABREC (rocq_interp.c:222): a block of tag
    [Closure_tag] (an accumulator, as the comment there says, in the
    places where it is used). *)
Definition is_accu (v : value) : bool :=
  if tag_of v is Some t then t =? closure_tag else false.

Lemma proj_tag_of accu k :
  (is_accu accu = true \/ (is_accu accu = false /\ exists v, field accu k = Some v)) ->
  exists t, tag_of accu = Some t.
Proof.
case=> [|[_ [v Hv]]]; last exact: field_tag_of Hv.
rw /is_accu. case: tag_of => [t|] // _. by exists t.
Qed.

(** [Field(v, k) .. Field(v, k+n-1)]. *)
Fixpoint fields_from (v : value) (k n : nat) : option (list value) :=
  match n with
  | O => Some []
  | S n =>
      let* x := field v k in
      let* xs := fields_from v (S k) n in
      Some (x :: xs)
  end.

Lemma fields_from_last v k n vs :
  fields_from v k n = Some vs -> (0 < n)%nat -> exists u, field v (k + n - 1) = Some u.
Proof.
move=> + Hn. elim: n Hn k vs => [|n IH] Hn k vs; first lia.
rw /=. case Ef: field => [u|] //. case Er: fields_from => [us|] // _.
case: n IH Hn Er => [|n] IH Hn Er.
- exists u. by rw Nat.add_1_r Nat.sub_1_r.
- case: (IH ltac:(lia) _ _ Er) => u' Hu'. exists u'.
  by have -> : (k + S (S n) - 1 = S k + S n - 1)%nat by lia.
Qed.

(** The loop of PUSHACCMANY, from the stack [sp] after
    [sp[size - 1] = accu]: each of its [k] iterations writes the slot just
    below the ones already written, i.e. pushes the word [first] slots
    below it ([sp[i - 1] = sp[first + i]]). *)
Fixpoint pushaccmany_fill (first k : nat) (sp : stack) : option stack :=
  match k with
  | O => Some sp
  | S k =>
      let* sp' := pushaccmany_fill first k sp in
      let* it := nth_error sp' first in
      Some (it :: sp')
  end.

(** [first] is a slot of the stack the loop starts from, if it is a slot
    of the stack it ends with. *)
Lemma pushaccmany_fill_bound first k sp sp' :
  pushaccmany_fill first k sp = Some sp' -> nth_error sp' first <> None ->
  (first < length sp)%nat.
Proof.
elim: k sp' => [|k IH] sp' /=; first by case=> <- /nth_error_Some.
case E: pushaccmany_fill => [sp1|] //; case Ei: nth_error => [it|] // [<-] _.
by apply: (IH _ E); rw Ei.
Qed.

(** A stack word copied into a heap block (MAKESWITCHBLOCK). The saved
    count of a frame, the immediate [Val_long(n)] in C, becomes [Vextra n]
    (a deviation, see [Values.stack_item]). *)
Definition item_value (it : stack_item) : value :=
  match it with
  | SVal v => v
  | SRetAddr cp => Vretaddr cp
  | SExtra n => Vextra n
  end.

(** [Is_tailrec_switch(annot)], i.e. [Field(annot, 1) == Val_true]
    (rocq_values.h:31, OCaml's [Val_true] is [Val_int(1)]): a word
    comparison, false for every other value of the field; on immediates,
    the equality of their 63 bits. Stuck on a saved count [Vextra n],
    whose word [Val_long(n)] the C would compare as an immediate (an
    annotation is never one). *)
Definition tailrec_field (f : value) : option bool :=
  match f with
  | Vint n => Some (PrimInt63.eqb n 1%uint63)
  | Vextra _ => None
  | _ => Some false
  end.

Definition is_tailrec_switch (annot : value) : option bool :=
  let* f := field annot 1 in tailrec_field f.

(** The block saving the stack of a blocked match, built by MAKESWITCHBLOCK
    (rocq_interp.c:1279-1295) from the stack [sp] the handler starts with:
    the [sz] words on top of it in a tail-recursive switch, the [sz] words
    below the return frame pushed by PUSH_RETADDR otherwise. (The C code,
    which has pushed [accu] and [annot] first, reads [sp[i+2]] and
    [sp[i+5]].) For [sz = 0] it is the static [Atom(0)] and the annotation
    is not inspected. *)
Definition saved_stack (annot : value) (sp : stack) (sz : nat) : option value :=
  match sz with
  | O => Some (Vblock default_tag [])
  | S _ =>
      let* tail := is_tailrec_switch annot in
      let* ws := slice sp (if tail then 0 else 3)%nat sz in
      Some (Vblock default_tag (map item_value ws))
  end.

(** The accumulator built by MAKESWITCHBLOCK (rocq_interp.c:1296-1322): the
    zipper is a [vswitch] record (vmvalues.ml:196-202: [sw_type_code],
    [sw_code], [sw_annot], [sw_stk], [sw_env]); the C code stores the
    wrapper of [typlbl] in field 0 ([sp[0]]), that of [swlbl] in field 1
    ([accu]), the annotation in field 2 ([sp[2]]), the saved stack in field 3
    ([sp[1]]) and [rocq_env] in field 4. *)
Definition switch_accu (accu : value) (typlbl swlbl : Z) (annot saved env : value)
    : value :=
  let zipper := Vblock default_tag
                  [Vcode (Cpos typlbl); Vcode (Cpos swlbl); annot; saved; env] in
  accu_of (Vblock atom_switch_tag [accu; zipper]) [].

(** The levels of an instance block with no qualities (Values.v). *)
Definition inst_levels (v : value) : option (list value) :=
  match v with
  | Vblock t [Vblock tq []; Vblock tl ls] =>
      if (t =? default_tag) && (tq =? default_tag) && (tl =? default_tag)
      then Some ls else None
  | _ => None
  end.

(** [Level.var_index] (univ.ml) of the level [l], read on its [data]
    field: [Some (Some n)] for [Var n], [Some None] for another level
    ([Set], [Level g]); [None] where the model cannot tell. *)
Definition level_index (l : value) : option (option Z) :=
  match l with
  | Vblock _ [_; d] =>
      match d with
      | Vint _ => Some None
      | Vblock t fs =>
          if t =? var_level_tag then
            match fs with [Vint n] => Some (Some (imm_of_int n)) | _ => None end
          else Some None
      | _ => None
      end
  | _ => None
  end.

(** [UVars.subst_instance_level] (uVars.ml:228-231) by the levels [li]:
    the variable [Var n] becomes [li.(n)], any other level is kept; [None]
    where OCaml raises [Invalid_argument] (index out of bounds). *)
Definition subst_level (li : list value) (l : value) : option value :=
  match level_index l with
  | Some (Some n) => if 0 <=? n then nth_error li (Z.to_nat n) else None
  | Some None => Some l
  | None => None
  end.

(** The levels of [UVars.subst_instance_instance (_, li) (_, lu)]
    (uVars.ml:246-250). *)
Fixpoint subst_inst_levels (li lu : list value) : option (list value) :=
  match lu with
  | [] => Some []
  | l :: lu =>
      let* l' := subst_level li l in
      let* lr := subst_inst_levels li lu in
      Some (l' :: lr)
  end.

Lemma inst_levels_inv v ls : inst_levels v = Some ls -> v = inst_block ls.
Proof.
rw /inst_levels; case: v => // t [|q [|l [|//]]] //.
all: case: q => // tq [|//]; try case: l => //.
1: by [].
move=> tl ls'.
by case: Z.eqb_spec => // ->; case: Z.eqb_spec => // ->; case: Z.eqb_spec => //= -> [<-].
Qed.

Lemma inst_levels_block ls : inst_levels (inst_block ls) = Some ls.
Proof. by []. Qed.

(** The substituted levels come from the two instances. *)
Lemma subst_inst_levels_in li lu lr x :
  subst_inst_levels li lu = Some lr -> In x lr -> In x li \/ In x lu.
Proof.
elim: lu lr => [|l lu IH] lr /=; first by case=> <-.
case El: subst_level => [l'|] //; case Er: subst_inst_levels => [lr'|] // [<-] /= [<-|Hx].
- move: El; rw /subst_level; case: level_index => [[n|]|] //.
  + case: (0 <=? n) => // Ei. by left; exact: (nth_error_In li _ Ei).
  + by case=> <-; right; left.
- by case: (IH _ Er Hx) => H; [left|right; right].
Qed.

(** ** Decoding *)

(** Decoded instructions of the slice. Several opcodes decode to the same
    instruction when the C handlers have the same effect: ACC3 and [ACC 3]
    differ only in where the next instruction starts, which [decode]
    returns. Label operands are turned into absolute positions. *)
Inductive instr : Type :=
| Iacc (n : nat)                 (* ACC0..ACC7, ACC n *)
| Ipush                          (* PUSH *)
| Ipushacc (n : nat)             (* PUSHACC1..PUSHACC7, PUSHACC n *)
| Ipushaccmany (first size : nat)(* PUSHACCMANY first size *)
| Ipop (n : nat)                 (* POP n *)
| Ienvacc (n : nat)              (* ENVACC0..ENVACC3, ENVACC n *)
| Ipushenvacc (n : nat)          (* PUSHENVACC0..PUSHENVACC3, PUSHENVACC n *)
| Ipushenvaccmany (first size : nat) (* PUSHENVACCMANY first size *)
| Ipush_retaddr (ra : Z)         (* PUSH_RETADDR lbl *)
| Iapply (n : nat)               (* APPLY n *)
| Iapply_short (n : nat)         (* APPLY1..APPLY4 *)
| Iappterm (nargs slotsize : nat)(* APPTERM nargs slotsize,
                                    APPTERM1..APPTERM3 slotsize *)
| Ireturn (n : nat)              (* RETURN n *)
| Irestart                       (* RESTART *)
| Igrab (n : nat)                (* GRAB n, n >= 0 *)
| Igrabneg (n : nat)             (* GRAB -n, n > 0 (a fixpoint body without a
                                    leading lambda: GRAB -1) *)
| Iclosure (nvars : nat) (lbl : Z) (* CLOSURE nvars lbl *)
| Imakeblock (size : nat) (tag : Z)(* MAKEBLOCK size tag, MAKEBLOCK1..4 tag *)
| Iswitch (nconst nblock : Z)    (* SWITCH sizes; the jump table follows *)
| Ipushfields (n : nat)          (* PUSHFIELDS n *)
| Igetfield (n : nat)            (* GETFIELD0, GETFIELD1, GETFIELD n *)
| Iensurestackcapacity (size : Z)(* ENSURESTACKCAPACITY size *)
| Iconst (n : Z)                 (* CONST0..CONST3, CONSTINT n *)
| Ipushconst (n : Z)             (* PUSHCONST0..PUSHCONST3, PUSHCONSTINT n *)
| Igetglobal (n : nat)           (* GETGLOBAL n *)
| Ipushgetglobal (n : nat)       (* PUSHGETGLOBAL n *)
| Iaccumulate                    (* ACCUMULATE *)
| Imakeswitchblock (typlbl swlbl : Z) (annot sz : nat)
                                 (* MAKESWITCHBLOCK typlbl swlbl annot sz *)
| Ibranch (lbl : Z)              (* BRANCH lbl *)
| Imakeaccu (n : nat)            (* MAKEACCU n *)
| Iproj (n : nat)                (* PROJ n *)
| Iclosurerec (nvars start : nat) (typlbls lbls : list Z)
                                 (* CLOSUREREC nfuncs nvars start typlbls lbls *)
| Igrabrec (rec_pos : nat)       (* GRABREC rec_pos *)
| Ioffsetclosure (n : nat)       (* OFFSETCLOSURE0, OFFSETCLOSURE1, OFFSETCLOSURE n *)
| Ipushoffsetclosure (n : nat)   (* PUSHOFFSETCLOSURE0, PUSHOFFSETCLOSURE1,
                                    PUSHOFFSETCLOSURE n *)
| Iclosurecofix (nvars start : nat) (typlbls lbls : list Z)
                                 (* CLOSURECOFIX nfuncs nvars start typlbls lbls *)
| Isetfield (n : nat)            (* SETFIELD n *)
| Icheckint63 (op : prim_op) (n : nat)
                                 (* CHECK<OP>INT63 n, [op] one of the twenty
                                    of [prim_imm2]: [n] is the global data
                                    slot of the constant of the operation *)
| Icheckint63g (op : prim_op) (n : nat)
                                 (* CHECK<OP>INT63 n for the ten other
                                    operations (arity 1 or 3, or a carry or
                                    pair result) *)
| Isubstinstance (n : nat)       (* SUBSTINSTANCE n: [n] is the global data
                                    slot of the instance to substitute *)
| Icamlcall (k : camlcall) (lbl : Z) (n : nat)
                                 (* CHECKCAMLCALL* lbl n: [lbl] the fallback,
                                    [n] the global data slot of the OCaml
                                    closure *)
| Imkparray                      (* MAKEBLOCK1 0 at a position of [clit] *)
| Istop.                         (* STOP *)

(** GRAB with the signed operand [w] ([int required = *pc++]). *)
Definition grab_instr (w : Z) : instr :=
  if w <? 0 then Igrabneg (Z.to_nat (- w)) else Igrab (Z.to_nat w).

Lemma grab_instr_pos n : grab_instr (Z.of_nat (S n) - 1) = Igrab n.
Proof.
by rw /grab_instr; case: Z.ltb_spec => H; [lia|congr Igrab; lia].
Qed.

(** The [n] label operands at [p], each relative to the first one
    ([pc + pc[i]] with [pc] at the first operand, rocq_interp.c:856-870). *)
Fixpoint fetch_labels (c : code) (org : Z) (i n : nat) : option (list Z) :=
  match n with
  | O => Some []
  | S n =>
      let* ofs := fetch c (org + Z.of_nat i) in
      let* ls := fetch_labels c org (S i) n in
      Some ((org + ofs) :: ls)
  end.

(** [decode c pc] returns the instruction at [pc] and the value of the C
    variable [pc] once the handler has read its operands (for SWITCH: the
    start of the jump table; for APPLY, APPTERM, BRANCH: unused, since they
    jump). The static [accumulate] code holds ACCUMULATE alone; its "next
    pc" is never used, we return 0. *)
Definition decode (c : code) (pc : codeptr) : option (instr * Z) :=
  match pc with
  | Caccumulate => Some (Iaccumulate, 0)
  | Cpos p0 =>
    let* w := fetch c p0 in
    let* op := opcode_of_word w in
    let p := p0 + 1 in                                  (* rocq_interp.c:340 *)
    match op with
    | ACC0 => Some (Iacc 0, p)
    | ACC1 => Some (Iacc 1, p)
    | ACC2 => Some (Iacc 2, p)
    | ACC3 => Some (Iacc 3, p)
    | ACC4 => Some (Iacc 4, p)
    | ACC5 => Some (Iacc 5, p)
    | ACC6 => Some (Iacc 6, p)
    | ACC7 => Some (Iacc 7, p)
    | ACC => let* n := fetch_count c p in Some (Iacc n, p + 1)
    | PUSH => Some (Ipush, p)
    | PUSHACC1 => Some (Ipushacc 1, p)
    | PUSHACC2 => Some (Ipushacc 2, p)
    | PUSHACC3 => Some (Ipushacc 3, p)
    | PUSHACC4 => Some (Ipushacc 4, p)
    | PUSHACC5 => Some (Ipushacc 5, p)
    | PUSHACC6 => Some (Ipushacc 6, p)
    | PUSHACC7 => Some (Ipushacc 7, p)
    | PUSHACC => let* n := fetch_count c p in Some (Ipushacc n, p + 1)
    | PUSHACCMANY =>
        let* first := fetch_count c p in
        let* size := fetch_count c (p + 1) in
        Some (Ipushaccmany first size, p + 2)
    | POP => let* n := fetch_count c p in Some (Ipop n, p + 1)
    | ENVACC0 => Some (Ienvacc 0, p)
    | ENVACC1 => Some (Ienvacc 1, p)
    | ENVACC2 => Some (Ienvacc 2, p)
    | ENVACC3 => Some (Ienvacc 3, p)
    | ENVACC => let* n := fetch_count c p in Some (Ienvacc n, p + 1)
    | PUSHENVACC0 => Some (Ipushenvacc 0, p)
    | PUSHENVACC1 => Some (Ipushenvacc 1, p)
    | PUSHENVACC2 => Some (Ipushenvacc 2, p)
    | PUSHENVACC3 => Some (Ipushenvacc 3, p)
    | PUSHENVACC => let* n := fetch_count c p in Some (Ipushenvacc n, p + 1)
    | PUSHENVACCMANY =>
        let* first := fetch_count c p in
        let* size := fetch_count c (p + 1) in
        Some (Ipushenvaccmany first size, p + 2)
    | PUSH_RETADDR =>
        (* [StoreRA(pc + *pc)]: relative to the operand word *)
        let* ofs := fetch c p in Some (Ipush_retaddr (p + ofs), p + 1)
    | APPLY => let* n := fetch_count c p in Some (Iapply n, p + 1)
    | APPLY1 => Some (Iapply_short 1, p)
    | APPLY2 => Some (Iapply_short 2, p)
    | APPLY3 => Some (Iapply_short 3, p)
    | APPLY4 => Some (Iapply_short 4, p)
    | APPTERM =>
        let* nargs := fetch_count c p in
        let* slotsize := fetch_count c (p + 1) in
        Some (Iappterm nargs slotsize, p + 2)
    | APPTERM1 => let* sz := fetch_count c p in Some (Iappterm 1 sz, p + 1)
    | APPTERM2 => let* sz := fetch_count c p in Some (Iappterm 2 sz, p + 1)
    | APPTERM3 => let* sz := fetch_count c p in Some (Iappterm 3 sz, p + 1)
    | RETURN => let* n := fetch_count c p in Some (Ireturn n, p + 1)
    | RESTART => Some (Irestart, p)
    | GRAB =>
        (* [int required = *pc++]: a signed operand *)
        let* w := fetch c p in Some (grab_instr w, p + 1)
    | CLOSURE =>
        let* nvars := fetch_count c p in
        (* [Code_val(accu) = pc + *pc]: relative to the label word *)
        let* ofs := fetch c (p + 1) in
        Some (Iclosure nvars (p + 1 + ofs), p + 2)
    | MAKEBLOCK =>
        let* size := fetch_count c p in
        let* tag := fetch c (p + 1) in
        Some (Imakeblock size tag, p + 2)
    | MAKEBLOCK1 =>
        let* tag := fetch c p in
        if is_lit c p0 && (tag =? 0) then Some (Imkparray, p + 1)
        else Some (Imakeblock 1 tag, p + 1)
    | MAKEBLOCK2 => let* tag := fetch c p in Some (Imakeblock 2 tag, p + 1)
    | MAKEBLOCK3 => let* tag := fetch c p in Some (Imakeblock 3 tag, p + 1)
    | MAKEBLOCK4 => let* tag := fetch c p in Some (Imakeblock 4 tag, p + 1)
    | SWITCH =>
        (* [uint32_t sizes = *pc++]: the word read as unsigned 32 bits, with
           the number of constant cases in the high 24 bits and the number
           of block cases in the low 8 bits (vmemitcodes.ml:523-532,
           rocq_fix_code.c:136-141). *)
        let* w := fetch c p in
        let sizes := w mod 2 ^ 32 in
        Some (Iswitch (Z.shiftr sizes 8) (Z.land sizes 255), p + 1)
    | PUSHFIELDS => let* n := fetch_count c p in Some (Ipushfields n, p + 1)
    | GETFIELD0 => Some (Igetfield 0, p)
    | GETFIELD1 => Some (Igetfield 1, p)
    | GETFIELD => let* n := fetch_count c p in Some (Igetfield n, p + 1)
    | ENSURESTACKCAPACITY =>
        let* size := fetch c p in Some (Iensurestackcapacity size, p + 1)
    | CONST0 => Some (Iconst 0, p)
    | CONST1 => Some (Iconst 1, p)
    | CONST2 => Some (Iconst 2, p)
    | CONST3 => Some (Iconst 3, p)
    | CONSTINT => let* n := fetch c p in Some (Iconst n, p + 1)
    | PUSHCONST0 => Some (Ipushconst 0, p)
    | PUSHCONST1 => Some (Ipushconst 1, p)
    | PUSHCONST2 => Some (Ipushconst 2, p)
    | PUSHCONST3 => Some (Ipushconst 3, p)
    | PUSHCONSTINT => let* n := fetch c p in Some (Ipushconst n, p + 1)
    | GETGLOBAL => let* n := fetch_count c p in Some (Igetglobal n, p + 1)
    | PUSHGETGLOBAL => let* n := fetch_count c p in Some (Ipushgetglobal n, p + 1)
    | ACCUMULATE => Some (Iaccumulate, p)
    | MAKESWITCHBLOCK =>
        (* [typlbl = pc + *pc] relative to the first operand word, [swlbl]
           relative to the second; then the global-data slot of the
           annotation and the size of the saved stack
           (rocq_interp.c:1272-1277, vmemitcodes.ml:519-522) *)
        let* tofs := fetch c p in
        let* sofs := fetch c (p + 1) in
        let* annot := fetch_count c (p + 2) in
        let* sz := fetch_count c (p + 3) in
        Some (Imakeswitchblock (p + tofs) (p + 1 + sofs) annot sz, p + 4)
    | BRANCH =>
        (* [pc += *pc]: relative to the operand word *)
        let* ofs := fetch c p in Some (Ibranch (p + ofs), p + 1)
    | MAKEACCU =>
        (* [Field(rocq_atom_tbl, *pc)]: the operand is read, [pc] is not
           advanced (the handler returns) *)
        let* n := fetch_count c p in Some (Imakeaccu n, p)
    | PROJ =>
        (* [Field(accu, *pc)] or [int index = *pc++]: one operand *)
        let* n := fetch_count c p in Some (Iproj n, p + 1)
    | CLOSUREREC =>
        (* [nfuncs], [nvars], [start], then the [nfuncs] labels of the
           types relative to the first of them, then the [nfuncs] labels of
           the bodies relative to the first of them (rocq_interp.c:846-875,
           vmemitcodes.ml:492-498) *)
        let* nfuncs := fetch_count c p in
        let* nvars := fetch_count c (p + 1) in
        let* start := fetch_count c (p + 2) in
        let* typlbls := fetch_labels c (p + 3) 0 nfuncs in
        let* lbls := fetch_labels c (p + 3 + Z.of_nat nfuncs) 0 nfuncs in
        Some (Iclosurerec nvars start typlbls lbls, p + 3 + 2 * Z.of_nat nfuncs)
    | GRABREC => let* n := fetch_count c p in Some (Igrabrec n, p + 1)
    | OFFSETCLOSURE0 => Some (Ioffsetclosure 0, p)
    | OFFSETCLOSURE1 => Some (Ioffsetclosure 1, p)
    | OFFSETCLOSURE => let* n := fetch_count c p in Some (Ioffsetclosure n, p + 1)
    | PUSHOFFSETCLOSURE0 => Some (Ipushoffsetclosure 0, p)
    | PUSHOFFSETCLOSURE1 => Some (Ipushoffsetclosure 1, p)
    | PUSHOFFSETCLOSURE => let* n := fetch_count c p in Some (Ipushoffsetclosure n, p + 1)
    | CLOSURECOFIX =>
        (* the operands of CLOSUREREC (rocq_interp.c:916-972,
           vmemitcodes.ml:499-505) *)
        let* nfuncs := fetch_count c p in
        let* nvars := fetch_count c (p + 1) in
        let* start := fetch_count c (p + 2) in
        let* typlbls := fetch_labels c (p + 3) 0 nfuncs in
        let* lbls := fetch_labels c (p + 3 + Z.of_nat nfuncs) 0 nfuncs in
        Some (Iclosurecofix nvars start typlbls lbls, p + 3 + 2 * Z.of_nat nfuncs)
    | SETFIELD => let* n := fetch_count c p in Some (Isetfield n, p + 1)
    | SUBSTINSTANCE =>
        (* [Field(rocq_global_data, *pc++)] (rocq_interp.c:1404-1412) *)
        let* n := fetch_count c p in Some (Isubstinstance n, p + 1)
    | STOP => Some (Istop, p)
    (* CHECKCAMLCALL*: the label relative to its own word ([pc += *pc]),
       then the global data slot of the OCaml closure
       ([Field(rocq_global_data, *pc)] after [pc++]); the call continues
       after the slot *)
    | CHECKCAMLCALL1 =>
        let* ofs := fetch c p in let* n := fetch_count c (p + 1) in
        Some (Icamlcall CC1 (p + ofs) n, p + 2)
    | CHECKCAMLCALL2 =>
        let* ofs := fetch c p in let* n := fetch_count c (p + 1) in
        Some (Icamlcall CC2 (p + ofs) n, p + 2)
    | CHECKCAMLCALL2_1 =>
        let* ofs := fetch c p in let* n := fetch_count c (p + 1) in
        Some (Icamlcall CC2_1 (p + ofs) n, p + 2)
    | CHECKCAMLCALL3_1 =>
        let* ofs := fetch c p in let* n := fetch_count c (p + 1) in
        Some (Icamlcall CC3_1 (p + ofs) n, p + 2)
    | o =>
      (* CHECK<OP>INT63 n (vmemitcodes.ml:544-546) *)
      match prim_op_of_opcode o with
      | Some pop => let* n := fetch_count c p in Some (Icheckint63 pop n, p + 1)
      | None =>
        match prim_op_of_opcode_g o with
        | Some pop => let* n := fetch_count c p in Some (Icheckint63g pop n, p + 1)
        | None => None
        end
      end
    end
  end.

(** ** Execution *)

(** [exec c gd i p s]: execute [i] in state [s], with global data [gd],
    where [p] is the C [pc] after the operands of [i] have been read. *)
Definition exec (c : code) (gd : list value) (i : instr) (p : Z) (s : state)
    : option outcome :=
  let '(mkState _ sp accu env extra σ) := s in
  match i with
  | Iacc n =>
      (* ACC0..ACC7 (rocq_interp.c:345-376), ACC (415-419):
         [accu = sp[n]] *)
      let* v := nth_val sp n in
      Some (Continue (mkState (Cpos p) sp v env extra σ))
  | Ipush =>
      (* PUSH (rocq_interp.c:377-380): [*--sp = accu] *)
      Some (Continue (mkState (Cpos p) (SVal accu :: sp) accu env extra σ))
  | Ipushacc n =>
      (* PUSHACC1..PUSHACC7 (rocq_interp.c:381-408), PUSHACC falling
         through to ACC (409-419): [*--sp = accu; accu = sp[n]] *)
      let sp := SVal accu :: sp in
      let* v := nth_val sp n in
      Some (Continue (mkState (Cpos p) sp v env extra σ))
  | Ipushaccmany first size =>
      (* PUSHACCMANY (rocq_interp.c:421-431, with the upstream fix
         rocq-prover/rocq PR #22931, see c/DISCREPANCIES.md): [sp -= size;
         sp[size - 1] = accu;] then [sp[i - 1] = sp[first + i]] for
         [i = size - 1] down to [1] ([pushaccmany_fill]), and
         [accu = sp[first]]: the effect of [size] times [PUSH; ACC first].
         [size = 0] writes [sp[-1]], which makes the step undefined. *)
      if (1 <=? size)%nat then
        let* sp' := pushaccmany_fill first (size - 1) (SVal accu :: sp) in
        let* v := nth_val sp' first in
        Some (Continue (mkState (Cpos p) sp' v env extra σ))
      else None
  | Ipop n =>
      (* POP (rocq_interp.c:433-437): [sp += n] *)
      let* sp := drop n sp in
      Some (Continue (mkState (Cpos p) sp accu env extra σ))
  | Ienvacc n =>
      (* ENVACC0..ENVACC3 (rocq_interp.c:440-459), ENVACC (489-494):
         [accu = Field(rocq_env, 2 + n)] *)
      let* v := field env (2 + n) in
      Some (Continue (mkState (Cpos p) sp v env extra σ))
  | Ipushenvacc n =>
      (* PUSHENVACC0..PUSHENVACC3 (rocq_interp.c:460-483), PUSHENVACC
         falling through to ENVACC (484-494): [*--sp = accu] then ENVACC *)
      let* v := field env (2 + n) in
      Some (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra σ))
  | Ipushenvaccmany first size =>
      (* PUSHENVACCMANY (rocq_interp.c:496-507): [first += 2; sp -= size;
         sp[i - 1] = Field(rocq_env, first + i)] for [i = 1 .. size - 1],
         [sp[size - 1] = accu; accu = Field(rocq_env, first)], i.e. [size]
         times [PUSH; ENVACC] (vmemitcodes.ml:578-583). [size = 0] writes
         [sp[-1]]. *)
      if (1 <=? size)%nat then
        let* v := field env (first + 2) in
        let* vs := fields_from env (first + 3) (size - 1) in
        Some (Continue (mkState (Cpos p) (map SVal vs ++ SVal accu :: sp) v env extra σ))
      else None
  | Ipush_retaddr ra =>
      (* PUSH_RETADDR (rocq_interp.c:511-519) *)
      Some (Continue (mkState (Cpos p) (frame (Cpos ra) env extra ++ sp)
                        accu env 0 σ))
  | Iapply n =>
      (* APPLY (rocq_interp.c:521-527) then check_stack (611-643, no
         abstract effect). The return frame was pushed by an earlier
         PUSH_RETADDR. [n = 0] would set [rocq_extra_args] to -1. *)
      if n is S n' then
        let* cp := code_val accu in
        Some (Continue (mkState cp sp accu accu n' σ))
      else None
  | Iapply_short n =>
      (* APPLY1..APPLY4 (rocq_interp.c:528-608): slide the [n] arguments
         down by 3 and store a return frame for [pc] below them. *)
      let* (args, sp) := pop_vals n sp in
      let* cp := code_val accu in
      Some (Continue (mkState cp (map SVal args ++ frame (Cpos p) env extra ++ sp)
                        accu accu (n - 1) σ))
  | Iappterm nargs slotsize =>
      (* APPTERM (rocq_interp.c:655-670), APPTERM1..APPTERM3 (671-705):
         slide the [nargs] arguments on top of the stack to the top of the
         [slotsize] words of the current frame, discard the rest, jump to
         [accu]; then check_stack (no abstract effect). For
         [slotsize < nargs] the C loop overwrites words it has yet to read
         (the compiler always emits [slotsize >= nargs]); [nargs = 0] would
         decrement [rocq_extra_args]. *)
      match nargs with
      | O => None
      | S n =>
          if (nargs <=? slotsize)%nat then
            let* (args, sp) := pop_vals nargs sp in
            let* sp := drop (slotsize - nargs) sp in
            let* cp := code_val accu in
            Some (Continue (mkState cp (map SVal args ++ sp) accu accu (extra + n) σ))
          else None
      end
  | Ireturn n =>
      (* RETURN (rocq_interp.c:707-729) *)
      let* sp := drop n sp in
      match extra with
      | S extra =>
          (* over-application: the result [accu] is applied to the
             remaining arguments, which are on top of the stack *)
          let* cp := code_val accu in
          Some (Continue (mkState cp sp accu accu extra σ))
      | O =>
          let* (ra, e, x, sp) := pop_frame sp in
          Some (Continue (mkState ra sp accu e x σ))
      end
  | Irestart =>
      (* RESTART (rocq_interp.c:731-741): [rocq_env] is a closure built by
         GRAB, [code | info | env | arg1 .. argn]; push the arguments back
         and restore the environment. *)
      match env with
      | Vclos _ _ (e :: args) =>
          Some (Continue (mkState (Cpos p) (map SVal args ++ sp) accu e
                            (extra + length args) σ))
      | _ => None
      end
  | Igrab n =>
      (* GRAB (rocq_interp.c:743-764) *)
      if (n <=? extra)%nat then
        Some (Continue (mkState (Cpos p) sp accu env (extra - n) σ))
      else
        (* too few arguments: return the closure
           [pc - 3 | 2 | env | arg1 .. arg(1+extra)], whose code is the
           RESTART preceding this GRAB (vmbytegen.ml:432-434) *)
        let* (args, sp) := pop_vals (S extra) sp in
        let* (ra, e, x, sp) := pop_frame sp in
        Some (Continue (mkState ra sp
                          (Vclos (Cpos (p - 3)) closure_info (env :: args)) e x σ))
  | Igrabneg n =>
      (* GRAB with a negative operand [-n]: [rocq_extra_args >= required]
         always holds and [rocq_extra_args -= required] adds [n]. Rocq
         emits [GRAB -1] for a fixpoint body without a leading lambda
         ([add_grabrec] with arity 0): the arguments all become extra
         arguments, applied to the value of the body by its RETURN 0. *)
      Some (Continue (mkState (Cpos p) sp accu env (extra + n) σ))
  | Iclosure nvars lbl =>
      (* CLOSURE (rocq_interp.c:828-844): the free variables are [accu] and
         the [nvars - 1] words on top of the stack. *)
      let sp := if nvars is O then sp else SVal accu :: sp in
      let* (fvs, sp) := pop_vals nvars sp in
      Some (Continue (mkState (Cpos p) sp (Vclos (Cpos lbl) closure_info fvs)
                        env extra σ))
  | Imakeblock size tag =>
      (* MAKEBLOCK (rocq_interp.c:971-991), MAKEBLOCK1..4 (993-1042):
         field 0 is [accu], the others are popped. A size of 0 gives the
         static [Atom(tag)]. Tags above [max_block_tag] are never emitted
         and would not denote an ordinary block. *)
      if (0 <=? tag) && (tag <=? max_block_tag) then
        match size with
        | O => Some (Continue (mkState (Cpos p) sp (Vblock tag []) env extra σ))
        | S k =>
            let* (fs, sp) := pop_vals k sp in
            Some (Continue (mkState (Cpos p) sp (Vblock tag (accu :: fs)) env extra σ))
        end
      else None
  | Iswitch nconst nblock =>
      (* SWITCH (rocq_interp.c:1047-1063); [p] is the start of the jump
         table, [nconst] offsets for the constant constructors then
         [nblock] offsets for the block tags, each relative to [p]. A block
         of tag [Closure_tag] (an accumulator) uses block entry 0
         (vmbytegen.ml:786-787). The C code does not check the bounds. An
         immediate is read signed: [Long_val(accu)] (rocq_interp.c:1107). *)
      let* idx :=
        match accu with
        | Vint i =>
            let n := imm_of_int i in
            if (0 <=? n) && (n <? nconst) then Some n else None
        | Vblock tag _ =>
            if (0 <=? block_index tag) && (block_index tag <? nblock)
            then Some (nconst + block_index tag) else None
        | Vclos _ _ _ | Vref _ => if 0 <? nblock then Some nconst else None
        | Vcode _ =>
            (* a block of tag [Abstract_tag]: never matched by compiled
               code, but the C code would use block entry 251 *)
            if abstract_tag <? nblock then Some (nconst + abstract_tag) else None
        | Vretaddr _ | Vforeign _ => None
        | Vextra _ =>
            (* a saved count [Val_long(n)]: the C would read it as an
               immediate; never matched by compiled code *)
            None
        | Vinfix _ _ _ | Vcodes _ =>
            (* blocks of mutually recursive closures and type vectors are
               never matched by compiled code; not modelled (the C code
               would use block entry 0, [Infix_tag] or [Abstract_tag]) *)
            None
        | Varray _ _ | Vcamlprim _ =>
            (* an array handle and an OCaml closure are never matched by
               compiled code; not modelled (Values.v) *)
            None
        end in
      let* ofs := fetch c (p + idx) in
      Some (Continue (mkState (Cpos (p + ofs)) sp accu env extra σ))
  | Ipushfields n =>
      (* PUSHFIELDS (rocq_interp.c:1065-1072): [sp -= n;
         sp[i] = Field(accu, i)] for [i = 0 .. n - 1] *)
      let* vs := fields_from accu 0 n in
      Some (Continue (mkState (Cpos p) (map SVal vs ++ sp) accu env extra σ))
  | Igetfield n =>
      (* GETFIELD0, GETFIELD1, GETFIELD (rocq_interp.c:1074-1091):
         [accu = Field(accu, n)]; the fields of a cofixpoint accumulator
         are read in the store (the code [cont_cofix] reads its atom) *)
      let* v := sfield σ accu n in
      Some (Continue (mkState (Cpos p) sp v env extra σ))
  | Iensurestackcapacity _ =>
      (* ENSURESTACKCAPACITY (rocq_interp.c:645-653): [CHECK_STACK(size)],
         no abstract effect *)
      Some (Continue (mkState (Cpos p) sp accu env extra σ))
  | Iconst n =>
      (* CONST0..CONST3 (rocq_interp.c:1159-1170), CONSTINT (1194-1200):
         [accu = Val_int(n)], the [Z] operand made an immediate *)
      Some (Continue (mkState (Cpos p) sp (Vint (int_of_imm n)) env extra σ))
  | Ipushconst n =>
      (* PUSHCONST0..PUSHCONST3 (rocq_interp.c:1172-1187), PUSHCONSTINT
         falling through to CONSTINT (1189-1200) *)
      Some (Continue (mkState (Cpos p) (SVal accu :: sp) (Vint (int_of_imm n)) env extra σ))
  | Igetglobal n =>
      (* GETGLOBAL (rocq_interp.c:961-967):
         [accu = Field(rocq_global_data, *pc)]; a slot outside the global
         data (or a negative operand) is an out-of-bounds read *)
      let* v := nth_error gd n in
      Some (Continue (mkState (Cpos p) sp v env extra σ))
  | Ipushgetglobal n =>
      (* PUSHGETGLOBAL (rocq_interp.c:956-960), falling through to
         GETGLOBAL: [*--sp = accu] then GETGLOBAL *)
      let* v := nth_error gd n in
      Some (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra σ))
  | Iaccumulate =>
      (* ACCUMULATE (rocq_interp.c:1203-1225): [rocq_env] is the
         accumulator being applied; copy all its words (code pointer, info,
         atom, previous arguments) and append the [1 + extra] arguments on
         the stack, then return. *)
      (* A cofixpoint accumulator is read in the store, and the new
         accumulator of a cofixpoint atom is a new cell ([alloc_accu]). *)
      let* (cp, info, fs) := closure_words σ env in
      let* (args, sp) := pop_vals (S extra) sp in
      let* (ra, e, x, sp) := pop_frame sp in
      let (v, σ') := alloc_accu σ cp info (fs ++ args) in
      Some (Continue (mkState ra sp v e x σ'))
  | Imakeswitchblock typlbl swlbl annot sz =>
      (* MAKESWITCHBLOCK (rocq_interp.c:1227-1326) on an accumulator [accu]
         blocked on a match: [atom = Field(accu, 2)].
         - [ATOM_COFIX_TAG] (1280-1303), forcing a cofixpoint: call the
           closure [Field(atom, 0)] of its body on the accumulator itself
           followed by its arguments, with the code [swlbl] of the match
           as return address (the frame takes the place of the saved
           accumulator and of two more words);
         - [ATOM_COFIXEVALUATED_TAG] (1304-1312): [accu] becomes the
           memoised result [Field(atom, 1)] and the match is retried at
           [swlbl];
         - the [default] case (1313-1372) reads
           [Field(rocq_global_data, annot)], saves the stack and returns
           the accumulator [switch_accu]; its pushes and pops balance, so
           the stack is unchanged. *)
      let* atom := sfield σ accu 2 in
      let* t := tag_of atom in
      if t =? atom_cofix_tag then
        let* f := field atom 0 in
        let* cp := code_val f in
        let* args := accu_args σ accu in
        Some (Continue (mkState cp
                          (SVal accu :: map SVal args ++ frame (Cpos swlbl) env extra ++ sp)
                          accu f (length args) σ))
      else if t =? atom_cofixevaluated_tag then
        let* r := field atom 1 in
        Some (Continue (mkState (Cpos swlbl) sp r env extra σ))
      else
        let* a := nth_error gd annot in
        let* saved := saved_stack a sp sz in
        Some (Continue (mkState (Cpos p) sp (switch_accu accu typlbl swlbl a saved env)
                          env extra σ))
  | Ibranch lbl =>
      (* BRANCH (rocq_interp.c:1365-1371) *)
      Some (Continue (mkState (Cpos lbl) sp accu env extra σ))
  | Imakeaccu n =>
      (* MAKEACCU (rocq_interp.c:1380-1402): the accumulator
         [accumulate | 2 | Field(rocq_atom_tbl, n) | arg1 .. arg(1+extra)]
         of the atom [n] of the atom table, i.e. the variable of level [n]
         ([rel_atom n]: vm.ml always passes [get_atom_rel ()]), applied to
         the [1 + extra] arguments on the stack; then return. The code
         [MAKEACCU n] is built by [rocq_makeaccu] (rocq_fix_code.c:68-77)
         for [relaccu_code n] (vmvalues.ml:545-556), the code pointers of
         the functions of a fixpoint whose bodies the conversion compares
         ([mk_fix_body], vmvalues.ml:558-569). A negative operand would
         read outside the table. *)
      let* (args, sp) := pop_vals (S extra) sp in
      let* (ra, e, x, sp) := pop_frame sp in
      Some (Continue (mkState ra sp (accu_of (rel_atom n) args) e x σ))
  | Iproj n =>
      (* PROJ n (rocq_interp.c:1151-1205), the projection of index [n] of
         a primitive record (vmbytegen.ml: [Kproj (Projection.Repr.arg p)]).
         On an accumulator ([Is_accu], a block of tag [Closure_tag]) with
         atom [Field(accu, 2)]:
         - [ATOM_COFIX_TAG] (1158-1175): as MAKESWITCHBLOCK, with this
           PROJ instruction ([pc - 1] in C, [p - 2] here) as return
           address;
         - [ATOM_COFIXEVALUATED_TAG] (1176-1181): [accu] becomes the
           memoised result and the instruction is retried ([goto do_proj]:
           here a step that stays on the instruction);
         - otherwise the result is the accumulator of the atom
           [proj_atom n accu] ([ATOM_PROJ_TAG | Val_int(n) | accu],
           vmvalues.ml's [Zproj]), with no argument: the [default] case
           (1183-1196), whose push and pop of [accu] balance.
         On any other value, [accu = Field(accu, n)] (1198-1201). *)
      if is_accu accu then
        let* atom := sfield σ accu 2 in
        let* t := tag_of atom in
        if t =? atom_cofix_tag then
          let* f := field atom 0 in
          let* cp := code_val f in
          let* args := accu_args σ accu in
          Some (Continue (mkState cp
                            (SVal accu :: map SVal args ++ frame (Cpos (p - 2)) env extra ++ sp)
                            accu f (length args) σ))
        else if t =? atom_cofixevaluated_tag then
          let* r := field atom 1 in
          Some (Continue (mkState (Cpos (p - 2)) sp r env extra σ))
        else Some (Continue (mkState (Cpos p) sp (accu_of (proj_atom n accu) []) env extra σ))
      else
        let* v := field accu n in
        Some (Continue (mkState (Cpos p) sp v env extra σ))
  | Iclosurerec nvars start typlbls lbls =>
      (* CLOSUREREC (rocq_interp.c:846-875): the free variables are [accu]
         and the [nvars - 1] words on top of the stack; the type vector
         ([Abstract_tag] block of the type codes) is the last field of the
         block; [accu] points to the function [start]. The C code builds the
         [Infix_tag] headers for [i] from 1 to [nfuncs - 1] and offsets
         [accu] by [3 * start] words: [start] must be a function of the
         block. *)
      if (start <? length lbls)%nat then
        let sp := if nvars is O then sp else SVal accu :: sp in
        let* (fvs, sp) := pop_vals nvars sp in
        Some (Continue (mkState (Cpos p) sp
                          (Vinfix (map Cpos lbls) (fvs ++ [Vcodes (map Cpos typlbls)]) start)
                          env extra σ))
      else None
  | Igrabrec rec_pos =>
      (* GRABREC (rocq_interp.c:766-826, with the large-block allocation of
         rocq-prover/rocq PR #22793 for the accumulator, which has no
         abstract effect) *)
      if (rec_pos <=? extra)%nat then
        let* v := nth_val sp rec_pos in
        if is_accu v then
          (* the recursive argument is an accumulator: the closure of the
             function applied to the [rec_pos] first arguments, whose code
             is the next RESTART, the fixpoint atom [[recarg | closure]] and
             the accumulator of the remaining arguments; then return *)
          let* (args, sp) := pop_vals rec_pos sp in
          let* (_, sp) := pop_vals 1 sp in
          let* (rest, sp) := pop_vals (extra - rec_pos) sp in
          let* (ra, e, x, sp) := pop_frame sp in
          let fixapp := Vclos (Cpos p) closure_info (env :: args) in
          Some (Continue (mkState ra sp
                            (accu_of (Vblock atom_fix_tag [v; fixapp]) rest) e x σ))
        else
          (* skip the next RESTART and point [rocq_env] to the last
             function of the block, whose environment holds the free
             variables: [rocq_env += Int_val(Field(rocq_env, 1)) - 2]
             (rocq_interp.c:777), the signed reading of the info word *)
          let* info := field env 1 in
          match info with
          | Vint ofs =>
              let* env' := offset_closure env (imm_of_int ofs - 2) in
              Some (Continue (mkState (Cpos (p + 1)) sp accu env' extra σ))
          | _ => None
          end
      else
        (* partial application: the closure
           [pc - 3 | 2 | env | arg1 .. arg(1+extra)], whose code is the
           RESTART preceding the GRABREC (vmbytegen.ml, [add_grabrec]) *)
        let* (args, sp) := pop_vals (S extra) sp in
        let* (ra, e, x, sp) := pop_frame sp in
        Some (Continue (mkState ra sp (Vclos (Cpos (p - 3)) closure_info (env :: args)) e x σ))
  | Ioffsetclosure n =>
      (* OFFSETCLOSURE0/1, OFFSETCLOSURE (rocq_interp.c:930-952):
         [accu = rocq_env - 3n words] *)
      let* v := offset_closure env (closure_ofs n) in
      Some (Continue (mkState (Cpos p) sp v env extra σ))
  | Ipushoffsetclosure n =>
      (* PUSHOFFSETCLOSURE0/1, PUSHOFFSETCLOSURE, falling through to
         OFFSETCLOSURE *)
      let* v := offset_closure env (closure_ofs n) in
      Some (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra σ))
  | Iclosurecofix nvars start typlbls lbls =>
      (* CLOSURECOFIX (rocq_interp.c:916-972): the free variables are [accu]
         and the [nvars - 1] words on top of the stack. One accumulator is
         allocated for each cofixpoint (a cell, with a dummy atom), then
         one closure [fcofix_i] for each body, whose environment is the
         accumulators of the block, the free variables and the type
         vector (vmbytegen.ml:66-98), and the atom of the cell [i] is set
         to [[Cfx_t | fcofix_i]]; [accu] is the accumulator [start]. The
         model allocates the cells with their final atoms. *)
      if (start <? length lbls)%nat then
        let sp := if nvars is O then sp else SVal accu :: sp in
        let* (fvs, sp) := pop_vals nvars sp in
        let l0 := length σ in
        let cenv := map Vref (seq l0 (length lbls)) ++ fvs ++ [Vcodes (map Cpos typlbls)] in
        let cells :=
          map (fun lbl => mkCell (Vblock atom_cofix_tag
                                    [Vclos (Cpos lbl) closure_info cenv]) []) lbls in
        Some (Continue (mkState (Cpos p) sp (Vref (l0 + start)) env extra (σ ++ cells)))
      else None
  | Isetfield n =>
      (* SETFIELD (rocq_interp.c:1143-1148):
         [caml_modify(&Field(accu, n), *sp); sp++]. Modelled only where
         compiled code uses it ([cont_cofix], vmbytegen.ml:445-459): on
         the atom, field 2, of a cofixpoint accumulator. *)
      match accu, n, sp with
      | Vref l, 2%nat, SVal a :: sp =>
          let* σ' := set_atom σ l a in
          Some (Continue (mkState (Cpos p) sp accu env extra σ'))
      | _, _, _ => None
      end
  | Icheckint63 op n =>
      (* CHECK<OP>INT63 n (rocq_interp.c:1423-1750): [CheckInt2()] *)
      match sp with
      | SVal y :: sp' =>
        match accu, y with
        | Vint a, Vint b =>
            (* [pc++], then the operation on the two immediates, [sp++] *)
            Some (Continue (mkState (Cpos p) sp' (Vint (prim_exec op a b)) env extra σ))
        | Vforeign _, _ | _, Vforeign _ | Vextra _, _ | _, Vextra _ =>
            (* a foreign value: may be an immediate word for the C (see the
               header); a saved count [Vextra n]: the immediate [Val_long(n)]
               for the C (Values.v); never an argument of compiled code *)
            None
        | _, _ =>
            (* [*--sp = accu; accu = Field(rocq_global_data, *pc++);
               goto apply2] *)
            let* g := nth_error gd n in
            let* cp := code_val g in
            Some (Continue (mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp')
                              g g 1 σ))
        end
      | _ => None
      end
  | Icheckint63g op n =>
      (* CHECK<OP>INT63 n (rocq_interp.c:1432-1765) of an operation of
         arity [k + 1]: [CheckInt1()], [CheckInt2()] or [CheckInt3()]
         (rocq_interp.c:233-236) on [accu] and [sp[0] .. sp[k-1]] *)
      let k := (prim_arity op - 1)%nat in
      let* (ys, sp') := pop_vals k sp in
      match imm_ints (accu :: ys) with
      | Some xs =>
          (* [pc++], the operation, which pops its [k] stack arguments;
             a carry or a pair is a block the handler allocates *)
          let* r := prim_op_eval op xs in
          Some (Continue (mkState (Cpos p) sp' (prim_value r) env extra σ))
      | None =>
          if existsb is_opaque (accu :: ys) then
            (* as for [Icheckint63]: stuck on a foreign value or a saved
               count *)
            None
          else
            (* [*--sp = accu; accu = Field(rocq_global_data, *pc++);
               goto apply<k+1>] (rocq_interp.c:530-587): [rocq_extra_args
               = k] *)
            let* g := nth_error gd n in
            let* cp := code_val g in
            Some (Continue (mkState cp (SVal accu :: map SVal ys ++ frame (Cpos p) env extra ++ sp')
                              g g k σ))
      end
  | Isubstinstance n =>
      (* SUBSTINSTANCE (rocq_interp.c:1404-1412): [accu =
         rocq_subst_instance(accu, Field(rocq_global_data, *pc++))], the
         OCaml [UVars.subst_instance_instance accu gd[n]]; the saved and
         restored [rocq_env] leaves the stack unchanged. Stuck where OCaml
         raises (a variable out of range): the VM does not return. *)
      let* g := nth_error gd n in
      let* li := inst_levels accu in
      let* lu := inst_levels g in
      let* lr := subst_inst_levels li lu in
      Some (Continue (mkState (Cpos p) sp (inst_block lr) env extra σ))
  | Icamlcall k lbl n =>
      (* CHECKCAMLCALL* (rocq_interp.c:1990-2079): the arguments are [accu]
         and [sp[0] .. sp[k-2]]; the first [camlcall_ntested k] of them
         are tested with [Is_accu] *)
      let* (ys, sp') := pop_vals (camlcall_nargs k - 1) sp in
      if existsb is_accu (firstn (camlcall_ntested k) (accu :: ys)) then
        (* [pc += *pc] *)
        Some (Continue (mkState (Cpos lbl) sp accu env extra σ))
      else
        (* [f = Field(rocq_global_data, *pc)], the callback on the
           arguments, then the pops and [pc++] *)
        let* g := nth_error gd n in
        match g with
        | Vcamlprim op =>
            if (arr_nargs op =? camlcall_nargs k)%nat then
              let* r := arr_exec op (accu :: ys) in
              Some (Continue (mkState (Cpos p) sp' r env extra σ))
            else None
        | _ => None
        end
  | Imkparray =>
      (* MAKEBLOCK1 0 (rocq_interp.c:993-1000) on the block [[elements;
         default]] of a literal: the handle, adopted by OCaml *)
      match accu with
      | Vblock 0 [Vblock 0 es; d] =>
          Some (Continue (mkState (Cpos p) sp (Varray es d) env extra σ))
      | _ => None
      end
  | Istop =>
      (* STOP (rocq_interp.c:2034-2038) *)
      Some (Halt s)
  end.

Definition step (c : code) (gd : list value) (s : state) : option outcome :=
  let* (i, p) := decode c (st_pc s) in exec c gd i p s.

(** Fuel-bounded execution: [None] if the machine gets stuck,
    [Some (Halt s)] if it reaches STOP, [Some (Continue s)] if it runs out
    of fuel in [s]. *)
Fixpoint run (fuel : nat) (c : code) (gd : list value) (s : state)
    : option outcome :=
  match fuel with
  | O => Some (Continue s)
  | S fuel =>
      match step c gd s with
      | Some (Continue s') => run fuel c gd s'
      | o => o
      end
  end.

(** ** The step relation *)

Section Rel.
Variable c : code.
Variable gd : list value.

Inductive step_rel : state -> outcome -> Prop :=
| SR_acc pc sp accu env extra n p v σ :
    decode c pc = Some (Iacc n, p) ->
    nth_val sp n = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp v env extra σ))
| SR_push pc sp accu env extra p σ :
    decode c pc = Some (Ipush, p) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (SVal accu :: sp) accu env extra σ))
| SR_pushacc pc sp accu env extra n p v σ :
    decode c pc = Some (Ipushacc n, p) ->
    nth_val (SVal accu :: sp) n = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra σ))
| SR_pushaccmany pc sp accu env extra first size p sp' v σ :
    decode c pc = Some (Ipushaccmany first size, p) ->
    (1 <= size)%nat ->
    pushaccmany_fill first (size - 1) (SVal accu :: sp) = Some sp' ->
    nth_val sp' first = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp' v env extra σ))
| SR_pop pc sp accu env extra n p sp' σ :
    decode c pc = Some (Ipop n, p) ->
    drop n sp = Some sp' ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp' accu env extra σ))
| SR_envacc pc sp accu env extra n p v σ :
    decode c pc = Some (Ienvacc n, p) ->
    field env (2 + n) = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp v env extra σ))
| SR_pushenvacc pc sp accu env extra n p v σ :
    decode c pc = Some (Ipushenvacc n, p) ->
    field env (2 + n) = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra σ))
| SR_pushenvaccmany pc sp accu env extra first size p v vs σ :
    decode c pc = Some (Ipushenvaccmany first size, p) ->
    (1 <= size)%nat ->
    field env (first + 2) = Some v ->
    fields_from env (first + 3) (size - 1) = Some vs ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (map SVal vs ++ SVal accu :: sp) v env extra σ))
| SR_push_retaddr pc sp accu env extra ra p σ :
    decode c pc = Some (Ipush_retaddr ra, p) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (frame (Cpos ra) env extra ++ sp) accu env 0 σ))
| SR_apply pc sp accu env extra n p cp σ :
    decode c pc = Some (Iapply (S n), p) ->
    code_val accu = Some cp ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState cp sp accu accu n σ))
| SR_apply_short pc sp accu env extra n p args sp' cp σ :
    decode c pc = Some (Iapply_short n, p) ->
    pop_vals n sp = Some (args, sp') ->
    code_val accu = Some cp ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState cp (map SVal args ++ frame (Cpos p) env extra ++ sp')
                   accu accu (n - 1) σ))
| SR_appterm pc sp accu env extra n slotsize p args sp' sp'' cp σ :
    decode c pc = Some (Iappterm (S n) slotsize, p) ->
    (S n <= slotsize)%nat ->
    pop_vals (S n) sp = Some (args, sp') ->
    drop (slotsize - S n) sp' = Some sp'' ->
    code_val accu = Some cp ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState cp (map SVal args ++ sp'') accu accu (extra + n) σ))
| SR_return_apply pc sp accu env extra n p sp' cp σ :
    decode c pc = Some (Ireturn n, p) ->
    drop n sp = Some sp' ->
    code_val accu = Some cp ->
    step_rel (mkState pc sp accu env (S extra) σ)
      (Continue (mkState cp sp' accu accu extra σ))
| SR_return pc sp accu env n p sp' ra e x sp'' σ :
    decode c pc = Some (Ireturn n, p) ->
    drop n sp = Some sp' ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    step_rel (mkState pc sp accu env 0 σ)
      (Continue (mkState ra sp'' accu e x σ))
| SR_restart pc sp accu cp info e args extra p σ :
    decode c pc = Some (Irestart, p) ->
    step_rel (mkState pc sp accu (Vclos cp info (e :: args)) extra σ)
      (Continue (mkState (Cpos p) (map SVal args ++ sp) accu e
                   (extra + length args) σ))
| SR_grab pc sp accu env extra n p σ :
    decode c pc = Some (Igrab n, p) ->
    (n <= extra)%nat ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp accu env (extra - n) σ))
| SR_grab_partial pc sp accu env extra n p args sp' ra e x sp'' σ :
    decode c pc = Some (Igrab n, p) ->
    (extra < n)%nat ->
    pop_vals (S extra) sp = Some (args, sp') ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState ra sp'' (Vclos (Cpos (p - 3)) closure_info (env :: args))
                   e x σ))
| SR_grabneg pc sp accu env extra n p σ :
    decode c pc = Some (Igrabneg n, p) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp accu env (extra + n) σ))
| SR_closure pc sp accu env extra nvars lbl p fvs sp' σ :
    decode c pc = Some (Iclosure nvars lbl, p) ->
    pop_vals nvars (if nvars is O then sp else SVal accu :: sp) = Some (fvs, sp') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp' (Vclos (Cpos lbl) closure_info fvs) env extra σ))
| SR_makeblock0 pc sp accu env extra tag p σ :
    decode c pc = Some (Imakeblock 0 tag, p) ->
    0 <= tag <= max_block_tag ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp (Vblock tag []) env extra σ))
| SR_makeblock pc sp accu env extra k tag p fs sp' σ :
    decode c pc = Some (Imakeblock (S k) tag, p) ->
    0 <= tag <= max_block_tag ->
    pop_vals k sp = Some (fs, sp') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp' (Vblock tag (accu :: fs)) env extra σ))
| SR_switch_int pc sp n env extra nconst nblock p ofs σ :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    0 <= imm_of_int n < nconst ->
    fetch c (p + imm_of_int n) = Some ofs ->
    step_rel (mkState pc sp (Vint n) env extra σ)
      (Continue (mkState (Cpos (p + ofs)) sp (Vint n) env extra σ))
| SR_switch_block pc sp tag fs env extra nconst nblock p ofs σ :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    0 <= block_index tag < nblock ->
    fetch c (p + (nconst + block_index tag)) = Some ofs ->
    step_rel (mkState pc sp (Vblock tag fs) env extra σ)
      (Continue (mkState (Cpos (p + ofs)) sp (Vblock tag fs) env extra σ))
| SR_switch_clos pc sp cp info fs env extra nconst nblock p ofs σ :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    0 < nblock ->
    fetch c (p + nconst) = Some ofs ->
    step_rel (mkState pc sp (Vclos cp info fs) env extra σ)
      (Continue (mkState (Cpos (p + ofs)) sp (Vclos cp info fs) env extra σ))
| SR_switch_ref pc sp l env extra nconst nblock p ofs σ :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    0 < nblock ->
    fetch c (p + nconst) = Some ofs ->
    step_rel (mkState pc sp (Vref l) env extra σ)
      (Continue (mkState (Cpos (p + ofs)) sp (Vref l) env extra σ))
| SR_switch_code pc sp cp env extra nconst nblock p ofs σ :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    abstract_tag < nblock ->
    fetch c (p + (nconst + abstract_tag)) = Some ofs ->
    step_rel (mkState pc sp (Vcode cp) env extra σ)
      (Continue (mkState (Cpos (p + ofs)) sp (Vcode cp) env extra σ))
| SR_pushfields pc sp accu env extra n p vs σ :
    decode c pc = Some (Ipushfields n, p) ->
    fields_from accu 0 n = Some vs ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (map SVal vs ++ sp) accu env extra σ))
| SR_getfield pc sp accu env extra n p v σ :
    decode c pc = Some (Igetfield n, p) ->
    sfield σ accu n = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp v env extra σ))
| SR_ensurestackcapacity pc sp accu env extra size p σ :
    decode c pc = Some (Iensurestackcapacity size, p) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp accu env extra σ))
| SR_const pc sp accu env extra n p σ :
    decode c pc = Some (Iconst n, p) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp (Vint (int_of_imm n)) env extra σ))
| SR_pushconst pc sp accu env extra n p σ :
    decode c pc = Some (Ipushconst n, p) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (SVal accu :: sp) (Vint (int_of_imm n)) env extra σ))
| SR_getglobal pc sp accu env extra n p v σ :
    decode c pc = Some (Igetglobal n, p) ->
    nth_error gd n = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp v env extra σ))
| SR_pushgetglobal pc sp accu env extra n p v σ :
    decode c pc = Some (Ipushgetglobal n, p) ->
    nth_error gd n = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra σ))
| SR_accumulate pc sp accu env cp info fs extra p args sp' ra e x sp'' σ v σ' :
    decode c pc = Some (Iaccumulate, p) ->
    closure_words σ env = Some (cp, info, fs) ->
    pop_vals (S extra) sp = Some (args, sp') ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    alloc_accu σ cp info (fs ++ args) = (v, σ') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState ra sp'' v e x σ'))
| SR_makeswitchblock_cofix pc sp accu env extra typlbl swlbl annot sz p atom f cp args σ :
    decode c pc = Some (Imakeswitchblock typlbl swlbl annot sz, p) ->
    sfield σ accu 2 = Some atom ->
    tag_of atom = Some atom_cofix_tag ->
    field atom 0 = Some f ->
    code_val f = Some cp ->
    accu_args σ accu = Some args ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState cp
                   (SVal accu :: map SVal args ++ frame (Cpos swlbl) env extra ++ sp)
                   accu f (length args) σ))
| SR_makeswitchblock_cofixeval pc sp accu env extra typlbl swlbl annot sz p atom r σ :
    decode c pc = Some (Imakeswitchblock typlbl swlbl annot sz, p) ->
    sfield σ accu 2 = Some atom ->
    tag_of atom = Some atom_cofixevaluated_tag ->
    field atom 1 = Some r ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos swlbl) sp r env extra σ))
| SR_makeswitchblock pc sp accu env extra typlbl swlbl annot sz p atom t a saved σ :
    decode c pc = Some (Imakeswitchblock typlbl swlbl annot sz, p) ->
    sfield σ accu 2 = Some atom ->
    tag_of atom = Some t ->
    t <> atom_cofix_tag ->
    t <> atom_cofixevaluated_tag ->
    nth_error gd annot = Some a ->
    saved_stack a sp sz = Some saved ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp (switch_accu accu typlbl swlbl a saved env)
                   env extra σ))
| SR_branch pc sp accu env extra lbl p σ :
    decode c pc = Some (Ibranch lbl, p) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos lbl) sp accu env extra σ))
| SR_makeaccu pc sp accu env extra n p args sp' ra e x sp'' σ :
    decode c pc = Some (Imakeaccu n, p) ->
    pop_vals (S extra) sp = Some (args, sp') ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState ra sp'' (accu_of (rel_atom n) args) e x σ))
| SR_proj pc sp accu env extra n p v σ :
    decode c pc = Some (Iproj n, p) ->
    is_accu accu = false ->
    field accu n = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp v env extra σ))
| SR_proj_accu pc sp accu env extra n p atom t σ :
    decode c pc = Some (Iproj n, p) ->
    is_accu accu = true ->
    sfield σ accu 2 = Some atom ->
    tag_of atom = Some t ->
    t <> atom_cofix_tag ->
    t <> atom_cofixevaluated_tag ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp (accu_of (proj_atom n accu) []) env extra σ))
| SR_proj_cofix pc sp accu env extra n p atom f cp args σ :
    decode c pc = Some (Iproj n, p) ->
    is_accu accu = true ->
    sfield σ accu 2 = Some atom ->
    tag_of atom = Some atom_cofix_tag ->
    field atom 0 = Some f ->
    code_val f = Some cp ->
    accu_args σ accu = Some args ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState cp
                   (SVal accu :: map SVal args ++ frame (Cpos (p - 2)) env extra ++ sp)
                   accu f (length args) σ))
| SR_proj_cofixeval pc sp accu env extra n p atom r σ :
    decode c pc = Some (Iproj n, p) ->
    is_accu accu = true ->
    sfield σ accu 2 = Some atom ->
    tag_of atom = Some atom_cofixevaluated_tag ->
    field atom 1 = Some r ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos (p - 2)) sp r env extra σ))
| SR_closurecofix pc sp accu env extra nvars start typlbls lbls p fvs sp' σ :
    decode c pc = Some (Iclosurecofix nvars start typlbls lbls, p) ->
    (start < length lbls)%nat ->
    pop_vals nvars (if nvars is O then sp else SVal accu :: sp) = Some (fvs, sp') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp' (Vref (length σ + start)) env extra
                   (σ ++ map (fun lbl =>
                      mkCell (Vblock atom_cofix_tag
                                [Vclos (Cpos lbl) closure_info
                                   (map Vref (seq (length σ) (length lbls)) ++ fvs ++
                                    [Vcodes (map Cpos typlbls)])]) []) lbls)))
| SR_setfield pc sp env extra p l a σ σ' :
    decode c pc = Some (Isetfield 2, p) ->
    set_atom σ l a = Some σ' ->
    step_rel (mkState pc (SVal a :: sp) (Vref l) env extra σ)
      (Continue (mkState (Cpos p) sp (Vref l) env extra σ'))
| SR_closurerec pc sp accu env extra nvars start typlbls lbls p fvs sp' σ :
    decode c pc = Some (Iclosurerec nvars start typlbls lbls, p) ->
    (start < length lbls)%nat ->
    pop_vals nvars (if nvars is O then sp else SVal accu :: sp) = Some (fvs, sp') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp'
                   (Vinfix (map Cpos lbls) (fvs ++ [Vcodes (map Cpos typlbls)]) start)
                   env extra σ))
| SR_grabrec pc sp accu env extra n p v ofs env' σ :
    decode c pc = Some (Igrabrec n, p) ->
    (n <= extra)%nat ->
    nth_val sp n = Some v ->
    is_accu v = false ->
    field env 1 = Some (Vint ofs) ->
    offset_closure env (imm_of_int ofs - 2) = Some env' ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos (p + 1)) sp accu env' extra σ))
| SR_grabrec_accu pc sp accu env extra n p v args sp1 w sp2 rest sp3 ra e x sp4 σ :
    decode c pc = Some (Igrabrec n, p) ->
    (n <= extra)%nat ->
    nth_val sp n = Some v ->
    is_accu v = true ->
    pop_vals n sp = Some (args, sp1) ->
    pop_vals 1 sp1 = Some (w, sp2) ->
    pop_vals (extra - n) sp2 = Some (rest, sp3) ->
    pop_frame sp3 = Some (ra, e, x, sp4) ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState ra sp4
                   (accu_of (Vblock atom_fix_tag [v; Vclos (Cpos p) closure_info (env :: args)])
                      rest) e x σ))
| SR_grabrec_partial pc sp accu env extra n p args sp' ra e x sp'' σ :
    decode c pc = Some (Igrabrec n, p) ->
    (extra < n)%nat ->
    pop_vals (S extra) sp = Some (args, sp') ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState ra sp'' (Vclos (Cpos (p - 3)) closure_info (env :: args)) e x σ))
| SR_offsetclosure pc sp accu env extra n p v σ :
    decode c pc = Some (Ioffsetclosure n, p) ->
    offset_closure env (closure_ofs n) = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp v env extra σ))
| SR_pushoffsetclosure pc sp accu env extra n p v σ :
    decode c pc = Some (Ipushoffsetclosure n, p) ->
    offset_closure env (closure_ofs n) = Some v ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra σ))
| SR_checkint63 pc sp accu env extra op n p a b σ :
    decode c pc = Some (Icheckint63 op n, p) ->
    accu = Vint a ->
    step_rel (mkState pc (SVal (Vint b) :: sp) accu env extra σ)
      (Continue (mkState (Cpos p) sp (Vint (prim_exec op a b)) env extra σ))
| SR_checkint63_apply pc sp accu env extra op n p y g cp σ :
    decode c pc = Some (Icheckint63 op n, p) ->
    ~~ (is_imm accu && is_imm y) -> ~~ (is_opaque accu || is_opaque y) ->
    nth_error gd n = Some g ->
    code_val g = Some cp ->
    step_rel (mkState pc (SVal y :: sp) accu env extra σ)
      (Continue (mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp)
                   g g 1 σ))
| SR_checkint63g pc sp accu env extra op n p xs ys sp' r σ :
    decode c pc = Some (Icheckint63g op n, p) ->
    pop_vals (prim_arity op - 1) sp = Some (ys, sp') ->
    imm_ints (accu :: ys) = Some xs ->
    prim_op_eval op xs = Some r ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp' (prim_value r) env extra σ))
| SR_checkint63g_apply pc sp accu env extra op n p ys sp' g cp σ :
    decode c pc = Some (Icheckint63g op n, p) ->
    pop_vals (prim_arity op - 1) sp = Some (ys, sp') ->
    imm_ints (accu :: ys) = None -> ~~ existsb is_opaque (accu :: ys) ->
    nth_error gd n = Some g ->
    code_val g = Some cp ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState cp (SVal accu :: map SVal ys ++ frame (Cpos p) env extra ++ sp')
                   g g (prim_arity op - 1) σ))
| SR_substinstance pc sp accu env extra n p g li lu lr σ :
    decode c pc = Some (Isubstinstance n, p) ->
    nth_error gd n = Some g ->
    inst_levels accu = Some li ->
    inst_levels g = Some lu ->
    subst_inst_levels li lu = Some lr ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp (inst_block lr) env extra σ))
| SR_camlcall_accu pc sp accu env extra k lbl n p ys sp' σ :
    decode c pc = Some (Icamlcall k lbl n, p) ->
    pop_vals (camlcall_nargs k - 1) sp = Some (ys, sp') ->
    existsb is_accu (firstn (camlcall_ntested k) (accu :: ys)) = true ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos lbl) sp accu env extra σ))
| SR_camlcall pc sp accu env extra k lbl n p ys sp' op r σ :
    decode c pc = Some (Icamlcall k lbl n, p) ->
    pop_vals (camlcall_nargs k - 1) sp = Some (ys, sp') ->
    existsb is_accu (firstn (camlcall_ntested k) (accu :: ys)) = false ->
    nth_error gd n = Some (Vcamlprim op) ->
    arr_nargs op = camlcall_nargs k ->
    arr_exec op (accu :: ys) = Some r ->
    step_rel (mkState pc sp accu env extra σ)
      (Continue (mkState (Cpos p) sp' r env extra σ))
| SR_mkparray pc sp es d env extra p σ :
    decode c pc = Some (Imkparray, p) ->
    step_rel (mkState pc sp (Vblock 0 [Vblock 0 es; d]) env extra σ)
      (Continue (mkState (Cpos p) sp (Varray es d) env extra σ))
| SR_stop s p :
    decode c (st_pc s) = Some (Istop, p) ->
    step_rel s (Halt s).

Inductive star : state -> state -> Prop :=
| star_refl s : star s s
| star_step s1 s2 s3 : step_rel s1 (Continue s2) -> star s2 s3 -> star s1 s3.

End Rel.

(** ** The function and the relation agree *)

Local Ltac destr_hyp :=
  repeat match goal with
  | H : context [match ?x with _ => _ end] |- _ =>
      let E := fresh "E" in destruct x eqn:E; try discriminate H
  | H : Some _ = Some _ |- _ => injection H; clear H; intros; subst
  end.

Local Ltac bool_to_prop :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H : (_ && _) = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ || _) = true |- _ => apply orb_prop in H; destruct H
  | H : (_ || _) = false |- _ => apply orb_false_iff in H; destruct H
  | H : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in H
  | H : (_ <=? _)%nat = false |- _ => apply Nat.leb_gt in H
  | H : (_ <? _)%nat = true |- _ => apply Nat.ltb_lt in H
  | H : (_ <? _)%nat = false |- _ => apply Nat.ltb_ge in H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _)%Z = false |- _ => apply Z.ltb_ge in H
  | H : (_ =? _)%Z = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _)%nat = true |- _ => apply Nat.eqb_eq in H
  | H : (_ =? _)%Z = false |- _ => apply Z.eqb_neq in H
  end.

Local Ltac solve_rule :=
  first
  [ solve [eapply SR_acc; eauto; lia]
  | solve [eapply SR_push; eauto; lia]
  | solve [eapply SR_pushacc; eauto; lia]
  | solve [eapply SR_pushaccmany; eauto; lia]
  | solve [eapply SR_pop; eauto; lia]
  | solve [eapply SR_envacc; eauto; lia]
  | solve [eapply SR_pushenvacc; eauto; lia]
  | solve [eapply SR_pushenvaccmany; eauto; lia]
  | solve [eapply SR_push_retaddr; eauto; lia]
  | solve [eapply SR_apply; eauto; lia]
  | solve [eapply SR_apply_short; eauto; lia]
  | solve [eapply SR_appterm; eauto; lia]
  | solve [eapply SR_return_apply; eauto; lia]
  | solve [eapply SR_return; eauto; lia]
  | solve [eapply SR_restart; eauto; lia]
  | solve [eapply SR_grab; eauto; lia]
  | solve [eapply SR_grab_partial; eauto; lia]
  | solve [eapply SR_grabneg; eauto; lia]
  | solve [eapply SR_closure; eauto; lia]
  | solve [eapply SR_makeblock0; eauto; lia]
  | solve [eapply SR_makeblock; eauto; lia]
  | solve [eapply SR_switch_int; eauto; lia]
  | solve [eapply SR_switch_block; eauto; lia]
  | solve [eapply SR_switch_clos; eauto; lia]
  | solve [eapply SR_switch_ref; eauto; lia]
  | solve [eapply SR_switch_code; eauto; lia]
  | solve [eapply SR_pushfields; eauto; lia]
  | solve [eapply SR_getfield; eauto; lia]
  | solve [eapply SR_ensurestackcapacity; eauto; lia]
  | solve [eapply SR_const; eauto; lia]
  | solve [eapply SR_pushconst; eauto; lia]
  | solve [eapply SR_getglobal; eauto; lia]
  | solve [eapply SR_pushgetglobal; eauto; lia]
  | solve [eapply SR_accumulate; eauto; lia]
  | solve [eapply SR_makeswitchblock_cofix; eauto; lia]
  | solve [eapply SR_makeswitchblock_cofixeval; eauto; lia]
  | solve [eapply SR_makeswitchblock; eauto; lia]
  | solve [eapply SR_branch; eauto; lia]
  | solve [eapply SR_makeaccu; eauto; lia]
  | solve [eapply SR_proj; eauto; lia]
  | solve [eapply SR_proj_accu; eauto; lia]
  | solve [eapply SR_proj_cofix; eauto; lia]
  | solve [eapply SR_proj_cofixeval; eauto; lia]
  | solve [eapply SR_closurecofix; eauto; lia]
  | solve [eapply SR_setfield; eauto; lia]
  | solve [eapply SR_closurerec; eauto; lia]
  | solve [eapply SR_grabrec; eauto; lia]
  | solve [eapply SR_grabrec_accu; eauto; lia]
  | solve [eapply SR_grabrec_partial; eauto; lia]
  | solve [eapply SR_offsetclosure; eauto; lia]
  | solve [eapply SR_pushoffsetclosure; eauto; lia]
  | solve [eapply SR_checkint63; eauto; lia]
  | solve [eapply SR_checkint63_apply; eauto; lia]
  | solve [eapply SR_checkint63g; eauto; lia]
  | solve [eapply SR_checkint63g_apply; eauto; lia]
  | solve [eapply SR_substinstance; eauto; lia]
  | solve [eapply SR_mkparray; eauto; lia]
  | solve [eapply SR_camlcall_accu; eauto; lia]
  | solve [eapply SR_camlcall; eauto; lia]
  | solve [eapply SR_stop; eauto; lia] ].

Lemma step_complete c gd s o : step c gd s = Some o -> step_rel c gd s o.
Proof.
case: s => pc sp accu env extra σ; rw /step /=.
case Hd: decode => [[i p]|] //=.
case: i Hd; try (lazymatch goal with
  | |- forall _ _ _, decode _ _ = Some (Icamlcall _ _ _, _) -> _ => fail
  | _ => by move=> * /=; destr_hyp; bool_to_prop; subst; solve_rule end).
2: { (* CHECKCAMLCALL *)
  move=> k lbl n Hd; cbn -[pop_vals existsb arr_exec firstn is_accu].
  case Ep: pop_vals => [[ys sp']|] //=.
  case Ea: existsb => /=.
  - case=> <-. exact: SR_camlcall_accu Hd Ep Ea.
  - case Eg: nth_error => [g|] //; case: g Eg => // op Eg.
    case: Nat.eqb_spec => // Hn. case Er: arr_exec => [r|] // -[<-].
    exact: SR_camlcall Hd Ep Ea Eg Hn Er. }
(* CHECK<OP>INT63 of the other operations *)
move=> op n Hd; cbn -[imm_ints pop_vals prim_op_eval existsb].
case Ep: pop_vals => [[ys sp']|] //=.
case Ei: imm_ints => [xs|] /=.
- case Er: prim_op_eval => [r|] //= -[<-]. exact: SR_checkint63g Hd Ep Ei Er.
- case Eo: (is_opaque accu || existsb is_opaque ys) => //.
  case Eg: nth_error => [g|] //; case Ec: code_val => [cp|] // -[<-].
  by apply: SR_checkint63g_apply Hd Ep Ei _ Eg Ec; rw /= Eo.
Qed.

Local Ltac simpl_exec :=
  cbn -[pop_vals nth_val slice drop pop_frame fetch field sfield accu_args closure_words
        alloc_accu set_atom fields_from tag_of is_accu proj_atom
        saved_stack switch_accu atom_cofix_tag atom_cofixevaluated_tag
        inst_levels subst_inst_levels
        abstract_tag Nat.leb Nat.ltb Z.leb Z.ltb Z.eqb].

Lemma step_sound c gd s o : step_rel c gd s o -> step c gd s = Some o.
Proof.
case=> {s o}; last by case=> > /= Hd; rw /step Hd.
59: by move=> > Hd; rw /step Hd.
58: by move=> > Hd Ep Ea Eg Hn Er; rw /step Hd; cbn -[pop_vals existsb arr_exec firstn is_accu];
  rw Ep Ea Eg Hn Nat.eqb_refl Er.
57: by move=> > Hd Ep Ea; rw /step Hd; cbn -[pop_vals existsb arr_exec firstn is_accu]; rw Ep Ea.
(* CHECK<OP>INT63 of the other operations *)
54: by move=> > Hd Ep Ei Er; rw /step Hd; cbn -[imm_ints pop_vals prim_op_eval existsb];
  rw Ep Ei Er.
54: move=> > Hd Ep Ei Ho Eg Ec; rw /step Hd; cbn -[imm_ints pop_vals prim_op_eval existsb].
54: by rw Ep Ei; move: Ho => /negbTE /= ->; rw Eg Ec.
all: move=> > Hd *; rw /step Hd; simpl_exec;
  repeat (match goal with
          | H : ?x = Some _ |- context [?x] => rw H
          | H : ?x = (_, _) |- context [?x] => rw H
          | H : ?x = Vint _ |- _ => subst x
          | H : is_true (~~ (is_imm ?a && is_imm ?y)),
            H' : is_true (~~ (is_opaque ?a || is_opaque ?y)) |- _ =>
              destruct a; destruct y; try discriminate H; try discriminate H'; clear H H'
          | |- context [if ?b then _ else _] =>
              let E := fresh "E" in destruct b eqn:E; bool_to_prop; try lia; try discriminate
          end; simpl_exec);
  done.
Qed.

Lemma step_rel_iff c gd s o : step c gd s = Some o <-> step_rel c gd s o.
Proof. by split; [apply: step_complete | apply: step_sound]. Qed.

(** ACCUMULATE on an immutable accumulator whose atom is not a cofixpoint
    atom: the store is unchanged. *)
Lemma SR_accumulate_clos c gd pc sp accu cp info fs extra p args sp' ra e x sp'' σ :
  decode c pc = Some (Iaccumulate, p) ->
  pop_vals (S extra) sp = Some (args, sp') ->
  pop_frame sp' = Some (ra, e, x, sp'') ->
  (if fs ++ args is a :: _ then is_cofix_atom a else false) = false ->
  step_rel c gd (mkState pc sp accu (Vclos cp info fs) extra σ)
    (Continue (mkState ra sp'' (Vclos cp info (fs ++ args)) e x σ)).
Proof.
move=> Hd Hp Hf Ha; apply: (SR_accumulate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd _ Hp Hf) => //.
by rw /alloc_accu; case: (fs ++ args) Ha => // a l ->.
Qed.

Lemma step_rel_det c gd s o1 o2 :
  step_rel c gd s o1 -> step_rel c gd s o2 -> o1 = o2.
Proof. by move=> /step_sound H1 /step_sound; rw H1 => -[]. Qed.

Lemma star_trans c gd s1 s2 s3 :
  star c gd s1 s2 -> star c gd s2 s3 -> star c gd s1 s3.
Proof. by elim=> // > H _ IH /IH; apply: star_step H. Qed.

Lemma step_star c gd s s' : step_rel c gd s (Continue s') -> star c gd s s'.
Proof. by move=> H; apply: (star_step _ _ _ _ _ H); apply: star_refl. Qed.

(** A halted run is a sequence of steps ending on a STOP. *)
Lemma run_halt fuel c gd s s' :
  run fuel c gd s = Some (Halt s') -> star c gd s s' /\ step_rel c gd s' (Halt s').
Proof.
elim: fuel s => [|fuel IH] s //=.
case Hs: step => [[s1|s1]|] //.
- move=> /IH [Hst Hh]; split=> //.
  exact: star_step _ _ _ _ _ (step_complete _ _ _ _ Hs) Hst.
- case=> <-; have Hr := step_complete _ _ _ _ Hs.
  by inversion Hr; subst; split=> //; apply: star_refl.
Qed.

(** ** Invariants the compiler will have to establish (not yet stated)

    The step is defined only on code and states with the following
    properties, which the compiler port and the simulation proof (L1 -> L2)
    will need as invariants:

    - Well-formed code: every reachable [pc] decodes, all words are int32
      values, label operands (PUSH_RETADDR, CLOSURE, SWITCH tables, BRANCH,
      MAKESWITCHBLOCK) point to instruction starts inside the code, count
      operands are non-negative, [APPLY n] has [n >= 1] (n > 4 in
      practice), [APPTERM nargs slotsize] has [1 <= nargs <= slotsize],
      [PUSHACCMANY first size] has [size >= 1],
      [PUSHENVACCMANY first size] has [size >= 1], MAKEBLOCK tags are at
      most [max_block_tag], and every SWITCH table has [nconst] + [nblock]
      entries.
    - Global data: the annotation slot of every MAKESWITCHBLOCK is in [gd]
      and holds an [annot_switch] record whose field 1 is the [tailcall]
      boolean, consistent with the code (tail iff the instruction is
      followed by [RETURN sz]; otherwise the match was entered through
      PUSH_RETADDR, so the frame is the 3 words on top of the stack).
    - Function layout (vmbytegen.ml:432-434): the code pointer of a closure
      of arity [n > 1] points to [GRAB (n-1)] and is preceded by RESTART, so
      that GRAB's [pc - 3] is a RESTART.
    - Stack discipline: the stack is a sequence of segments
      [args(1 + extra_args) ++ frame ++ ...]: inside a function body, the
      first [arity] words are its arguments, then the [extra_args]
      remaining arguments, then a return frame (vmbytegen.ml:40-44);
      [ACC n], [POP n], [RETURN n], [APPTERM _ slotsize] and the saved
      stack of MAKESWITCHBLOCK never read past the current segment's frame,
      and the compiler's static stack depth [sz] (vmbytegen.ml) counts a
      frame as 3 words.
    - [rocq_env] is a closure ([Vclos]) whenever ENVACC/PUSHENVACC*/RESTART/
      ACCUMULATE run, with enough free variables for ENVACC; [accu] is a
      closure when it is applied (APPLY*, APPTERM*, RETURN with
      [extra_args > 0]) and a block with enough fields for PUSHFIELDS and
      GETFIELD*.
    - SWITCH is only run on constructor values of the matched inductive
      ([Vint] below [nconst], [Vblock] with tag below [nblock]) or
      accumulators (block entry 0); MAKESWITCHBLOCK only on accumulators.
    - Accumulators are [Vclos Caccumulate 2 (atom :: args)]; only
      ACCUMULATE builds accumulators with arguments, so the [info] word is
      always [closure_info]. *)
