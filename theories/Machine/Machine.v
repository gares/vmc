(** * The abstract bytecode machine (layer L2), M1 slice

    A small-step semantics of [rocq_interprete] (rocq/kernel/byterun/
    rocq_interp.c) on the abstract values of Values.v. The state mirrors the
    C registers (rocq_interp.c:58-66): [pc], [sp] (the stack, top first),
    [accu], [rocq_env] and [rocq_extra_args]. The code is a list of words, as
    produced by [rocq_tcode_of_code] (rocq_fix_code.c:119-158) in switch mode:
    opcodes numbered as in Opcodes.v, operands inline, labels stored as
    offsets relative to the word holding them (vmemitcodes.ml:347-357).

    One step decodes the instruction at [pc] ([decode], which plays the role
    of [curr_instr = *pc++] and of the operand reads) and executes it
    ([exec]). The step is [None] when the C code would read outside the
    data it is given (stack underflow, a field of a non-block, a missing
    operand, an out-of-range switch index ...), i.e. on behaviours that
    well-formed compiled code never exhibits; and on every opcode outside the
    M1 slice:
    ACC0..ACC7, ACC, PUSH, PUSHACC1..PUSHACC7, PUSHACC, PUSHACCMANY,
    PUSH_RETADDR, APPLY, APPLY1..APPLY4, RETURN, RESTART, GRAB, CLOSURE,
    MAKEBLOCK, MAKEBLOCK1..MAKEBLOCK4, SWITCH, ACCUMULATE, STOP.

    Not modelled, on purpose:
    - stack capacity ([CHECK_STACK], rocq_interp.c:103-109, and the
      [check_stack] block, rocq_interp.c:611-643): the abstract stack is
      unbounded; reallocation is workstream M2;
    - GC and pending signals/actions polled at [check_stack]: they do not
      change the abstract state (GC moves are handled in layer L3);
    - [Max_young_wosize] vs [caml_alloc_shr] allocation paths
      (e.g. rocq_interp.c:977-988): both build the same abstract block. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import Bool ZArith List Lia.
From VMC.Machine Require Import Opcodes Values.
Import ListNotations.

Open Scope Z_scope.

Local Notation "'let*' x ':=' e1 'in' e2" :=
  (match e1 with Some x => e2 | None => None end)
  (at level 10, x pattern, e1 at level 100, e2 at level 200).

(** ** Code and state *)

Definition code : Type := list Z.

Record state : Type := mkState {
  st_pc : codeptr;
  st_sp : stack;
  st_accu : value;
  st_env : value;
  st_extra : nat;   (* rocq_extra_args *)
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
    the same sequence in GRAB and ACCUMULATE). *)
Definition pop_frame (sp : stack) : option (codeptr * value * nat * stack) :=
  match sp with
  | SRetAddr ra :: SVal e :: SVal (Vint x) :: sp =>
      if x <? 0 then None else Some (ra, e, Z.to_nat x, sp)
  | _ => None
  end.

(** The SWITCH index of a block tag: [Closure_tag] (accumulators) is mapped
    to 0 (rocq_interp.c:1051-1052). *)
Definition block_index (tag : Z) : Z := if tag =? closure_tag then 0 else tag.

(** [Code_val(v)], defined on closures only. *)
Definition code_val (v : value) : option codeptr :=
  match v with Vclos cp _ _ => Some cp | _ => None end.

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
| Ipush_retaddr (ra : Z)         (* PUSH_RETADDR lbl *)
| Iapply (n : nat)               (* APPLY n *)
| Iapply_short (n : nat)         (* APPLY1..APPLY4 *)
| Ireturn (n : nat)              (* RETURN n *)
| Irestart                       (* RESTART *)
| Igrab (n : nat)                (* GRAB n *)
| Iclosure (nvars : nat) (lbl : Z) (* CLOSURE nvars lbl *)
| Imakeblock (size : nat) (tag : Z)(* MAKEBLOCK size tag, MAKEBLOCK1..4 tag *)
| Iswitch (nconst nblock : Z)    (* SWITCH sizes; the jump table follows *)
| Iaccumulate                    (* ACCUMULATE *)
| Istop.                         (* STOP *)

(** [decode c pc] returns the instruction at [pc] and the value of the C
    variable [pc] once the handler has read its operands (for SWITCH: the
    start of the jump table; for APPLY: unused, since APPLY jumps). The
    static [accumulate] code holds ACCUMULATE alone; its "next pc" is never
    used, we return 0. *)
Definition decode (c : code) (pc : codeptr) : option (instr * Z) :=
  match pc with
  | Caccumulate => Some (Iaccumulate, 0)
  | Cpos p =>
    let* w := fetch c p in
    let* op := opcode_of_word w in
    let p := p + 1 in                                   (* rocq_interp.c:340 *)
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
    | PUSH_RETADDR =>
        (* [StoreRA(pc + *pc)]: relative to the operand word *)
        let* ofs := fetch c p in Some (Ipush_retaddr (p + ofs), p + 1)
    | APPLY => let* n := fetch_count c p in Some (Iapply n, p + 1)
    | APPLY1 => Some (Iapply_short 1, p)
    | APPLY2 => Some (Iapply_short 2, p)
    | APPLY3 => Some (Iapply_short 3, p)
    | APPLY4 => Some (Iapply_short 4, p)
    | RETURN => let* n := fetch_count c p in Some (Ireturn n, p + 1)
    | RESTART => Some (Irestart, p)
    | GRAB => let* n := fetch_count c p in Some (Igrab n, p + 1)
    | CLOSURE =>
        let* nvars := fetch_count c p in
        (* [Code_val(accu) = pc + *pc]: relative to the label word *)
        let* ofs := fetch c (p + 1) in
        Some (Iclosure nvars (p + 1 + ofs), p + 2)
    | MAKEBLOCK =>
        let* size := fetch_count c p in
        let* tag := fetch c (p + 1) in
        Some (Imakeblock size tag, p + 2)
    | MAKEBLOCK1 => let* tag := fetch c p in Some (Imakeblock 1 tag, p + 1)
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
    | ACCUMULATE => Some (Iaccumulate, p)
    | STOP => Some (Istop, p)
    | _ => None
    end
  end.

(** ** Execution *)

(** [exec c i p s]: execute [i] in state [s], where [p] is the C [pc] after
    the operands of [i] have been read. *)
Definition exec (c : code) (i : instr) (p : Z) (s : state) : option outcome :=
  let '(mkState _ sp accu env extra) := s in
  match i with
  | Iacc n =>
      (* ACC0..ACC7 (rocq_interp.c:345-376), ACC (415-419):
         [accu = sp[n]] *)
      let* v := nth_val sp n in
      Some (Continue (mkState (Cpos p) sp v env extra))
  | Ipush =>
      (* PUSH (rocq_interp.c:377-380): [*--sp = accu] *)
      Some (Continue (mkState (Cpos p) (SVal accu :: sp) accu env extra))
  | Ipushacc n =>
      (* PUSHACC1..PUSHACC7 (rocq_interp.c:381-408), PUSHACC falling
         through to ACC (409-419): [*--sp = accu; accu = sp[n]] *)
      let sp := SVal accu :: sp in
      let* v := nth_val sp n in
      Some (Continue (mkState (Cpos p) sp v env extra))
  | Ipushaccmany first size =>
      (* PUSHACCMANY (rocq_interp.c:421-431): the effect of [size] times
         [PUSH; ACC first]. The C code reads [sp[first + i]] after
         [sp -= size]; when [first < size] some of these words are the
         freshly reserved, not yet written, slots, and [size = 0] writes
         [sp[-1]]: both make the step undefined. *)
      if (1 <=? size)%nat && (size <=? first)%nat then
        let* v := nth_val sp (first - size) in
        let* moved := slice sp (first - size + 1) (size - 1) in
        Some (Continue (mkState (Cpos p) (moved ++ SVal accu :: sp) v env extra))
      else None
  | Ipush_retaddr ra =>
      (* PUSH_RETADDR (rocq_interp.c:511-519) *)
      Some (Continue (mkState (Cpos p) (frame (Cpos ra) env extra ++ sp)
                        accu env 0))
  | Iapply n =>
      (* APPLY (rocq_interp.c:521-527) then check_stack (611-643, no
         abstract effect). The return frame was pushed by an earlier
         PUSH_RETADDR. [n = 0] would set [rocq_extra_args] to -1. *)
      if n is S n' then
        let* cp := code_val accu in
        Some (Continue (mkState cp sp accu accu n'))
      else None
  | Iapply_short n =>
      (* APPLY1..APPLY4 (rocq_interp.c:528-608): slide the [n] arguments
         down by 3 and store a return frame for [pc] below them. *)
      let* (args, sp) := pop_vals n sp in
      let* cp := code_val accu in
      Some (Continue (mkState cp (map SVal args ++ frame (Cpos p) env extra ++ sp)
                        accu accu (n - 1)))
  | Ireturn n =>
      (* RETURN (rocq_interp.c:707-729) *)
      let* sp := drop n sp in
      match extra with
      | S extra =>
          (* over-application: the result [accu] is applied to the
             remaining arguments, which are on top of the stack *)
          let* cp := code_val accu in
          Some (Continue (mkState cp sp accu accu extra))
      | O =>
          let* (ra, e, x, sp) := pop_frame sp in
          Some (Continue (mkState ra sp accu e x))
      end
  | Irestart =>
      (* RESTART (rocq_interp.c:731-741): [rocq_env] is a closure built by
         GRAB, [code | info | env | arg1 .. argn]; push the arguments back
         and restore the environment. *)
      match env with
      | Vclos _ _ (e :: args) =>
          Some (Continue (mkState (Cpos p) (map SVal args ++ sp) accu e
                            (extra + length args)))
      | _ => None
      end
  | Igrab n =>
      (* GRAB (rocq_interp.c:743-764) *)
      if (n <=? extra)%nat then
        Some (Continue (mkState (Cpos p) sp accu env (extra - n)))
      else
        (* too few arguments: return the closure
           [pc - 3 | 2 | env | arg1 .. arg(1+extra)], whose code is the
           RESTART preceding this GRAB (vmbytegen.ml:432-434) *)
        let* (args, sp) := pop_vals (S extra) sp in
        let* (ra, e, x, sp) := pop_frame sp in
        Some (Continue (mkState ra sp
                          (Vclos (Cpos (p - 3)) closure_info (env :: args)) e x))
  | Iclosure nvars lbl =>
      (* CLOSURE (rocq_interp.c:828-844): the free variables are [accu] and
         the [nvars - 1] words on top of the stack. *)
      let sp := if nvars is O then sp else SVal accu :: sp in
      let* (fvs, sp) := pop_vals nvars sp in
      Some (Continue (mkState (Cpos p) sp (Vclos (Cpos lbl) closure_info fvs)
                        env extra))
  | Imakeblock size tag =>
      (* MAKEBLOCK (rocq_interp.c:971-991), MAKEBLOCK1..4 (993-1042):
         field 0 is [accu], the others are popped. A size of 0 gives the
         static [Atom(tag)]. Tags above [max_block_tag] are never emitted
         and would not denote an ordinary block. *)
      if (0 <=? tag) && (tag <=? max_block_tag) then
        match size with
        | O => Some (Continue (mkState (Cpos p) sp (Vblock tag []) env extra))
        | S k =>
            let* (fs, sp) := pop_vals k sp in
            Some (Continue (mkState (Cpos p) sp (Vblock tag (accu :: fs)) env extra))
        end
      else None
  | Iswitch nconst nblock =>
      (* SWITCH (rocq_interp.c:1047-1063); [p] is the start of the jump
         table, [nconst] offsets for the constant constructors then
         [nblock] offsets for the block tags, each relative to [p]. A block
         of tag [Closure_tag] (an accumulator) uses block entry 0
         (vmbytegen.ml:786-787). The C code does not check the bounds. *)
      let* idx :=
        match accu with
        | Vint n => if (0 <=? n) && (n <? nconst) then Some n else None
        | Vblock tag _ =>
            if (0 <=? block_index tag) && (block_index tag <? nblock)
            then Some (nconst + block_index tag) else None
        | Vclos _ _ _ => if 0 <? nblock then Some nconst else None
        | Vforeign _ => None
        end in
      let* ofs := fetch c (p + idx) in
      Some (Continue (mkState (Cpos (p + ofs)) sp accu env extra))
  | Iaccumulate =>
      (* ACCUMULATE (rocq_interp.c:1203-1225): [rocq_env] is the
         accumulator being applied; copy all its words (code pointer, info,
         atom, previous arguments) and append the [1 + extra] arguments on
         the stack, then return. *)
      match env with
      | Vclos cp info fs =>
          let* (args, sp) := pop_vals (S extra) sp in
          let* (ra, e, x, sp) := pop_frame sp in
          Some (Continue (mkState ra sp (Vclos cp info (fs ++ args)) e x))
      | _ => None
      end
  | Istop =>
      (* STOP (rocq_interp.c:2034-2038) *)
      Some (Halt s)
  end.

Definition step (c : code) (s : state) : option outcome :=
  let* (i, p) := decode c (st_pc s) in exec c i p s.

(** Fuel-bounded execution: [None] if the machine gets stuck,
    [Some (Halt s)] if it reaches STOP, [Some (Continue s)] if it runs out
    of fuel in [s]. *)
Fixpoint run (fuel : nat) (c : code) (s : state) : option outcome :=
  match fuel with
  | O => Some (Continue s)
  | S fuel =>
      match step c s with
      | Some (Continue s') => run fuel c s'
      | o => o
      end
  end.

(** ** The step relation *)

Section Rel.
Variable c : code.

Inductive step_rel : state -> outcome -> Prop :=
| SR_acc pc sp accu env extra n p v :
    decode c pc = Some (Iacc n, p) ->
    nth_val sp n = Some v ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) sp v env extra))
| SR_push pc sp accu env extra p :
    decode c pc = Some (Ipush, p) ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) (SVal accu :: sp) accu env extra))
| SR_pushacc pc sp accu env extra n p v :
    decode c pc = Some (Ipushacc n, p) ->
    nth_val (SVal accu :: sp) n = Some v ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) (SVal accu :: sp) v env extra))
| SR_pushaccmany pc sp accu env extra first size p v moved :
    decode c pc = Some (Ipushaccmany first size, p) ->
    (1 <= size <= first)%nat ->
    nth_val sp (first - size) = Some v ->
    slice sp (first - size + 1) (size - 1) = Some moved ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) (moved ++ SVal accu :: sp) v env extra))
| SR_push_retaddr pc sp accu env extra ra p :
    decode c pc = Some (Ipush_retaddr ra, p) ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) (frame (Cpos ra) env extra ++ sp) accu env 0))
| SR_apply pc sp accu env extra n p cp :
    decode c pc = Some (Iapply (S n), p) ->
    code_val accu = Some cp ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState cp sp accu accu n))
| SR_apply_short pc sp accu env extra n p args sp' cp :
    decode c pc = Some (Iapply_short n, p) ->
    pop_vals n sp = Some (args, sp') ->
    code_val accu = Some cp ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState cp (map SVal args ++ frame (Cpos p) env extra ++ sp')
                   accu accu (n - 1)))
| SR_return_apply pc sp accu env extra n p sp' cp :
    decode c pc = Some (Ireturn n, p) ->
    drop n sp = Some sp' ->
    code_val accu = Some cp ->
    step_rel (mkState pc sp accu env (S extra))
      (Continue (mkState cp sp' accu accu extra))
| SR_return pc sp accu env n p sp' ra e x sp'' :
    decode c pc = Some (Ireturn n, p) ->
    drop n sp = Some sp' ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    step_rel (mkState pc sp accu env 0)
      (Continue (mkState ra sp'' accu e x))
| SR_restart pc sp accu cp info e args extra p :
    decode c pc = Some (Irestart, p) ->
    step_rel (mkState pc sp accu (Vclos cp info (e :: args)) extra)
      (Continue (mkState (Cpos p) (map SVal args ++ sp) accu e
                   (extra + length args)))
| SR_grab pc sp accu env extra n p :
    decode c pc = Some (Igrab n, p) ->
    (n <= extra)%nat ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) sp accu env (extra - n)))
| SR_grab_partial pc sp accu env extra n p args sp' ra e x sp'' :
    decode c pc = Some (Igrab n, p) ->
    (extra < n)%nat ->
    pop_vals (S extra) sp = Some (args, sp') ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState ra sp'' (Vclos (Cpos (p - 3)) closure_info (env :: args))
                   e x))
| SR_closure pc sp accu env extra nvars lbl p fvs sp' :
    decode c pc = Some (Iclosure nvars lbl, p) ->
    pop_vals nvars (if nvars is O then sp else SVal accu :: sp) = Some (fvs, sp') ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) sp' (Vclos (Cpos lbl) closure_info fvs) env extra))
| SR_makeblock0 pc sp accu env extra tag p :
    decode c pc = Some (Imakeblock 0 tag, p) ->
    0 <= tag <= max_block_tag ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) sp (Vblock tag []) env extra))
| SR_makeblock pc sp accu env extra k tag p fs sp' :
    decode c pc = Some (Imakeblock (S k) tag, p) ->
    0 <= tag <= max_block_tag ->
    pop_vals k sp = Some (fs, sp') ->
    step_rel (mkState pc sp accu env extra)
      (Continue (mkState (Cpos p) sp' (Vblock tag (accu :: fs)) env extra))
| SR_switch_int pc sp n env extra nconst nblock p ofs :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    0 <= n < nconst ->
    fetch c (p + n) = Some ofs ->
    step_rel (mkState pc sp (Vint n) env extra)
      (Continue (mkState (Cpos (p + ofs)) sp (Vint n) env extra))
| SR_switch_block pc sp tag fs env extra nconst nblock p ofs :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    0 <= block_index tag < nblock ->
    fetch c (p + (nconst + block_index tag)) = Some ofs ->
    step_rel (mkState pc sp (Vblock tag fs) env extra)
      (Continue (mkState (Cpos (p + ofs)) sp (Vblock tag fs) env extra))
| SR_switch_clos pc sp cp info fs env extra nconst nblock p ofs :
    decode c pc = Some (Iswitch nconst nblock, p) ->
    0 < nblock ->
    fetch c (p + nconst) = Some ofs ->
    step_rel (mkState pc sp (Vclos cp info fs) env extra)
      (Continue (mkState (Cpos (p + ofs)) sp (Vclos cp info fs) env extra))
| SR_accumulate pc sp accu cp info fs extra p args sp' ra e x sp'' :
    decode c pc = Some (Iaccumulate, p) ->
    pop_vals (S extra) sp = Some (args, sp') ->
    pop_frame sp' = Some (ra, e, x, sp'') ->
    step_rel (mkState pc sp accu (Vclos cp info fs) extra)
      (Continue (mkState ra sp'' (Vclos cp info (fs ++ args)) e x))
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
  | H : (_ <=? _)%nat = true |- _ => apply Nat.leb_le in H
  | H : (_ <=? _)%nat = false |- _ => apply Nat.leb_gt in H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _)%Z = false |- _ => apply Z.ltb_ge in H
  end.

Local Ltac solve_rule :=
  first
  [ solve [eapply SR_acc; eauto; lia]
  | solve [eapply SR_push; eauto; lia]
  | solve [eapply SR_pushacc; eauto; lia]
  | solve [eapply SR_pushaccmany; eauto; lia]
  | solve [eapply SR_push_retaddr; eauto; lia]
  | solve [eapply SR_apply; eauto; lia]
  | solve [eapply SR_apply_short; eauto; lia]
  | solve [eapply SR_return_apply; eauto; lia]
  | solve [eapply SR_return; eauto; lia]
  | solve [eapply SR_restart; eauto; lia]
  | solve [eapply SR_grab; eauto; lia]
  | solve [eapply SR_grab_partial; eauto; lia]
  | solve [eapply SR_closure; eauto; lia]
  | solve [eapply SR_makeblock0; eauto; lia]
  | solve [eapply SR_makeblock; eauto; lia]
  | solve [eapply SR_switch_int; eauto; lia]
  | solve [eapply SR_switch_block; eauto; lia]
  | solve [eapply SR_switch_clos; eauto; lia]
  | solve [eapply SR_accumulate; eauto; lia]
  | solve [eapply SR_stop; eauto; lia] ].

Lemma step_complete c s o : step c s = Some o -> step_rel c s o.
Proof.
case: s => pc sp accu env extra; rw /step /=.
case Hd: decode => [[i p]|] //=.
by case: i Hd => * /=; destr_hyp; bool_to_prop; solve_rule.
Qed.

Local Ltac simpl_exec :=
  cbn -[pop_vals nth_val slice drop pop_frame fetch Nat.leb Nat.ltb Z.leb Z.ltb].

Lemma step_sound c s o : step_rel c s o -> step c s = Some o.
Proof.
case=> {s o} [> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *
  |> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *|> Hd *
  |[] > /= Hd]; rw /step Hd; simpl_exec;
  repeat (match goal with
          | H : ?x = Some _ |- context [?x] => rw H
          | |- context [if ?b then _ else _] =>
              let E := fresh "E" in destruct b eqn:E; bool_to_prop; try lia
          end; simpl_exec);
  done.
Qed.

Lemma step_rel_iff c s o : step c s = Some o <-> step_rel c s o.
Proof. by split; [apply: step_complete | apply: step_sound]. Qed.

(** A halted run is a sequence of steps ending on a STOP. *)
Lemma run_halt fuel c s s' :
  run fuel c s = Some (Halt s') -> star c s s' /\ step_rel c s' (Halt s').
Proof.
elim: fuel s => [|fuel IH] s //=.
case Hs: step => [[s1|s1]|] //.
- move=> /IH [Hst Hh]; split=> //.
  exact: star_step _ _ _ _ (step_complete _ _ _ Hs) Hst.
- case=> <-; have Hr := step_complete _ _ _ Hs.
  by inversion Hr; subst; split=> //; apply: star_refl.
Qed.

(** ** Invariants the compiler will have to establish (not yet stated)

    The step is defined only on code and states with the following
    properties, which the compiler port and the simulation proof (L1 -> L2)
    will need as invariants:

    - Well-formed code: every reachable [pc] decodes, all words are int32
      values, label operands (PUSH_RETADDR, CLOSURE, SWITCH tables) point to
      instruction starts inside the code, count operands are non-negative,
      [APPLY n] has [n >= 1] (n > 4 in practice), MAKEBLOCK tags are at most
      [max_block_tag], and every SWITCH table has [nconst] + [nblock]
      entries.
    - Function layout (vmbytegen.ml:432-434): the code pointer of a closure
      of arity [n > 1] points to [GRAB (n-1)] and is preceded by RESTART, so
      that GRAB's [pc - 3] is a RESTART.
    - Stack discipline: the stack is a sequence of segments
      [args(1 + extra_args) ++ frame ++ ...]: inside a function body, the
      first [arity] words are its arguments, then the [extra_args]
      remaining arguments, then a return frame (vmbytegen.ml:40-44);
      [ACC n] and [RETURN n] never read past the current segment's frame,
      and the compiler's static stack depth [sz] (vmbytegen.ml) counts a
      frame as 3 words.
    - [rocq_env] is a closure ([Vclos]) whenever ENVACC/RESTART/ACCUMULATE
      run, and [accu] is a closure when it is applied (APPLY*, RETURN with
      [extra_args > 0]).
    - SWITCH is only run on constructor values of the matched inductive
      ([Vint] below [nconst], [Vblock] with tag below [nblock]) or
      accumulators (block entry 0).
    - Accumulators are [Vclos Caccumulate 2 (atom :: args)]; only
      ACCUMULATE builds accumulators with arguments, so the [info] word is
      always [closure_info]. *)
