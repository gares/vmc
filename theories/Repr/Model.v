(** * L3: memory-level model of the Rocq VM

    This is the state that the C interpreter manipulates, described at the
    level of OCaml heap words and blocks, but with logical block identities
    instead of addresses (so that a moving GC can be explained later as a
    renaming of addresses, see [Repr/Types.v]). It is independent of the
    abstract machine (L2): values here are words, not abstract closures.

    The bytecode is a list of 32-bit words [prog]; the code pointer [pc] is an
    index into it. A handler starts with [pc] pointing just after its opcode,
    as in [rocq_interp.c] after [curr_instr = *pc++]. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
Local Open Scope Z_scope.

(** Logical identity of a heap block. *)
Definition blk := positive.

(** A machine word, as stored in a register, on the VM stack or in a field. *)
Inductive word :=
| WInt (n : Z)     (** tagged integer [Val_long n] *)
| WPtr (b : blk)   (** pointer to the first field of heap block [b] *)
| WAtom (t : Z)    (** [Atom(t)]: the statically allocated 0-sized block of tag [t] *)
| WCode (c : Z)    (** code pointer ([Code_val] of a closure): index into [prog] *)
| WRet (c : Z)     (** return address [StoreRA(pc)]: index into [prog] *)
| WInfix (b : blk) (k : Z).
    (** interior pointer to field [k ≠ 0] of heap block [b]: a pointer to a
        function of a block of mutually recursive closures built by
        CLOSUREREC (OCaml's [Infix_tag] pointers, rocq_interp.c:846-875);
        see [ptr_word] *)

Global Instance word_inhabited : Inhabited word := populate (WInt 0).

Lemma fmap_code_inj (l1 l2 : list Z) : WCode <$> l1 = WCode <$> l2 → l1 = l2.
Proof. by elim: l1 l2 => [|x l1 IH] [|y l2] //= [-> /IH ->]. Qed.

(** A pointer to field [k] of block [b]: [WPtr b] for [k = 0], an interior
    pointer otherwise. The result of the pointer arithmetic of CLOSUREREC,
    GRABREC and OFFSETCLOSURE, so that the same address has one word. *)
Definition ptr_word (b : blk) (k : Z) : word := if bool_decide (k = 0) then WPtr b else WInfix b k.

(** The block a word points into. *)
Definition word_blk (w : word) : option blk :=
  match w with WPtr b | WInfix b _ => Some b | _ => None end.

(** A heap block: its tag and its fields; [wosize] is the number of fields. *)
Record block := Block { blk_tag : Z; blk_fields : list word }.

Record state := St {
  st_pc : Z;              (** index into [prog] *)
  st_stack : list word;   (** [sp[0]], [sp[1]], ... up to [rocq_stack_high] *)
  st_accu : word;
  st_env : word;
  st_extra : Z;           (** [rocq_extra_args] *)
  st_heap : gmap blk block;
}.

(** The pseudo-tags of the blocks of primitive arrays (Repr/ModelParray.v):
    an array handle, [Block parray_tag (d :: l)], and the OCaml closure of
    an operation, [Block camlprim_tag [WInt i]]. Their memory is not a
    header and fields (Repr/Types.v, [heap_own]): the handlers read only the
    blocks of a real tag, [ordinary_block]. *)
Definition parray_tag : Z := 256.
Definition camlprim_tag : Z := 257.
Definition ordinary_block (bl : block) : Prop := bl.(blk_tag) < parray_tag.

Global Instance ordinary_block_dec bl : Decision (ordinary_block bl).
Proof. unfold ordinary_block. apply _. Defined.

(** Constants of the OCaml runtime used by the slice. *)
Definition Closure_tag : Z := 247.
Definition Max_young_wosize : Z := 256.

(** [Val_long] and the 64-bit range of tagged integers. *)
Definition tagged_min : Z := - 2 ^ 62.
Definition tagged_max : Z := 2 ^ 62 - 1.

Definition operand (prog : list Z) (i : Z) : option Z :=
  if bool_decide (0 ≤ i) then prog !! Z.to_nat i else None.

(** ** Block-level step relation, one case per handler of the slice.

    [handler prog op σ σ'] says that the body of the handler of [op] in
    [rocq_interp.c], started in state [σ] (opcode already fetched), may end in
    state [σ']. Allocation is non-deterministic in the identity of the new
    block (any [b] not yet in the heap). Handlers that leave the interpreter
    ([STOP]) have no case here. *)

(** Pop the return frame pushed by [APPLYn]/[PUSH_RETADDR]. *)
Definition pop_frame (σ : state) (rest : list word) (c : Z) (e : word) (x : Z) : state :=
  St c rest σ.(st_accu) e x σ.(st_heap).

(** Code pointer and tag of a closure. *)
Definition closure_code (σ : state) (w : word) : option Z :=
  match w with
  | WPtr b =>
      match σ.(st_heap) !! b with
      | Some (Block t (WCode c :: _)) => if bool_decide (t < parray_tag) then Some c else None
      | _ => None
      end
  | WInfix b k =>
      (* a function of a block of mutually recursive closures: its code
         pointer is the field the pointer points to *)
      match σ.(st_heap) !! b with
      | Some bl => if bool_decide (0 < k ∧ ordinary_block bl) then
                     match bl.(blk_fields) !! Z.to_nat k with Some (WCode c) => Some c | _ => None end
                   else None
      | _ => None
      end
  | _ => None
  end.

(** [Code_val(w)]: field [k] of the block [b] that [w] points into. *)
Lemma closure_code_inv σ w c :
  closure_code σ w = Some c → ∃ b k bl, w = ptr_word b k ∧ 0 ≤ k ∧ σ.(st_heap) !! b = Some bl ∧
    bl.(blk_fields) !! Z.to_nat k = Some (WCode c).
Proof.
  rw /closure_code. case: w => // b.
  - case E: (st_heap σ !! b) => [[tg fs0]|] //.
    case: fs0 E => [|w fs] E //. case: w E => // c' E. case_bool_decide => // [[<-]].
    by exists b, 0, (Block tg (WCode c' :: fs)).
  - move=> k. case E: (st_heap σ !! b) => [bl|] //. case_bool_decide as Hk => //.
    case Ef: (blk_fields bl !! Z.to_nat k) => [[]|] // [<-].
    exists b, k, bl. rw /ptr_word bool_decide_false; [lia|]. split_and! => //. lia.
Qed.

(** The block of a closure is ordinary. *)
Lemma closure_code_ordinary σ w c b k bl :
  closure_code σ w = Some c → w = ptr_word b k → σ.(st_heap) !! b = Some bl → ordinary_block bl.
Proof.
  move=> + Hw Hb. subst w. rw /closure_code /ptr_word. case_bool_decide.
  - rw Hb. case: bl Hb => tg [|w fs] //= _. case: w => //= ?. case_bool_decide => //.
  - rw Hb. case_bool_decide => //. naive_solver.
Qed.

Lemma closure_code_inv_o σ w c :
  closure_code σ w = Some c → ∃ b k bl, w = ptr_word b k ∧ 0 ≤ k ∧ σ.(st_heap) !! b = Some bl ∧
    ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c).
Proof.
  move=> H. have [b [k [bl [Hw [Hk [Hb Hf]]]]]] := closure_code_inv _ _ _ H.
  exists b, k, bl. split_and! => //. exact: closure_code_ordinary H Hw Hb.
Qed.

Lemma closure_code_ptr_word σ b k bl c :
  0 ≤ k → σ.(st_heap) !! b = Some bl → ordinary_block bl → bl.(blk_fields) !! Z.to_nat k = Some (WCode c) →
  closure_code σ (ptr_word b k) = Some c.
Proof.
  move=> Hk Hb Ho Hf. rw /ptr_word /closure_code. case_bool_decide as E.
  - subst k. rw Hb. case: bl Hb Ho Hf => tg [|w fs] //= _ Ho [->]. by rw bool_decide_true.
  - rw Hb bool_decide_true; [split=> //; lia|]. by rw Hf.
Qed.

Inductive handler (prog : list Z) : opcode → state → state → Prop :=
(* accu = sp[n] *)
| h_acc_n op n pc stk accu env x h w :
    (op, n) ∈ [(ACC0, 0%nat); (ACC1, 1%nat); (ACC2, 2%nat); (ACC3, 3%nat);
               (ACC4, 4%nat); (ACC5, 5%nat); (ACC6, 6%nat); (ACC7, 7%nat)] →
    stk !! n = Some w →
    handler prog op (St pc stk accu env x h) (St pc stk w env x h)
(* accu = sp[*pc++] *)
| h_acc pc stk accu env x h n w :
    operand prog pc = Some n →
    stk !! Z.to_nat n = Some w → 0 ≤ n →
    handler prog ACC (St pc stk accu env x h) (St (pc + 1) stk w env x h)
(* *--sp = accu *)
| h_push pc stk accu env x h :
    handler prog PUSH (St pc stk accu env x h) (St pc (accu :: stk) accu env x h)
(* MAKEBLOCK1..4 tag: the new block holds accu and the next n-1 stack words *)
| h_makeblock_n op n pc stk accu env x h tag b :
    (op, n) ∈ [(MAKEBLOCK1, 1%nat); (MAKEBLOCK2, 2%nat); (MAKEBLOCK3, 3%nat); (MAKEBLOCK4, 4%nat)] →
    operand prog pc = Some tag → tag < parray_tag →
    (n - 1 ≤ length stk)%nat →
    h !! b = None →
    handler prog op (St pc stk accu env x h)
      (St (pc + 1) (drop (n - 1) stk) (WPtr b) env x
          (<[b := Block tag (accu :: take (n - 1) stk)]> h))
(* MAKEBLOCK wosize tag *)
| h_makeblock_0 pc stk accu env x h tag :
    operand prog pc = Some 0 → operand prog (pc + 1) = Some tag →
    handler prog MAKEBLOCK (St pc stk accu env x h) (St (pc + 2) stk (WAtom tag) env x h)
| h_makeblock pc stk accu env x h wosize tag b :
    operand prog pc = Some wosize → operand prog (pc + 1) = Some tag → tag < parray_tag →
    0 < wosize → (Z.to_nat wosize - 1 ≤ length stk)%nat →
    h !! b = None →
    handler prog MAKEBLOCK (St pc stk accu env x h)
      (St (pc + 2) (drop (Z.to_nat wosize - 1) stk) (WPtr b) env x
          (<[b := Block tag (accu :: take (Z.to_nat wosize - 1) stk)]> h))
(* CLOSURE nvars ofs: if nvars > 0 accu is pushed first; the closure holds
   the code pointer, Val_int(2) and the nvars topmost stack words. *)
| h_closure pc stk accu env x h nvars ofs b :
    operand prog pc = Some nvars → operand prog (pc + 1) = Some ofs →
    0 ≤ nvars →
    let stk' := if bool_decide (0 < nvars) then accu :: stk else stk in
    (Z.to_nat nvars ≤ length stk')%nat →
    h !! b = None →
    handler prog CLOSURE (St pc stk accu env x h)
      (St (pc + 2) (drop (Z.to_nat nvars) stk') (WPtr b) env x
          (<[b := Block Closure_tag (WCode (pc + 1 + ofs) :: WInt 2 :: take (Z.to_nat nvars) stk')]> h))
(* APPLY n: arguments already on the stack *)
| h_apply pc stk accu env x h n c :
    operand prog pc = Some n → closure_code (St pc stk accu env x h) accu = Some c →
    handler prog APPLY (St pc stk accu env x h) (St c stk accu accu (n - 1) h)
(* APPLYk: push a return frame below the k arguments *)
| h_apply_k op k pc stk accu env x h c :
    (op, k) ∈ [(APPLY1, 1%nat); (APPLY2, 2%nat); (APPLY3, 3%nat); (APPLY4, 4%nat)] →
    (k ≤ length stk)%nat →
    closure_code (St pc stk accu env x h) accu = Some c →
    handler prog op (St pc stk accu env x h)
      (St c (take k stk ++ [WRet pc; env; WInt x] ++ drop k stk) accu accu (Z.of_nat k - 1) h)
(* GRAB required *)
| h_grab_enough pc stk accu env x h req :
    operand prog pc = Some req → req ≤ x →
    handler prog GRAB (St pc stk accu env x h) (St (pc + 1) stk accu env (x - req) h)
| h_grab_partial pc stk accu env x h req b c e x' rest :
    operand prog pc = Some req → x < req → 0 ≤ x →
    drop (Z.to_nat (1 + x)) stk = WRet c :: e :: WInt x' :: rest →
    h !! b = None →
    handler prog GRAB (St pc stk accu env x h)
      (St c rest (WPtr b) e x'
          (<[b := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: env :: take (Z.to_nat (1 + x)) stk)]> h))
(* RETURN n *)
| h_return_extra pc stk accu env x h n c :
    operand prog pc = Some n → 0 ≤ n → (Z.to_nat n ≤ length stk)%nat →
    0 < x → closure_code (St pc stk accu env x h) accu = Some c →
    handler prog RETURN (St pc stk accu env x h) (St c (drop (Z.to_nat n) stk) accu accu (x - 1) h)
| h_return pc stk accu env x h n c e x' rest :
    operand prog pc = Some n → 0 ≤ n → x ≤ 0 →
    drop (Z.to_nat n) stk = WRet c :: e :: WInt x' :: rest →
    handler prog RETURN (St pc stk accu env x h) (St c rest accu e x' h)
(* SWITCH sizes: jump table indexed by the tag (blocks) or the integer *)
| h_switch_block pc stk accu env x h sizes b tag fs idx ofs :
    operand prog pc = Some sizes → 0 ≤ sizes → accu = WPtr b → h !! b = Some (Block tag fs) → tag < parray_tag →
    idx = (if bool_decide (tag = Closure_tag) then 0 else tag) →
    operand prog (pc + 1 + Z.shiftr sizes 8 + idx) = Some ofs →
    handler prog SWITCH (St pc stk accu env x h) (St (pc + 1 + ofs) stk accu env x h)
| h_switch_atom pc stk accu env x h sizes tag idx ofs :
    operand prog pc = Some sizes → 0 ≤ sizes → accu = WAtom tag →
    idx = (if bool_decide (tag = Closure_tag) then 0 else tag) →
    operand prog (pc + 1 + Z.shiftr sizes 8 + idx) = Some ofs →
    handler prog SWITCH (St pc stk accu env x h) (St (pc + 1 + ofs) stk accu env x h)
| h_switch_int pc stk accu env x h sizes n ofs :
    operand prog pc = Some sizes → accu = WInt n →
    operand prog (pc + 1 + n) = Some ofs →
    handler prog SWITCH (St pc stk accu env x h) (St (pc + 1 + ofs) stk accu env x h)
(* ACCUMULATE: copy env's block and append extra_args + 1 stack words, then return *)
| h_accumulate pc stk accu env x h be benv b c e x' rest :
    env = WPtr be → h !! be = Some benv → ordinary_block benv → 0 ≤ x →
    drop (Z.to_nat (x + 1)) stk = WRet c :: e :: WInt x' :: rest →
    h !! b = None →
    handler prog ACCUMULATE (St pc stk accu env x h)
      (St c rest (WPtr b) e x'
          (<[b := Block Closure_tag (benv.(blk_fields) ++ take (Z.to_nat (x + 1)) stk)]> h)).

(** One machine step: fetch the opcode at [pc], then run its handler. *)
Definition step (prog : list Z) (σ σ' : state) : Prop :=
  ∃ op, operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
        handler prog op (St (σ.(st_pc) + 1) σ.(st_stack) σ.(st_accu) σ.(st_env)
                            σ.(st_extra) σ.(st_heap)) σ'.

(** [STOP] ends the run with the accumulator as result. *)
Definition final (prog : list Z) (σ : state) (r : word) : Prop :=
  operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number STOP)) ∧ r = σ.(st_accu).

(** The stack after [PUSHACCMANY first size] (with the upstream fix, see
    the handler below): [ws] is [accu :: stk], the stack after
    [sp[size - 1] = accu]; each of the [k = size - 1] iterations of the loop
    [for (i = size - 1; i > 0; --i) sp[i - 1] = sp[first + i]] writes the
    slot just below the ones already written, i.e. pushes the word [first]
    slots below it. *)
Fixpoint pushaccmany_fill (first k : nat) (ws : list word) : list word :=
  match k with
  | O => ws
  | S k => let ws' := pushaccmany_fill first k ws in ws' !!! first :: ws'
  end.

Definition pushaccmany_stk (first size : Z) (a : word) (stk : list word) : list word :=
  pushaccmany_fill (Z.to_nat first) (Z.to_nat size - 1) (a :: stk).
Global Arguments pushaccmany_stk : simpl never.

(** ** Further handlers, needed by the compiler (appended to the slice).

    A separate inductive, so that [handler] and the proofs about it stay as
    they are; [handler_all] and [step_all] cover both. *)
Inductive handler_x (prog : list Z) : opcode → state → state → Prop :=
(* *--sp = accu; accu = sp[n] *)
| hx_pushacc_n op n pc stk accu env x h w :
    (op, n) ∈ [(PUSHACC1, 1%nat); (PUSHACC2, 2%nat); (PUSHACC3, 3%nat); (PUSHACC4, 4%nat);
               (PUSHACC5, 5%nat); (PUSHACC6, 6%nat); (PUSHACC7, 7%nat)] →
    (accu :: stk) !! n = Some w →
    handler_x prog op (St pc stk accu env x h) (St pc (accu :: stk) w env x h)
| hx_pushacc pc stk accu env x h n w :
    operand prog pc = Some n → 0 ≤ n → (accu :: stk) !! Z.to_nat n = Some w →
    handler_x prog PUSHACC (St pc stk accu env x h) (St (pc + 1) (accu :: stk) w env x h)
(* PUSHACCMANY first size, with the upstream fix (rocq-prover/rocq PR #22931,
   c/DISCREPANCIES.md): sp -= size; sp[size-1] = accu; then sp[i-1] =
   sp[first+i] for i = size-1 down to 1 ([pushaccmany_stk]); accu =
   sp[first]. Every slot read is written before, or is a slot of the old
   stack. *)
| hx_pushaccmany pc stk accu env x h first size w :
    operand prog pc = Some first → operand prog (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size → (Z.to_nat first ≤ length stk)%nat →
    pushaccmany_stk first size accu stk !! Z.to_nat first = Some w →
    handler_x prog PUSHACCMANY (St pc stk accu env x h)
      (St (pc + 2) (pushaccmany_stk first size accu stk) w env x h)
(* sp += n *)
| hx_pop pc stk accu env x h n :
    operand prog pc = Some n → 0 ≤ n → (Z.to_nat n ≤ length stk)%nat →
    handler_x prog POP (St pc stk accu env x h) (St (pc + 1) (drop (Z.to_nat n) stk) accu env x h)
(* accu = Field(env, 2 + n) *)
| hx_envacc_n op n pc stk accu env x h be bl w :
    (op, n) ∈ [(ENVACC0, 0%nat); (ENVACC1, 1%nat); (ENVACC2, 2%nat); (ENVACC3, 3%nat)] →
    env = WPtr be → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! (2 + n)%nat = Some w →
    handler_x prog op (St pc stk accu env x h) (St pc stk w env x h)
| hx_envacc pc stk accu env x h n be bl w :
    operand prog pc = Some n → 0 ≤ n →
    env = WPtr be → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! Z.to_nat (2 + n) = Some w →
    handler_x prog ENVACC (St pc stk accu env x h) (St (pc + 1) stk w env x h)
| hx_pushenvacc_n op n pc stk accu env x h be bl w :
    (op, n) ∈ [(PUSHENVACC0, 0%nat); (PUSHENVACC1, 1%nat); (PUSHENVACC2, 2%nat); (PUSHENVACC3, 3%nat)] →
    env = WPtr be → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! (2 + n)%nat = Some w →
    handler_x prog op (St pc stk accu env x h) (St pc (accu :: stk) w env x h)
| hx_pushenvacc pc stk accu env x h n be bl w :
    operand prog pc = Some n → 0 ≤ n →
    env = WPtr be → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! Z.to_nat (2 + n) = Some w →
    handler_x prog PUSHENVACC (St pc stk accu env x h) (St (pc + 1) (accu :: stk) w env x h)
(* PUSH_RETADDR ofs: push the frame (pc + ofs, env, extra_args) *)
| hx_push_retaddr pc stk accu env x h ofs :
    operand prog pc = Some ofs →
    handler_x prog PUSH_RETADDR (St pc stk accu env x h)
      (St (pc + 1) (WRet (pc + ofs) :: env :: WInt x :: stk) accu env 0 h)
(* APPTERM nargs slotsize: keep the nargs arguments, drop the rest of the frame *)
| hx_appterm pc stk accu env x h nargs slot c :
    operand prog pc = Some nargs → operand prog (pc + 1) = Some slot →
    0 ≤ nargs ≤ slot → (Z.to_nat slot ≤ length stk)%nat →
    closure_code (St pc stk accu env x h) accu = Some c →
    handler_x prog APPTERM (St pc stk accu env x h)
      (St c (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) accu accu (x + nargs - 1) h)
| hx_appterm_k op k pc stk accu env x h slot c :
    (op, k) ∈ [(APPTERM1, 1%nat); (APPTERM2, 2%nat); (APPTERM3, 3%nat)] →
    operand prog pc = Some slot → (k ≤ Z.to_nat slot ≤ length stk)%nat →
    closure_code (St pc stk accu env x h) accu = Some c →
    handler_x prog op (St pc stk accu env x h)
      (St c (take k stk ++ drop (Z.to_nat slot) stk) accu accu (x + Z.of_nat k - 1) h)
(* RESTART: push the arguments saved by GRAB, restore its environment *)
| hx_restart pc stk accu env x h be tag f0 f1 e args :
    env = WPtr be → h !! be = Some (Block tag (f0 :: f1 :: e :: args)) →
    tag < parray_tag →
    handler_x prog RESTART (St pc stk accu env x h)
      (St pc (args ++ stk) accu e (x + Z.of_nat (length args)) h)
(* PUSHFIELDS n: push the first n fields of accu *)
| hx_pushfields pc stk accu env x h n b bl :
    operand prog pc = Some n → 0 ≤ n →
    accu = WPtr b → h !! b = Some bl → ordinary_block bl → (Z.to_nat n ≤ length bl.(blk_fields))%nat →
    handler_x prog PUSHFIELDS (St pc stk accu env x h)
      (St (pc + 1) (take (Z.to_nat n) bl.(blk_fields) ++ stk) accu env x h)
(* accu = Field(accu, n) *)
| hx_getfield_n op n pc stk accu env x h b bl w :
    (op, n) ∈ [(GETFIELD0, 0%nat); (GETFIELD1, 1%nat)] →
    accu = WPtr b → h !! b = Some bl → ordinary_block bl → bl.(blk_fields) !! n = Some w →
    handler_x prog op (St pc stk accu env x h) (St pc stk w env x h)
| hx_getfield pc stk accu env x h n b bl w :
    operand prog pc = Some n → 0 ≤ n →
    accu = WPtr b → h !! b = Some bl → ordinary_block bl → bl.(blk_fields) !! Z.to_nat n = Some w →
    handler_x prog GETFIELD (St pc stk accu env x h) (St (pc + 1) stk w env x h)
(* integer constants *)
| hx_const_n op n pc stk accu env x h :
    (op, n) ∈ [(CONST0, 0); (CONST1, 1); (CONST2, 2); (CONST3, 3)] →
    handler_x prog op (St pc stk accu env x h) (St pc stk (WInt n) env x h)
| hx_pushconst_n op n pc stk accu env x h :
    (op, n) ∈ [(PUSHCONST0, 0); (PUSHCONST1, 1); (PUSHCONST2, 2); (PUSHCONST3, 3)] →
    handler_x prog op (St pc stk accu env x h) (St pc (accu :: stk) (WInt n) env x h)
| hx_constint pc stk accu env x h n :
    operand prog pc = Some n →
    handler_x prog CONSTINT (St pc stk accu env x h) (St (pc + 1) stk (WInt n) env x h)
| hx_pushconstint pc stk accu env x h n :
    operand prog pc = Some n →
    handler_x prog PUSHCONSTINT (St pc stk accu env x h) (St (pc + 1) (accu :: stk) (WInt n) env x h).

Lemma handler_heap_sub prog op σ σ' : handler prog op σ σ' → st_heap σ ⊆ st_heap σ'.
Proof. case=> /= *; try reflexivity; by apply: insert_subseteq. Qed.

Lemma handler_x_heap_sub prog op σ σ' : handler_x prog op σ σ' → st_heap σ ⊆ st_heap σ'.
Proof. case=> /= *; reflexivity. Qed.

Definition handler_all (prog : list Z) (op : opcode) (σ σ' : state) : Prop :=
  handler prog op σ σ' ∨ handler_x prog op σ σ'.

Definition step_all (prog : list Z) (σ σ' : state) : Prop :=
  ∃ op, operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
        handler_all prog op (St (σ.(st_pc) + 1) σ.(st_stack) σ.(st_accu) σ.(st_env)
                                σ.(st_extra) σ.(st_heap)) σ'.

(** ** Garbage collection

    An allocation, and the signal check of [check_stack], may run the
    collector: the heap is then restricted to a set of blocks [R] that
    contains the blocks of the roots and is closed under the fields
    (pointers and interior pointers alike: the collector moves a block of
    mutually recursive closures as a whole). Words
    are logical, so no renaming is involved (moving is in the address map of
    [Repr/Types.v]). [Repr/GC.v] uses the same restriction. *)
Definition roots_in (R : gset blk) (ws : list word) : Prop :=
  ∀ w b, w ∈ ws → word_blk w = Some b → b ∈ R.

Definition heap_closed (h : gmap blk block) (R : gset blk) : Prop :=
  ∀ b bl w b', b ∈ R → h !! b = Some bl → w ∈ bl.(blk_fields) → word_blk w = Some b' → b' ∈ R.

(** [h'] is what is left of [h] after a collection with roots [ws]. *)
Definition collect (ws : list word) (h h' : gmap blk block) : Prop :=
  ∃ R, roots_in R ws ∧ heap_closed h R ∧ h' = filter (λ kv, kv.1 ∈ R) h.

Lemma roots_in_app R ws1 ws2 : roots_in R (ws1 ++ ws2) ↔ roots_in R ws1 ∧ roots_in R ws2.
Proof.
  split.
  - move=> H; split=> w b Hw Hb; apply: (H w) => //; apply elem_of_app; by [left|right].
  - move=> [H1 H2] w b /elem_of_app [Hw|Hw] Hb; [exact: H1 Hw Hb | exact: H2 Hw Hb].
Qed.

Lemma roots_in_inter R1 R2 ws : roots_in R1 ws → roots_in R2 ws → roots_in (R1 ∩ R2) ws.
Proof. move=> H1 H2 w b Hw Hb. apply elem_of_intersection. split; [exact: H1 Hw Hb | exact: H2 Hw Hb]. Qed.

(** A collection keeps the blocks of the roots. *)
Lemma collect_root_word ws h h2 w b : collect ws h h2 → w ∈ ws → word_blk w = Some b → h2 !! b = h !! b.
Proof.
  move=> [R [HR [_ ->]]] Hw Hb. have ? := HR w b Hw Hb.
  case E: (h !! b) => [bl|].
  - apply map_lookup_filter_Some. split; [done|]. done.
  - apply map_lookup_filter_None. by left.
Qed.

Lemma collect_root ws h h2 b : collect ws h h2 → WPtr b ∈ ws → h2 !! b = h !! b.
Proof. move=> Hc Hb. exact: collect_root_word Hc Hb eq_refl. Qed.

(** A collection whose roots contain those of [ws'], up to immediates. *)
Lemma collect_imm ws ws' h h' :
  collect ws h h' → (∀ w b, w ∈ ws' → word_blk w = Some b → w ∈ ws) → collect ws' h h'.
Proof.
  move=> [R [HR [Hc ->]]] Hsub. exists R. split_and! => //. move=> w b Hw Hb. apply: (HR w b) => //.
  exact: Hsub Hw Hb.
Qed.

(** Roots given in another order or with repetitions. *)
Lemma collect_sub ws ws' h h' :
  collect ws h h' → (∀ w, w ∈ ws' → w ∈ ws) → collect ws' h h'.
Proof.
  move=> [R [HR [Hc ->]]] Hsub. exists R. split_and! => //. move=> w b Hw. apply: HR. by apply: Hsub.
Qed.

(** A collection that frees nothing. *)
Lemma collect_id ws h : collect ws h h.
Proof.
  exists (dom h ∪ list_to_set (omap word_blk (ws ++ (map_to_list h ≫= λ kv, blk_fields kv.2)))).
  split_and!.
  - move=> w b Hw Hb. apply elem_of_union_r, elem_of_list_to_set, list_elem_of_omap.
    exists w. split=> //. apply elem_of_app. by left.
  - move=> b bl w b' _ Hbl Hw Hb'. apply elem_of_union_r, elem_of_list_to_set, list_elem_of_omap.
    exists w. split=> //. apply elem_of_app. right. apply list_elem_of_bind.
    exists (b, bl). split=> //. exact/elem_of_map_to_list.
  - symmetry. apply map_filter_id => b bl Hb /=. apply elem_of_union_l, elem_of_dom. by eexists.
Qed.

Definition st_roots (σ : state) : list word := σ.(st_accu) :: σ.(st_env) :: σ.(st_stack).

Definition with_heap (σ : state) (h : gmap blk block) : state :=
  St σ.(st_pc) σ.(st_stack) σ.(st_accu) σ.(st_env) σ.(st_extra) h.

(** A collection in state [σ]. *)
Definition gc_step (σ σ' : state) : Prop :=
  collect (st_roots σ) σ.(st_heap) σ'.(st_heap) ∧ σ' = with_heap σ σ'.(st_heap).

(** A step of the interpreter: a handler or a collection. *)
Definition vm_step (prog : list Z) (σ σ' : state) : Prop :=
  step_all prog σ σ' ∨ gc_step σ σ'.

(** ** Fixpoints (CLOSUREREC, GRABREC, OFFSETCLOSURE0..n and the environment
      accesses through interior pointers)

    The block built by CLOSUREREC for [n] mutually recursive functions
    (rocq_interp.c:846-875, vmbytegen.ml:46-57) has [3n + nvars] fields:
    [C0 | info0 | infix_hdr 1 | C1 | info1 | ... | infix_hdr (n-1) | Cn-1 |
     info(n-1) | fv0 .. fv(nvars-1) | type vector]: field [3j] is the code
    pointer of function [j], field [3j + 1] its info word
    [Val_int((n - j) * 3 - 1)] (the offset from its code pointer to the free
    variables, plus 2), field [3j - 1] ([j > 0]) the [Infix_tag] header
    [Make_header(3j, Infix_tag, 0)], whose wosize [3j] is the offset of
    function [j] in the block. A pointer to function [j] is [ptr_word b (3j)].
    The header is an odd number, i.e. a tagged integer [WInt]. *)
Definition Infix_tag : Z := 249.
Definition Atom_fix_tag : Z := 4.

(** [Make_header(3j, Infix_tag, 0) = 3j * 1024 + 249 = 2 * infix_hdr j + 1]. *)
Definition infix_hdr (j : Z) : Z := 1536 * j + 124.

(** Field [a] of the functions part of the block, for the code pointers [cs]. *)
Definition rec_word (n : Z) (cs : list Z) (a : nat) : word :=
  match (a mod 3)%nat with
  | 0%nat => WCode (cs !!! (a / 3)%nat)
  | 1%nat => WInt ((n - Z.of_nat (a / 3)) * 3 - 1)
  | _ => WInt (infix_hdr (Z.of_nat (a / 3) + 1))
  end.

(** The [3n - 1] fields of the functions of the block. *)
Definition rec_funs (cs : list Z) : list word :=
  rec_word (Z.of_nat (length cs)) cs <$> seq 0 (3 * length cs - 1).

(** The label tables of CLOSUREREC: [pc + pc[j]] for the table at [p]. *)
Definition lbl_at (prog : list Z) (p : Z) (j : nat) : Z := p + prog !!! Z.to_nat (p + Z.of_nat j).
Definition lbls_at (prog : list Z) (p : Z) (n : nat) : list Z := lbl_at prog p <$> seq 0 n.

Lemma lbl_at_val prog p k idx y :
  prog !! idx = Some y → 0 ≤ p → idx = (Z.to_nat p + k)%nat → lbl_at prog p k = p + y.
Proof.
  move=> Hy Hp Ei. rw /lbl_at. have -> : Z.to_nat (p + Z.of_nat k) = idx by lia.
  by rw list_lookup_total_alt Hy.
Qed.

Lemma length_lbls_at prog p n : length (lbls_at prog p n) = n.
Proof. by rw /lbls_at length_fmap length_seq. Qed.

Lemma lbls_at_lookup prog p n k : (k < n)%nat → lbls_at prog p n !! k = Some (lbl_at prog p k).
Proof. move=> Hk. by rw /lbls_at list_lookup_fmap lookup_seq_lt. Qed.

Lemma lbls_at_lookup_total prog p n k : (k < n)%nat → lbls_at prog p n !!! k = lbl_at prog p k.
Proof. move=> Hk. by rw list_lookup_total_alt lbls_at_lookup. Qed.

(** [Is_accu(w)] of GRABREC (rocq_interp.c:222: [Is_block(w) &&
    Tag_val(w) == Closure_tag]) on the words it is used on: an integer is
    not a block; a pointer is an accumulator if its block has
    [Closure_tag]. Static atoms and interior pointers are not covered (the
    recursive argument of a fixpoint is a value of an inductive type: an
    integer, a block, or an accumulator). *)
Definition is_accu_word (h : gmap blk block) (w : word) : option bool :=
  match w with
  | WInt _ => Some false
  | WPtr b => (λ bl, bool_decide (bl.(blk_tag) = Closure_tag)) <$> h !! b
  | _ => None
  end.

Lemma is_accu_word_collect ws h h' w : collect ws h h' → w ∈ ws → is_accu_word h' w = is_accu_word h w.
Proof. case: w => //= b Hc Hw. by rw (collect_root _ _ _ _ Hc Hw). Qed.

Lemma ptr_word_inj b k b' k' : ptr_word b k = ptr_word b' k' → b = b' ∧ k = k'.
Proof. rw /ptr_word. by do 2 case_bool_decide => //; [move=> [->]|move=> [-> ->]]; subst. Qed.

Lemma word_blk_ptr_word b k : word_blk (ptr_word b k) = Some b.
Proof. rw /ptr_word. by case_bool_decide. Qed.

Lemma length_rec_funs cs : length (rec_funs cs) = (3 * length cs - 1)%nat.
Proof. by rw /rec_funs length_fmap length_seq. Qed.

Lemma rec_funs_lookup cs a :
  (a < 3 * length cs - 1)%nat → rec_funs cs !! a = Some (rec_word (Z.of_nat (length cs)) cs a).
Proof. move=> Ha. rw /rec_funs list_lookup_fmap lookup_seq_lt //. Qed.

(** The code pointer of function [j]. *)
Lemma rec_funs_code cs ws j :
  (j < length cs)%nat → (rec_funs cs ++ ws) !! (3 * j)%nat = Some (WCode (cs !!! j)).
Proof.
  move=> Hj. have Hl : (3 * j < length (rec_funs cs))%nat by rw length_rec_funs; lia.
  rw lookup_app_l // rec_funs_lookup; [lia|]. rw /rec_word.
  have -> : ((3 * j) mod 3 = 0)%nat by rw Nat.mul_comm Nat.Div0.mod_mul.
  by rw Nat.mul_comm Nat.div_mul.
Qed.

(** The info word of function [j]. *)
Lemma rec_funs_info cs ws j :
  (j < length cs)%nat →
  (rec_funs cs ++ ws) !! (3 * j + 1)%nat = Some (WInt ((Z.of_nat (length cs) - Z.of_nat j) * 3 - 1)).
Proof.
  move=> Hj. have Hl : (3 * j + 1 < length (rec_funs cs))%nat by rw length_rec_funs; lia.
  rw lookup_app_l // rec_funs_lookup; [lia|]. rw /rec_word.
  have -> : ((3 * j + 1) mod 3 = 1)%nat.
  { rw Nat.add_comm Nat.mul_comm Nat.Div0.mod_add. done. }
  have -> : ((3 * j + 1) / 3 = j)%nat.
  { rw Nat.add_comm Nat.mul_comm Nat.div_add //. }
  done.
Qed.

(** ** Conditions of the C code beyond the handler relation

    What the C handler needs besides the premises of [handler]/[handler_x]:
    the absence of undefined behaviour in Caesium (overflows, out-of-range
    conversions and pointer arithmetic) and the limits of the OCaml runtime
    (tags below 256; every handler that allocates checks the size against
    [Max_young_wosize] itself, GRAB and CLOSURE since rocq-prover/rocq PR
    #22793, c/DISCREPANCIES.md rows 138-139). Stated for the
    state after the opcode fetch ([st_pc] at the first operand). *)
Definition c_ok (prog : list Z) (op : opcode) (σ : state) : Prop :=
  let pc := σ.(st_pc) in
  let len := Z.of_nat (length prog) in
  let x := σ.(st_extra) in
  match op with
  | MAKEBLOCK1 | MAKEBLOCK2 | MAKEBLOCK3 | MAKEBLOCK4 =>
      ∀ tag, operand prog pc = Some tag → 0 ≤ tag < 256
  | MAKEBLOCK => ∀ tag, operand prog (pc + 1) = Some tag → 0 ≤ tag < 256
  | APPLY => ∀ n, operand prog pc = Some n → 0 < n
  | APPLY1 | APPLY2 | APPLY3 | APPLY4 => 0 ≤ x ≤ tagged_max
  (* [rocq_extra_args -= required] in a [long] *)
  | GRAB => 2 ≤ pc ∧ 0 ≤ x ≤ tagged_max
  (* [int] local: [2 + nvars] *)
  | CLOSURE => ∀ nvars ofs, operand prog pc = Some nvars → operand prog (pc + 1) = Some ofs →
      2 + nvars < 2 ^ 31 ∧ 0 ≤ pc + 1 + ofs ≤ len
  | SWITCH => (∀ sizes, operand prog pc = Some sizes → 0 ≤ sizes) ∧
      (∀ t, σ.(st_accu) ≠ WAtom t) ∧
      (∀ b tag fs, σ.(st_accu) = WPtr b → σ.(st_heap) !! b = Some (Block tag fs) → 0 ≤ tag < 256) ∧
      (∀ σ', handler prog SWITCH σ σ' → 0 ≤ σ'.(st_pc) ≤ len)
  (* handlers of vm_ext.c *)
  | PUSH_RETADDR => 0 ≤ x ≤ tagged_max ∧ ∀ ofs, operand prog pc = Some ofs → 0 ≤ pc + ofs ≤ len
  | CONSTINT | PUSHCONSTINT => ∀ n, operand prog pc = Some n → 0 ≤ n
  (* [CHECK_STACK(size)] passes [size + Rocq_stack_threshold / sizeof(value)]
     to [realloc_rocq_stack] as an unsigned size *)
  | ENSURESTACKCAPACITY => ∀ n, operand prog pc = Some n → 0 ≤ n
  | APPTERM | APPTERM1 | APPTERM2 | APPTERM3 => 0 ≤ x ≤ tagged_max
  | ENVACC | PUSHENVACC => ∀ n, operand prog pc = Some n → 2 + n < 2 ^ 31
  | PUSHACC => ∀ n, operand prog pc = Some n → 1 ≤ n
  (* [int] locals: [num_args = Wosize_val(env) - 3] and [i + 3], resp.
     [first + i]; [rocq_extra_args += num_args] *)
  | RESTART => 0 ≤ x ≤ tagged_max ∧
      ∀ be bl, σ.(st_env) = WPtr be → σ.(st_heap) !! be = Some bl →
        Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31
  | PUSHACCMANY => ∀ first size, operand prog pc = Some first → operand prog (pc + 1) = Some size →
      first + size ≤ 2 ^ 31
  (* handlers of handler_y (vm_ext.c) *)
  (* [int] locals: [first += 2] and [first + i] *)
  | PUSHENVACCMANY => ∀ first size, operand prog pc = Some first → operand prog (pc + 1) = Some size →
      first + size + 2 ≤ 2 ^ 31
  (* the labels [typlbl = pc + *pc] and [swlbl] point into the bytecode;
     the [int] index [i + 5] of the stack copy; the atom of the
     accumulator is a heap block, not a static [Atom(t)] (the C reads its
     tag with [Tag_val], which for an atom would read the atom table), with
     a tag below 256 (the byte read by [Tag_val]) *)
  | MAKESWITCHBLOCK =>
      (∀ tofs sofs sz, operand prog pc = Some tofs → operand prog (pc + 1) = Some sofs →
         operand prog (pc + 3) = Some sz →
         0 ≤ pc + tofs ≤ len ∧ 0 ≤ pc + 1 + sofs ≤ len ∧ sz + 5 ≤ 2 ^ 31) ∧
      (∀ bm tm fm atom, σ.(st_accu) = WPtr bm → σ.(st_heap) !! bm = Some (Block tm fm) →
         fm !! 2%nat = Some atom →
         ∃ b t fs, atom = WPtr b ∧ σ.(st_heap) !! b = Some (Block t fs) ∧ 0 ≤ t < 256)
  (* handlers of the fixpoints (handler_y) *)
  (* [int] locals: [nfuncs * 3 + nvars] (and the info words and offsets
     below it); the labels [pc + pc[i]] point into the bytecode *)
  | CLOSUREREC => ∀ nf nv st, operand prog pc = Some nf → operand prog (pc + 1) = Some nv →
      operand prog (pc + 2) = Some st →
      nf * 3 + nv < 2 ^ 31 ∧
      ∀ j, (j < Z.to_nat nf)%nat →
        0 ≤ lbl_at prog (pc + 3) j ≤ len ∧ 0 ≤ lbl_at prog (pc + 3 + nf) j ≤ len
  (* [rocq_extra_args] in a [long]; the code pointer [pc - 3] of the partial
     application and the RESTART skipped by [pc++] are in the bytecode; the
     [int] [rec_pos + 3]; [Is_accu] reads the tag of the block of the
     recursive argument (a header byte), which is there, and read, only if
     [rec_pos <= rocq_extra_args] *)
  | GRABREC => 2 ≤ pc ∧ pc + 2 ≤ len ∧ 0 ≤ x ≤ tagged_max ∧
      (∀ rp, operand prog pc = Some rp → rp + 3 < 2 ^ 31) ∧
      (∀ rp b tag fs, operand prog pc = Some rp → 0 ≤ rp → rp ≤ x →
         σ.(st_stack) !! Z.to_nat rp = Some (WPtr b) →
         σ.(st_heap) !! b = Some (Block tag fs) → 0 ≤ tag < 256)
  (* the [int] [*pc * 3] *)
  | OFFSETCLOSURE | PUSHOFFSETCLOSURE => ∀ n, operand prog pc = Some n → - 2 ^ 31 < 3 * n < 2 ^ 31
  (* [sz = rocq_extra_args + 4] in an [mlsize_t] *)
  | MAKEACCU => 0 ≤ x ≤ tagged_max
  (* [Is_accu(accu)] reads the tag of the block [accu] points to (a header
     byte); on an accumulator, the atom [Field(accu, 2)] is a heap block,
     not a static [Atom(t)] (the C reads its tag with [Tag_val]), with a
     tag below 256 (as MAKESWITCHBLOCK) *)
  | PROJ =>
      (∀ b bl, σ.(st_accu) = WPtr b → σ.(st_heap) !! b = Some bl → 0 ≤ bl.(blk_tag) < 256) ∧
      (∀ bm fm atom, σ.(st_accu) = WPtr bm → σ.(st_heap) !! bm = Some (Block Closure_tag fm) →
         fm !! 2%nat = Some atom →
         ∃ b t fs, atom = WPtr b ∧ σ.(st_heap) !! b = Some (Block t fs) ∧ 0 ≤ t < 256)
  | _ => True
  end.

(** ** Handler lemmas in the shape used by the C specifications *)
Lemma operand_lookup (prog : list Z) i n : 0 ≤ i → prog !! Z.to_nat i = Some n → operand prog i = Some n.
Proof. rw /operand => ? ?. by rw bool_decide_true. Qed.

Lemma operand_inv prog i n : operand prog i = Some n → 0 ≤ i ∧ prog !! Z.to_nat i = Some n.
Proof. rw /operand. by case_bool_decide. Qed.
(** [done], also from the lookup in the bytecode to [operand]. *)
Ltac operand_done := first [done | eapply operand_lookup; eassumption].

Section lemmas.
  Context (prog : list Z).

  Lemma handler_acc_n op n pc stk a e x h w :
    (op, n) ∈ [(ACC0, 0%nat); (ACC1, 1%nat); (ACC2, 2%nat); (ACC3, 3%nat);
               (ACC4, 4%nat); (ACC5, 5%nat); (ACC6, 6%nat); (ACC7, 7%nat)] →
    stk !! n = Some w →
    handler prog op (St pc stk a e x h) (St pc stk w e x h).
  Proof. apply h_acc_n. Qed.

  Lemma handler_acc pc stk a e x h n w :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → stk !! Z.to_nat n = Some w →
    handler prog ACC (St pc stk a e x h) (St (pc + 1) stk w e x h).
  Proof. move=> ????. apply: (h_acc _ _ _ _ _ _ _ n) => //. by apply operand_lookup. Qed.

  Lemma handler_push pc stk a e x h :
    handler prog PUSH (St pc stk a e x h) (St pc (a :: stk) a e x h).
  Proof. apply h_push. Qed.

  Lemma handler_makeblock_n op ws pc stk a e x h tag b :
    (op, S (length ws)) ∈ [(MAKEBLOCK1, 1%nat); (MAKEBLOCK2, 2%nat); (MAKEBLOCK3, 3%nat); (MAKEBLOCK4, 4%nat)] →
    0 ≤ pc → prog !! Z.to_nat pc = Some tag → tag < parray_tag → h !! b = None →
    handler prog op (St pc (ws ++ stk) a e x h)
      (St (pc + 1) stk (WPtr b) e x (<[b := Block tag (a :: ws)]> h)).
  Proof.
    move=> Hop ????.
    have := h_makeblock_n prog op (S (length ws)) pc (ws ++ stk) a e x h tag b Hop.
    rw /= Nat.sub_0_r drop_app_length take_app_length. apply => //.
    - by apply operand_lookup.
    - rw length_app. lia.
  Qed.

  Lemma handler_apply pc stk b e x h n tg c fs :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → h !! b = Some (Block tg (WCode c :: fs)) → tg < parray_tag →
    handler prog APPLY (St pc stk (WPtr b) e x h) (St c stk (WPtr b) (WPtr b) (n - 1) h).
  Proof. move=> ? ? Hb ?. apply: h_apply; [by apply operand_lookup|by rw /closure_code /= Hb bool_decide_true]. Qed.

  Lemma handler_apply_k op ws pc stk b e x h tg c fs :
    (op, length ws) ∈ [(APPLY1, 1%nat); (APPLY2, 2%nat); (APPLY3, 3%nat); (APPLY4, 4%nat)] →
    h !! b = Some (Block tg (WCode c :: fs)) → tg < parray_tag →
    handler prog op (St pc (ws ++ stk) (WPtr b) e x h)
      (St c (ws ++ [WRet pc; e; WInt x] ++ stk) (WPtr b) (WPtr b) (Z.of_nat (length ws) - 1) h).
  Proof.
    move=> Hop Hb ?. have := h_apply_k prog op (length ws) pc (ws ++ stk) (WPtr b) e x h c Hop.
    rw take_app_length drop_app_length. apply; [rw length_app; lia|by rw /closure_code /= Hb bool_decide_true].
  Qed.

  Lemma handler_return_extra pc stk b e x h n tg c fs :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → (Z.to_nat n ≤ length stk)%nat → 0 < x →
    h !! b = Some (Block tg (WCode c :: fs)) → tg < parray_tag →
    handler prog RETURN (St pc stk (WPtr b) e x h)
      (St c (drop (Z.to_nat n) stk) (WPtr b) (WPtr b) (x - 1) h).
  Proof.
    move=> ? ? ? ? ? Hb ?. apply: h_return_extra => //; [by apply operand_lookup|by rw /closure_code /= Hb bool_decide_true].
  Qed.

  Lemma handler_return pc stk a e x h n c e' x' rest :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → x ≤ 0 →
    drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest →
    handler prog RETURN (St pc stk a e x h) (St c rest a e' x' h).
  Proof. move=> ? ? ? ? ?. apply: h_return => //. by apply operand_lookup. Qed.

  (** The stack after [RETURN] (both cases), as the C spec states it. *)
  Definition ret_stack (pc x : Z) (stk : list word) : list word :=
    drop (Z.to_nat (prog !!! Z.to_nat pc) + (if bool_decide (0 < x)%Z then 0 else 3))%nat stk.

  Lemma handler_return_extra' pc stk b e x h n tg c fs :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → (Z.to_nat n ≤ length stk)%nat → 0 < x →
    h !! b = Some (Block tg (WCode c :: fs)) → tg < parray_tag →
    handler prog RETURN (St pc stk (WPtr b) e x h)
      (St c (ret_stack pc x stk) (WPtr b) (WPtr b) (x - 1) h).
  Proof.
    move=> ? Hn ? ? ? ? ?. rw /ret_stack bool_decide_true // list_lookup_total_alt Hn /= Nat.add_0_r.
    exact: handler_return_extra.
  Qed.

  Lemma handler_return' pc stk a e x h n c e' x' rest :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → x ≤ 0 →
    drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest →
    handler prog RETURN (St pc stk a e x h) (St c (ret_stack pc x stk) a e' x' h).
  Proof.
    move=> ? Hn ? ? Hd. rw /ret_stack bool_decide_false; [lia|].
    rw list_lookup_total_alt Hn /= -drop_drop Hd /=. exact: handler_return.
  Qed.
End lemmas.

(** ** The remaining handlers of the first part: MAKESWITCHBLOCK, BRANCH,
      PUSHENVACCMANY, ENSURESTACKCAPACITY, and GETGLOBAL, PUSHGETGLOBAL
      (the global constants of sorts and inductive types)

    A third inductive [handler_y], so that [handler], [handler_x] and every
    relation built on them stay as they are; [handler_full], [step_full],
    [gc_step_full] and [vm_step_full] cover all three.

    MAKESWITCHBLOCK reads two things the L3 state does not hold (GETGLOBAL
    and PUSHGETGLOBAL read the first, MAKEACCU the second root of [gdp]):
    - [gdp], the two arguments of [rocq_interprete] rooted by
      [CAMLparam2(rocq_atom_tbl, rocq_global_data)] (rocq_interp.c:288-291),
      an [iroots]: [ir_gdata gdp], the word [rocq_global_data], a pointer
      to the block of the global data, read with
      [Field(rocq_global_data, annot)] (rocq_interp.c:1278); and
      [ir_atoms gdp], the word [rocq_atom_tbl], a pointer to the atom table
      (the OCaml array [get_atom_rel ()], vmvalues.ml:528-556), read by
      MAKEACCU with [Field(rocq_atom_tbl, *pc)] (rocq_interp.c:1386). Being
      [CAMLparam] roots, both are roots of the collections of the full
      machine ([gc_step_full]) and of those inside the handlers;
    - [acc], the code pointer [accumulate] (rocq_fix_code.c:55-56), stored in
      the accumulator it builds (rocq_interp.c:1316: [Code_val(block) =
      accumulate]); L3 words have no separate kind for it (see [acc_pc] in
      Refine/Repr.v).
    Both are parameters of the new relations, fixed for a whole run, as they
    are in the C code. *)

(** Tags of rocq_values.h:19-28 and of OCaml's mlvalues.h. *)
Definition Default_tag : Z := 0.
Definition Abstract_tag : Z := 251.
Definition Atom_proj_tag : Z := 3.
Definition Atom_switch_tag : Z := 5.
Definition Atom_cofix_tag : Z := 6.
Definition Atom_cofixevaluated_tag : Z := 7.

(** [Tag_val(w)]: the tag of a heap block, or of a static atom. *)
Definition word_tag (h : gmap blk block) (w : word) : option Z :=
  match w with
  | WPtr b => blk_tag <$> h !! b
  | WAtom t => Some t
  | _ => None
  end.

(** Where the saved stack of MAKESWITCHBLOCK starts, given
    [Field(annot, 1)]: [Is_tailrec_switch(annot)] is the word comparison
    [Field(annot, 1) == Val_true] (rocq_values.h:31); then the words are
    [sp[i+2]] (on top of the stack once the C code has pushed [accu] and
    [annot]), otherwise [sp[i+5]] (below the frame pushed by PUSH_RETADDR). *)
Definition saved_ofs (f1 : word) : nat :=
  match f1 with WInt n => if Z.eqb n 1 then 0%nat else 3%nat | _ => 3%nat end.

(** The block saving the stack (rocq_interp.c:1279-1295), built from the
    stack [stk] the handler starts with and the annotation [a]: for
    [sz = 0] the static [Atom(0)], otherwise a fresh block of tag
    [Default_tag] holding [sz] stack words ([Rocq_alloc_small] or
    [caml_alloc_shr]: the same logical block). *)
Inductive save_stack (h : gmap blk block) (a : word) (stk : list word) :
    nat → word → gmap blk block → Prop :=
| ss_atom : save_stack h a stk 0 (WAtom 0) h
| ss_block sz ba abl f1 bs :
    (0 < sz)%nat → a = WPtr ba → h !! ba = Some abl → ordinary_block abl → abl.(blk_fields) !! 1%nat = Some f1 →
    (saved_ofs f1 + sz ≤ length stk)%nat → h !! bs = None →
    save_stack h a stk sz (WPtr bs)
      (<[bs := Block Default_tag (take sz (drop (saved_ofs f1) stk))]> h).

Lemma save_stack_sub h a stk n sv h1 : save_stack h a stk n sv h1 → h ⊆ h1.
Proof. case=> [|*]; [reflexivity|by apply: insert_subseteq]. Qed.

(** The [CAMLparam] roots of [rocq_interprete] that the handlers read:
    [rocq_global_data] and [rocq_atom_tbl], fixed for a run. *)
Record iroots := IRoots { ir_gdata : word; ir_atoms : word }.

(** The roots they add to those of a state. *)
Definition ir_list (g : iroots) : list word := [ir_gdata g; ir_atoms g].

Inductive handler_y (prog : list Z) (acc : Z) (gdp : iroots) : opcode → state → state → Prop :=
(* MAKESWITCHBLOCK typlbl swlbl annot sz, default case (rocq_interp.c:1264-1323):
   accu is an accumulator whose atom [Field(accu, 2)] is neither a cofix nor
   an evaluated cofix (those cases, rocq_interp.c:1232-1263, are outside the fragment). The C
   pushes and pops balance: the stack is unchanged. The new blocks: the
   saved stack (see [save_stack]), the wrappers of typlbl and swlbl, the
   zipper [typlbl | swlbl | annot | saved stack | env], the atom
   [ATOM_SWITCH_TAG | accu | zipper] and the accumulator
   [Closure_tag | accumulate | Val_int(2) | atom].
   Deviation: the C code may run a collection at each of its allocations;
   here they are atomic (fresh, distinct blocks), and collections are
   separate steps ([gc_step_full]). A collection between two allocations
   keeps the new blocks (all reachable from the stack or [accu]) and, of the
   old ones, a closed set containing the initial roots, so it is a
   collection before the handler. *)
| hy_makeswitchblock pc stk accu env x h tofs sofs annot sz bm tm fm atom t bg gbl a sv h1
    bt bw bz ba bc :
    operand prog pc = Some tofs → operand prog (pc + 1) = Some sofs →
    operand prog (pc + 2) = Some annot → operand prog (pc + 3) = Some sz →
    0 ≤ annot → 0 ≤ sz →
    accu = WPtr bm → h !! bm = Some (Block tm fm) → tm < parray_tag → fm !! 2%nat = Some atom →
    word_tag h atom = Some t → t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat annot = Some a →
    save_stack h a stk (Z.to_nat sz) sv h1 →
    NoDup [bt; bw; bz; ba; bc] → Forall (λ b, h1 !! b = None) [bt; bw; bz; ba; bc] →
    handler_y prog acc gdp MAKESWITCHBLOCK (St pc stk accu env x h)
      (St (pc + 4) stk (WPtr bc) env x
         (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]>
          (<[ba := Block Atom_switch_tag [accu; WPtr bz]]>
           (<[bz := Block Default_tag [WPtr bt; WPtr bw; a; sv; env]]>
            (<[bw := Block Abstract_tag [WCode (pc + 1 + sofs)]]>
             (<[bt := Block Abstract_tag [WCode (pc + tofs)]]> h1))))))
(* BRANCH ofs: pc += *pc (rocq_interp.c:1365-1371) *)
| hy_branch pc stk accu env x h ofs :
    operand prog pc = Some ofs →
    handler_y prog acc gdp BRANCH (St pc stk accu env x h) (St (pc + ofs) stk accu env x h)
(* PUSHENVACCMANY first size (rocq_interp.c:496-507): push the size-1 fields
   Field(env, first+3) .. Field(env, first+size+1), then accu; then
   accu = Field(env, first+2). As for PUSHACCMANY, size = 0 (which writes
   sp[-1]) is excluded. *)
| hy_pushenvaccmany pc stk accu env x h first size be bl w :
    operand prog pc = Some first → operand prog (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size →
    env = WPtr be → h !! be = Some bl → ordinary_block bl →
    bl.(blk_fields) !! Z.to_nat (first + 2) = Some w →
    (Z.to_nat (first + 2 + size) ≤ length bl.(blk_fields))%nat →
    handler_y prog acc gdp PUSHENVACCMANY (St pc stk accu env x h)
      (St (pc + 2) (take (Z.to_nat size - 1) (drop (Z.to_nat (first + 3)) bl.(blk_fields)) ++
                    accu :: stk) w env x h)
(* ENSURESTACKCAPACITY size (rocq_interp.c:645-653): CHECK_STACK(size) may
   reallocate the VM stack, which changes the layout only (as in the
   trusted [rocq_check_stack] of c/src/vm_state.h); a collection is a
   separate step ([gc_step_full]). *)
| hy_ensurestackcapacity pc stk accu env x h size :
    operand prog pc = Some size →
    handler_y prog acc gdp ENSURESTACKCAPACITY (St pc stk accu env x h)
      (St (pc + 1) stk accu env x h)
(* GETGLOBAL n (rocq_interp.c:961-967): accu = Field(rocq_global_data, n).
   As for the annotation of MAKESWITCHBLOCK, a negative slot is excluded
   (the C does not check it; the compiler emits relocation indices). *)
| hy_getglobal pc stk accu env x h n bg gbl w :
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat n = Some w →
    handler_y prog acc gdp GETGLOBAL (St pc stk accu env x h) (St (pc + 1) stk w env x h)
(* PUSHGETGLOBAL n (rocq_interp.c:956-960): *--sp = accu, then GETGLOBAL. *)
| hy_pushgetglobal pc stk accu env x h n bg gbl w :
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat n = Some w →
    handler_y prog acc gdp PUSHGETGLOBAL (St pc stk accu env x h)
      (St (pc + 1) (accu :: stk) w env x h)
(* MAKEACCU n (rocq_interp.c:1380-1402): the accumulator
   [accumulate | Val_int(2) | Field(rocq_atom_tbl, n) | the 1 + extra_args
   arguments popped from the stack], then return. The allocation's
   collection is a collection before the handler ([gc_step_full]), as for
   ACCUMULATE; it roots [rocq_atom_tbl], which the C reads after the
   allocation. A negative [n] is excluded (the C does not check it; vm.ml
   builds [MAKEACCU n] for indices of the table, [relaccu_code]). *)
| hy_makeaccu pc stk accu env x h n ba abl w b c e x' rest :
    operand prog pc = Some n → 0 ≤ n → 0 ≤ x →
    ir_atoms gdp = WPtr ba → h !! ba = Some abl → ordinary_block abl → abl.(blk_fields) !! Z.to_nat n = Some w →
    drop (Z.to_nat (x + 1)) stk = WRet c :: e :: WInt x' :: rest →
    h !! b = None →
    handler_y prog acc gdp MAKEACCU (St pc stk accu env x h)
      (St c rest (WPtr b) e x'
         (<[b := Block Closure_tag (WCode acc :: WInt 2 :: w :: take (Z.to_nat (x + 1)) stk)]> h))
(* PROJ n (rocq_interp.c:1151-1205), on a value that is not an accumulator
   ([Is_accu], rocq_interp.c:222: a block of tag [Closure_tag]):
   [accu = Field(accu, n); pc++] (rocq_interp.c:1198-1201). A negative [n]
   is excluded (the C does not check it; the compiler emits the index of
   the projection, a field index). *)
| hy_proj pc stk accu env x h n b bl w :
    operand prog pc = Some n → 0 ≤ n →
    accu = WPtr b → h !! b = Some bl → ordinary_block bl → bl.(blk_tag) ≠ Closure_tag →
    bl.(blk_fields) !! Z.to_nat n = Some w →
    handler_y prog acc gdp PROJ (St pc stk accu env x h) (St (pc + 1) stk w env x h)
(* PROJ n on an accumulator whose atom [Field(accu, 2)] is neither a cofix
   nor an evaluated cofix (those cases, rocq_interp.c:1158-1182, force a
   cofixpoint, outside the fragment), the [default] case (rocq_interp.c:1183-1196): the atom
   [ATOM_PROJ_TAG | Val_int(n) | accu] and the accumulator
   [Closure_tag | accumulate | Val_int(2) | atom]; the push and pop of
   [accu] balance. As for MAKESWITCHBLOCK, the two allocations are atomic
   (fresh, distinct blocks) and their collections are one collection before
   the handler ([gc_step_full]; ModelSwitch.v, [proj_step]). *)
| hy_proj_accu pc stk accu env x h n bm fm atom t ba bc :
    operand prog pc = Some n → 0 ≤ n →
    accu = WPtr bm → h !! bm = Some (Block Closure_tag fm) → fm !! 2%nat = Some atom →
    word_tag h atom = Some t → t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
    ba ≠ bc → h !! ba = None → h !! bc = None →
    handler_y prog acc gdp PROJ (St pc stk accu env x h)
      (St (pc + 1) stk (WPtr bc) env x
         (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]>
          (<[ba := Block Atom_proj_tag [WInt n; accu]]> h)))
(* CLOSUREREC nfuncs nvars start typlbls lbls (rocq_interp.c:846-875, with
   the large-block allocation of rocq-prover/rocq PR #22793): if nvars > 0
   accu is pushed; the type vector [Abstract_tag | pc + pc[i] ...] is
   allocated and pushed; the block of the functions is allocated, its last
   field is the popped type vector, then the functions (see [rec_funs]) and
   the nvars popped free variables; accu points to the function [start].
   The two allocations may each run a collection: the first one's roots are
   those of the state, so it is a collection before the handler
   ([gc_step_full]); the second one's roots are the type vector (in accu and
   on the stack), env, the stack and [rocq_global_data], but no longer the
   original accu when nvars = 0: a collection [collect] inside the handler. *)
| hy_closurerec pc stk accu env x h nf nv st bt bc h1 :
    operand prog pc = Some nf → operand prog (pc + 1) = Some nv → operand prog (pc + 2) = Some st →
    0 < nf → 0 ≤ nv → 0 ≤ st < nf → (Z.to_nat (pc + 3 + 2 * nf) ≤ length prog)%nat →
    let stk' := if bool_decide (0 < nv) then accu :: stk else stk in
    (Z.to_nat nv ≤ length stk')%nat →
    let ts := lbls_at prog (pc + 3) (Z.to_nat nf) in
    let cs := lbls_at prog (pc + 3 + nf) (Z.to_nat nf) in
    h !! bt = None →
    collect (WPtr bt :: env :: WPtr bt :: stk' ++ ir_list gdp) (<[bt := Block Abstract_tag (WCode <$> ts)]> h) h1 →
    h1 !! bc = None →
    handler_y prog acc gdp CLOSUREREC (St pc stk accu env x h)
      (St (pc + 3 + 2 * nf) (drop (Z.to_nat nv) stk') (ptr_word bc (3 * st)) env x
         (<[bc := Block Closure_tag (rec_funs cs ++ take (Z.to_nat nv) stk' ++ [WPtr bt])]> h1))
(* GRABREC rec_pos (rocq_interp.c:766-826, with PR #22793), the recursive
   argument [sp[rec_pos]] is present and not an accumulator: skip the next
   RESTART and point env to the last function of its block,
   [rocq_env += Int_val(Field(rocq_env, 1)) - 2] words. The info word is
   an [int] (the C converts it with [Int_val] and computes [info - 2]). *)
| hy_grabrec pc stk accu env x h rp w be k bl info :
    operand prog pc = Some rp → 0 ≤ rp ≤ x →
    stk !! Z.to_nat rp = Some w → is_accu_word h w = Some false →
    env = ptr_word be k → 0 ≤ k → h !! be = Some bl → ordinary_block bl →
    bl.(blk_fields) !! Z.to_nat (k + 1) = Some (WInt info) → - 2 ^ 31 + 2 ≤ info < 2 ^ 31 →
    0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields)) →
    handler_y prog acc gdp GRABREC (St pc stk accu env x h)
      (St (pc + 2) stk accu (ptr_word be (k + info - 2)) x h)
(* GRABREC, partial application (extra_args < rec_pos): as GRAB, the
   closure [pc - 3 | 2 | env | arg1 .. arg(1+extra)] of the preceding
   RESTART, then return. *)
| hy_grabrec_partial pc stk accu env x h rp b c e x' rest :
    operand prog pc = Some rp → x < rp → 0 ≤ x →
    drop (Z.to_nat (1 + x)) stk = WRet c :: e :: WInt x' :: rest →
    h !! b = None →
    handler_y prog acc gdp GRABREC (St pc stk accu env x h)
      (St c rest (WPtr b) e x'
          (<[b := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: env :: take (Z.to_nat (1 + x)) stk)]> h))
(* GRABREC, the recursive argument is an accumulator: the closure
   [pc | 2 | env | arg1 .. arg(rec_pos)] of the next RESTART, the atom
   [ATOM_FIX_TAG | recarg | closure], the accumulator
   [accumulate | 2 | atom | the extra_args - rec_pos remaining arguments],
   then return. The first allocation's collection is one before the
   handler; the second and third allocations' roots no longer include the
   original accu and the popped arguments: collections inside the handler. *)
| hy_grabrec_accu pc stk accu env x h rp w args rest c e x' stk3 b1 b2 b3 h1 h2 :
    operand prog pc = Some rp → 0 ≤ rp ≤ x →
    stk = args ++ w :: rest ++ WRet c :: e :: WInt x' :: stk3 →
    length args = Z.to_nat rp → length rest = Z.to_nat (x - rp) →
    is_accu_word h w = Some true →
    h !! b1 = None →
    collect (WPtr b1 :: env :: (w :: rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp)
      (<[b1 := Block Closure_tag (WCode (pc + 1) :: WInt 2 :: env :: args)]> h) h1 →
    h1 !! b2 = None →
    collect (WPtr b2 :: env :: (rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp)
      (<[b2 := Block Atom_fix_tag [w; WPtr b1]]> h1) h2 →
    h2 !! b3 = None →
    handler_y prog acc gdp GRABREC (St pc stk accu env x h)
      (St c stk3 (WPtr b3) e x'
          (<[b3 := Block Closure_tag (WCode acc :: WInt 2 :: WPtr b2 :: rest)]> h2))
(* OFFSETCLOSURE0 (rocq_interp.c:944-947): accu = rocq_env *)
| hy_offsetclosure0 pc stk accu env x h :
    handler_y prog acc gdp OFFSETCLOSURE0 (St pc stk accu env x h) (St pc stk env env x h)
(* PUSHOFFSETCLOSURE0 (rocq_interp.c:940-943): *--sp = accu; accu = rocq_env *)
| hy_pushoffsetclosure0 pc stk accu env x h :
    handler_y prog acc gdp PUSHOFFSETCLOSURE0 (St pc stk accu env x h)
      (St pc (accu :: stk) env env x h)
(* OFFSETCLOSURE1 (rocq_interp.c:952-955): accu = rocq_env - 3 words, the
   previous function of the block *)
| hy_offsetclosure1 pc stk accu env x h be k bl :
    env = ptr_word be k → h !! be = Some bl → ordinary_block bl → 0 ≤ k - 3 → k < Z.of_nat (length bl.(blk_fields)) →
    handler_y prog acc gdp OFFSETCLOSURE1 (St pc stk accu env x h)
      (St pc stk (ptr_word be (k - 3)) env x h)
| hy_pushoffsetclosure1 pc stk accu env x h be k bl :
    env = ptr_word be k → h !! be = Some bl → ordinary_block bl → 0 ≤ k - 3 → k < Z.of_nat (length bl.(blk_fields)) →
    handler_y prog acc gdp PUSHOFFSETCLOSURE1 (St pc stk accu env x h)
      (St pc (accu :: stk) (ptr_word be (k - 3)) env x h)
(* OFFSETCLOSURE n (rocq_interp.c:934-938): accu = rocq_env - 3n words *)
| hy_offsetclosure pc stk accu env x h n be k bl :
    operand prog pc = Some n →
    env = ptr_word be k → h !! be = Some bl → ordinary_block bl → 0 ≤ k < Z.of_nat (length bl.(blk_fields)) →
    0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields)) →
    handler_y prog acc gdp OFFSETCLOSURE (St pc stk accu env x h)
      (St (pc + 1) stk (ptr_word be (k - 3 * n)) env x h)
| hy_pushoffsetclosure pc stk accu env x h n be k bl :
    operand prog pc = Some n →
    env = ptr_word be k → h !! be = Some bl → ordinary_block bl → 0 ≤ k < Z.of_nat (length bl.(blk_fields)) →
    0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields)) →
    handler_y prog acc gdp PUSHOFFSETCLOSURE (St pc stk accu env x h)
      (St (pc + 1) (accu :: stk) (ptr_word be (k - 3 * n)) env x h)
(* The environment accesses of [handler_x] (ENVACC0..3, ENVACC, PUSHENVACC0..3, PUSHENVACC) and of
   PUSHENVACCMANY above, with env a pointer to field [k] of its block (an
   interior pointer in the body of a function of a mutually recursive
   block, after GRABREC; [k = 0] repeats the cases above):
   [Field(rocq_env, i)] is field [k + i] of the block. *)
| hy_envacc_n_ptr op n pc stk accu env x h be k bl w :
    (op, n) ∈ [(ENVACC0, 0%nat); (ENVACC1, 1%nat); (ENVACC2, 2%nat); (ENVACC3, 3%nat)] →
    env = ptr_word be k → 0 ≤ k → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! (Z.to_nat k + 2 + n)%nat = Some w →
    handler_y prog acc gdp op (St pc stk accu env x h) (St pc stk w env x h)
| hy_envacc_ptr pc stk accu env x h n be k bl w :
    operand prog pc = Some n → 0 ≤ n →
    env = ptr_word be k → 0 ≤ k → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! Z.to_nat (k + 2 + n) = Some w →
    handler_y prog acc gdp ENVACC (St pc stk accu env x h) (St (pc + 1) stk w env x h)
| hy_pushenvacc_n_ptr op n pc stk accu env x h be k bl w :
    (op, n) ∈ [(PUSHENVACC0, 0%nat); (PUSHENVACC1, 1%nat); (PUSHENVACC2, 2%nat); (PUSHENVACC3, 3%nat)] →
    env = ptr_word be k → 0 ≤ k → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! (Z.to_nat k + 2 + n)%nat = Some w →
    handler_y prog acc gdp op (St pc stk accu env x h) (St pc (accu :: stk) w env x h)
| hy_pushenvacc_ptr pc stk accu env x h n be k bl w :
    operand prog pc = Some n → 0 ≤ n →
    env = ptr_word be k → 0 ≤ k → h !! be = Some bl → ordinary_block bl → bl.(blk_fields) !! Z.to_nat (k + 2 + n) = Some w →
    handler_y prog acc gdp PUSHENVACC (St pc stk accu env x h) (St (pc + 1) (accu :: stk) w env x h)
| hy_pushenvaccmany_ptr pc stk accu env x h first size be k bl w :
    operand prog pc = Some first → operand prog (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size →
    env = ptr_word be k → 0 ≤ k → h !! be = Some bl → ordinary_block bl →
    bl.(blk_fields) !! Z.to_nat (k + first + 2) = Some w →
    (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat →
    handler_y prog acc gdp PUSHENVACCMANY (St pc stk accu env x h)
      (St (pc + 2) (take (Z.to_nat size - 1) (drop (Z.to_nat (k + first + 3)) bl.(blk_fields)) ++
                    accu :: stk) w env x h).

Definition handler_full (prog : list Z) (acc : Z) (gdp : iroots) (op : opcode) (σ σ' : state)
    : Prop :=
  handler_all prog op σ σ' ∨ handler_y prog acc gdp op σ σ'.

Definition step_full (prog : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  ∃ op, operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
        handler_full prog acc gdp op (St (σ.(st_pc) + 1) σ.(st_stack) σ.(st_accu) σ.(st_env)
                                        σ.(st_extra) σ.(st_heap)) σ'.

(** A collection of the full machine: [rocq_global_data] and
    [rocq_atom_tbl] are roots as well (rocq_interp.c:291), so the
    annotations MAKESWITCHBLOCK reads and the atoms MAKEACCU reads survive.
    Every [gc_step_full] is a [gc_step] ([gc_step_full_gc_step]). *)
Definition gc_step_full (gdp : iroots) (σ σ' : state) : Prop :=
  collect (st_roots σ ++ ir_list gdp) σ.(st_heap) σ'.(st_heap) ∧ σ' = with_heap σ σ'.(st_heap).

Definition vm_step_full (prog : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  step_full prog acc gdp σ σ' ∨ gc_step_full gdp σ σ'.

Lemma gc_step_full_gc_step gdp σ σ' : gc_step_full gdp σ σ' → gc_step σ σ'.
Proof.
  move=> [[R [Hr [Hc Eh]]] Eσ]. split=> //. exists R. split=> // w b Hw.
  apply: Hr. by apply/elem_of_app; left.
Qed.

(** Collections keep everything but the heap. *)
Lemma gc_rtc_eq gdp σ σ' : rtc (gc_step_full gdp) σ σ' → σ' = with_heap σ σ'.(st_heap).
Proof.
  elim=> [σa|σa σb σc [_ Eb] _ ->]; first by case: σa.
  rw Eb. by case: σa {Eb}.
Qed.

Lemma step_all_step_full prog acc gdp σ σ' : step_all prog σ σ' → step_full prog acc gdp σ σ'.
Proof. move=> [op [Hop Hh]]. exists op. split=> //. by left. Qed.
