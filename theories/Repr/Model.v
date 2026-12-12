(** * L3: memory-level model of the Rocq VM (PLAN.md, workstream D)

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
| WRet (c : Z).    (** return address [StoreRA(pc)]: index into [prog] *)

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
      | Some (Block _ (WCode c :: _)) => Some c
      | _ => None
      end
  | _ => None
  end.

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
    operand prog pc = Some tag →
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
    operand prog pc = Some wosize → operand prog (pc + 1) = Some tag →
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
    operand prog pc = Some sizes → 0 ≤ sizes → accu = WPtr b → h !! b = Some (Block tag fs) →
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
    env = WPtr be → h !! be = Some benv → 0 ≤ x →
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

(** ** Handler lemmas in the shape used by the C specifications *)
Section lemmas.
  Context (prog : list Z).

  Lemma operand_lookup i n : 0 ≤ i → prog !! Z.to_nat i = Some n → operand prog i = Some n.
  Proof. rw /operand => ? ?. by rw bool_decide_true. Qed.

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
    0 ≤ pc → prog !! Z.to_nat pc = Some tag → h !! b = None →
    handler prog op (St pc (ws ++ stk) a e x h)
      (St (pc + 1) stk (WPtr b) e x (<[b := Block tag (a :: ws)]> h)).
  Proof.
    move=> Hop ???.
    have := h_makeblock_n prog op (S (length ws)) pc (ws ++ stk) a e x h tag b Hop.
    rw /= Nat.sub_0_r drop_app_length take_app_length. apply => //.
    - by apply operand_lookup.
    - rw length_app. lia.
  Qed.
End lemmas.
