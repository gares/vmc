(** * L3 as a function: running the memory-level machine in Rocq

    [vm_step_pa] (Repr/ModelParrayStep.v) is a relation: it leaves the choice of
    the new blocks, and the collections, free. This file picks one run:
    each new block is the first position after all the blocks of the heap
    ([next]) and nothing is ever collected. [exec_op] runs one handler,
    [exec_run] a state to STOP, and [exec_run_ok] proves that this run is
    one of [vm_step_pa] that ends in a [final] state: by computation, it
    gives the hypotheses about runs of the top theorem (Main/VmCheck.v),
    and those of the re-entries of the conversion test (Test/ConvRun.v).
    SUBSTINSTANCE ([exec_substinstance]) returns the instance of the
    global data when no level changes, as [UVars.subst_instance_instance]
    does ([hu_same]), and a fresh pair otherwise ([hu_fresh]). The calls
    of the operations on arrays ([exec_ccall]: [ccall_step]) compute the
    result of the OCaml function with [arr_eval_words], a new handle at
    [next]; the adoption of a literal ([exec_adopt]: [hpa_adopt], at
    MAKEBLOCK1 0 at a position of the ghost table [lit], [at_lit]) decides
    [adopt_ok] on the heap ([no_refb]).

    Not covered ([exec_op] answers [None]): the handlers of cofixpoints
    ([handler_z]), of primitive integers ([handler_i]), and whatever the
    relation has no case for. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes.
From VMC.Machine Require Machine PrimInt.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import Model ModelCofix ModelInst ModelInt63 ModelParrayStep ParrayWords RulesParraySpec.
From VMC.Util Require Import StdppLists.
From VMC.Refine Require Import Sim Progress.
Local Open Scope Z_scope.

Local Instance word_eq_dec : EqDecision word.
Proof. solve_decision. Defined.

(** ** The next block *)

Definition next (h : gmap blk block) : blk := map_fold (λ b _ m, Pos.max (Pos.succ b) m) 1%positive h.

Lemma next_gt h b bl : h !! b = Some bl → (b < next h)%positive.
Proof.
  rw /next. revert b bl.
  apply: (map_fold_weak_ind (λ m h, ∀ b bl, h !! b = Some bl → (b < m)%positive)) => [b bl|i x m r Hi IH b bl].
  - by rw lookup_empty.
  - case: (decide (i = b)) => [->|Hne]; first by lia.
    rw lookup_insert_ne // => /IH. lia.
Qed.

Lemma next_fresh h : h !! next h = None.
Proof. case E: (h !! next h) => [bl|] //. have := next_gt _ _ _ E. lia. Qed.

Lemma next_fresh_ge h b : (next h ≤ b)%positive → h !! b = None.
Proof. move=> Hb. case E: (h !! b) => [bl|] //. have := next_gt _ _ _ E. lia. Qed.

(** ** The handlers *)

Section exec.
Context (prog : list Z) (lit : list Z) (acc : Z) (gdp : iroots).
Local Abbreviation opd := (operand prog).

(** The block and the field a pointer points to. *)
Definition ptr_of (w : word) : option (blk * Z) :=
  match w with
  | WPtr b => Some (b, 0)
  | WInfix b k => if bool_decide (0 < k) then Some (b, k) else None
  | _ => None
  end.

Lemma ptr_of_ok w b k : ptr_of w = Some (b, k) → w = ptr_word b k ∧ 0 ≤ k.
Proof.
  rw /ptr_word. case: w => //= [b' [<- <-] //|b' k']. case_bool_decide => // -[<- <-].
  rw bool_decide_false; [|lia]. split=> //. lia.
Qed.

(** The return frame [WRet c | e | WInt x']. *)
Definition frame_of (stk : list word) : option (Z * word * Z * list word) :=
  match stk with
  | WRet c :: e :: WInt x' :: rest => Some (c, e, x', rest)
  | _ => None
  end.

Lemma frame_of_ok stk c e x' rest :
  frame_of stk = Some (c, e, x', rest) → stk = WRet c :: e :: WInt x' :: rest.
Proof. by case: stk => [|[] // ? [|? [|[] // ? ?]]] //= [<- <- <- <-]. Qed.

(** The block at [b], when it is ordinary: the handlers read no other. *)
Definition hblk (h : gmap blk block) (b : blk) : option block :=
  bl ← h !! b; guard (ordinary_block bl);; Some bl.

Lemma hblk_ok h b bl : hblk h b = Some bl → h !! b = Some bl ∧ ordinary_block bl.
Proof.
  rw /hblk. case: (h !! b) => [bl'|] //=. case: (decide (ordinary_block bl')) => Ho.
  - rw option_guard_True //= => -[<-]. done.
  - by rw option_guard_False.
Qed.

(** Field [i] of the block of the global data. *)
Definition gfield (h : gmap blk block) (i : Z) : option word :=
  guard (0 ≤ i);;
  match ir_gdata gdp with WPtr bg => gbl ← hblk h bg; blk_fields gbl !! Z.to_nat i | _ => None end.

(** [Field(w, k)] for a pointer [w] to a block. *)
Definition bfield (h : gmap blk block) (w : word) (i : nat) : option word :=
  match w with WPtr b => bl ← hblk h b; blk_fields bl !! i | _ => None end.

(** [Field(env, 2 + n)]. *)
Definition envfield (h : gmap blk block) (e : word) (n : nat) : option word :=
  '(b, k) ← ptr_of e; bl ← hblk h b; blk_fields bl !! (Z.to_nat k + 2 + n)%nat.

(** [rocq_env - 3 n] words. *)
Definition offset_env (h : gmap blk block) (e : word) (n : Z) : option word :=
  '(b, k) ← ptr_of e; bl ← hblk h b;
  guard (0 ≤ k < Z.of_nat (length bl.(blk_fields)));;
  guard (0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields)));;
  Some (ptr_word b (k - 3 * n)).

(** Enters the closure [a] with the stack [stk] and [x] extra arguments;
    [σ] is the state where its code is read. *)
Definition enter (σ : state) (stk : list word) (x : Z) : option state :=
  c ← closure_code σ σ.(st_accu); Some (St c stk σ.(st_accu) σ.(st_accu) x σ.(st_heap)).

(** The tag of the atom of an accumulator, when it is not a cofixpoint. *)
Definition atom_tag_ok (h : gmap blk block) (a : word) : option unit :=
  atom ← bfield h a 2; t ← word_tag h atom;
  guard (t ≠ Atom_cofix_tag);; guard (t ≠ Atom_cofixevaluated_tag);; Some tt.

Definition exec_acc (n : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in w ← stk !! n; Some (St pc stk w e x h).

Definition exec_pushacc (n : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in w ← (a :: stk) !! n; Some (St pc (a :: stk) w e x h).

Definition exec_envacc (n : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in w ← envfield h e n; Some (St pc stk w e x h).

Definition exec_pushenvacc (n : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in w ← envfield h e n; Some (St pc (a :: stk) w e x h).

Definition exec_makeblock_n (n : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  tag ← opd pc; guard (tag < parray_tag);; guard (n - 1 ≤ length stk)%nat;;
  Some (St (pc + 1) (drop (n - 1) stk) (WPtr (next h)) e x
          (<[next h := Block tag (a :: take (n - 1) stk)]> h)).

Definition exec_makeblock (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; tag ← opd (pc + 1);
  if bool_decide (n = 0) then Some (St (pc + 2) stk (WAtom tag) e x h)
  else guard (tag < parray_tag);; guard (0 < n);; guard (Z.to_nat n - 1 ≤ length stk)%nat;;
       Some (St (pc + 2) (drop (Z.to_nat n - 1) stk) (WPtr (next h)) e x
               (<[next h := Block tag (a :: take (Z.to_nat n - 1) stk)]> h)).

Definition exec_closure (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  nv ← opd pc; ofs ← opd (pc + 1); guard (0 ≤ nv);;
  let stk' := if bool_decide (0 < nv) then a :: stk else stk in
  guard (Z.to_nat nv ≤ length stk')%nat;;
  Some (St (pc + 2) (drop (Z.to_nat nv) stk') (WPtr (next h)) e x
          (<[next h := Block Closure_tag (WCode (pc + 1 + ofs) :: WInt 2 :: take (Z.to_nat nv) stk')]> h)).

Definition exec_apply_k (k : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  guard (k ≤ length stk)%nat;;
  enter σ (take k stk ++ [WRet pc; e; WInt x] ++ drop k stk) (Z.of_nat k - 1).

Definition exec_grab (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  req ← opd pc;
  if bool_decide (req ≤ x) then Some (St (pc + 1) stk a e (x - req) h)
  else guard (x < req);; guard (0 ≤ x);;
       '(c, e', x', rest) ← frame_of (drop (Z.to_nat (1 + x)) stk);
       Some (St c rest (WPtr (next h)) e' x'
          (<[next h := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: e :: take (Z.to_nat (1 + x)) stk)]> h)).

Definition exec_return (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; guard (0 ≤ n);;
  if bool_decide (x ≤ 0) then
    '(c, e', x', rest) ← frame_of (drop (Z.to_nat n) stk); Some (St c rest a e' x' h)
  else guard (0 < x);; guard (Z.to_nat n ≤ length stk)%nat;; enter σ (drop (Z.to_nat n) stk) (x - 1).

Definition exec_switch (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  sizes ← opd pc;
  match a with
  | WInt n => ofs ← opd (pc + 1 + n); Some (St (pc + 1 + ofs) stk a e x h)
  | WPtr b =>
      guard (0 ≤ sizes);; bl ← hblk h b;
      ofs ← opd (pc + 1 + Z.shiftr sizes 8 +
                 (if bool_decide (blk_tag bl = Closure_tag) then 0 else blk_tag bl));
      Some (St (pc + 1 + ofs) stk a e x h)
  | WAtom t =>
      guard (0 ≤ sizes);;
      ofs ← opd (pc + 1 + Z.shiftr sizes 8 + (if bool_decide (t = Closure_tag) then 0 else t));
      Some (St (pc + 1 + ofs) stk a e x h)
  | _ => None
  end.

Definition exec_accumulate (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  match e with
  | WPtr be =>
      benv ← hblk h be; guard (0 ≤ x);;
      '(c, e', x', rest) ← frame_of (drop (Z.to_nat (x + 1)) stk);
      Some (St c rest (WPtr (next h)) e' x'
         (<[next h := Block Closure_tag (blk_fields benv ++ take (Z.to_nat (x + 1)) stk)]> h))
  | _ => None
  end.

Definition exec_pushaccmany (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  first ← opd pc; size ← opd (pc + 1);
  guard (0 ≤ first);; guard (1 ≤ size);; guard (Z.to_nat first ≤ length stk)%nat;;
  w ← pushaccmany_stk first size a stk !! Z.to_nat first;
  Some (St (pc + 2) (pushaccmany_stk first size a stk) w e x h).

Definition exec_pushenvaccmany (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  first ← opd pc; size ← opd (pc + 1);
  guard (0 ≤ first);; guard (1 ≤ size);;
  '(be, k) ← ptr_of e; bl ← hblk h be;
  w ← blk_fields bl !! Z.to_nat (k + first + 2);
  guard (Z.to_nat (k + first + 2 + size) ≤ length (blk_fields bl))%nat;;
  Some (St (pc + 2) (take (Z.to_nat size - 1) (drop (Z.to_nat (k + first + 3)) (blk_fields bl)) ++ a :: stk)
          w e x h).

Definition exec_appterm (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; slot ← opd (pc + 1);
  guard (0 ≤ n ≤ slot);; guard (Z.to_nat slot ≤ length stk)%nat;;
  enter σ (take (Z.to_nat n) stk ++ drop (Z.to_nat slot) stk) (x + n - 1).

Definition exec_appterm_k (k : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  slot ← opd pc; guard (k ≤ Z.to_nat slot ≤ length stk)%nat;;
  enter σ (take k stk ++ drop (Z.to_nat slot) stk) (x + Z.of_nat k - 1).

Definition exec_restart (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  match e with
  | WPtr be =>
      match hblk h be with
      | Some (Block _ (_ :: _ :: e' :: args)) =>
          Some (St pc (args ++ stk) a e' (x + Z.of_nat (length args)) h)
      | _ => None
      end
  | _ => None
  end.

Definition exec_pushfields (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; guard (0 ≤ n);;
  match a with
  | WPtr b =>
      bl ← hblk h b; guard (Z.to_nat n ≤ length (blk_fields bl))%nat;;
      Some (St (pc + 1) (take (Z.to_nat n) (blk_fields bl) ++ stk) a e x h)
  | _ => None
  end.

(** MAKESWITCHBLOCK on an accumulator that is not a cofixpoint. *)
Definition exec_save (h : gmap blk block) (an : word) (stk : list word) (sz : nat)
    : option (word * gmap blk block) :=
  if bool_decide (sz = 0%nat) then Some (WAtom 0, h)
  else f1 ← bfield h an 1; guard (saved_ofs f1 + sz ≤ length stk)%nat;;
       Some (WPtr (next h), <[next h := Block Default_tag (take sz (drop (saved_ofs f1) stk))]> h).

Definition exec_makeswitchblock (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  tofs ← opd pc; sofs ← opd (pc + 1); annot ← opd (pc + 2); sz ← opd (pc + 3);
  guard (0 ≤ sz);; atom_tag_ok h a;; an ← gfield h annot;
  '(sv, h1) ← exec_save h an stk (Z.to_nat sz);
  let bt := next h1 in let bw := Pos.succ bt in let bz := Pos.succ bw in
  let ba := Pos.succ bz in let bc := Pos.succ ba in
  Some (St (pc + 4) stk (WPtr bc) e x
     (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]>
      (<[ba := Block Atom_switch_tag [a; WPtr bz]]>
       (<[bz := Block Default_tag [WPtr bt; WPtr bw; an; sv; e]]>
        (<[bw := Block Abstract_tag [WCode (pc + 1 + sofs)]]>
         (<[bt := Block Abstract_tag [WCode (pc + tofs)]]> h1)))))).

Definition exec_getglobal (push : bool) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; w ← gfield h n; Some (St (pc + 1) (if push then a :: stk else stk) w e x h).

Definition exec_makeaccu (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; guard (0 ≤ n);; guard (0 ≤ x);; w ← bfield h (ir_atoms gdp) (Z.to_nat n);
  '(c, e', x', rest) ← frame_of (drop (Z.to_nat (x + 1)) stk);
  Some (St c rest (WPtr (next h)) e' x'
     (<[next h := Block Closure_tag (WCode acc :: WInt 2 :: w :: take (Z.to_nat (x + 1)) stk)]> h)).

Definition exec_proj (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; guard (0 ≤ n);;
  match a with
  | WPtr b =>
      bl ← hblk h b;
      if bool_decide (blk_tag bl = Closure_tag) then
        atom_tag_ok h a;;
        let ba := next h in let bc := Pos.succ ba in
        Some (St (pc + 1) stk (WPtr bc) e x
           (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]>
            (<[ba := Block Atom_proj_tag [WInt n; a]]> h)))
      else w ← blk_fields bl !! Z.to_nat n; Some (St (pc + 1) stk w e x h)
  | _ => None
  end.

Definition exec_closurerec (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  nf ← opd pc; nv ← opd (pc + 1); st ← opd (pc + 2);
  guard (0 < nf);; guard (0 ≤ nv);; guard (0 ≤ st < nf);;
  guard (Z.to_nat (pc + 3 + 2 * nf) ≤ length prog)%nat;;
  let stk' := if bool_decide (0 < nv) then a :: stk else stk in
  guard (Z.to_nat nv ≤ length stk')%nat;;
  let h1 := <[next h := Block Abstract_tag (WCode <$> lbls_at prog (pc + 3) (Z.to_nat nf))]> h in
  let bc := next h1 in
  Some (St (pc + 3 + 2 * nf) (drop (Z.to_nat nv) stk') (ptr_word bc (3 * st)) e x
     (<[bc := Block Closure_tag (rec_funs (lbls_at prog (pc + 3 + nf) (Z.to_nat nf)) ++
                                 take (Z.to_nat nv) stk' ++ [WPtr (next h)])]> h1)).

Definition exec_grabrec (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  rp ← opd pc;
  if bool_decide (x < rp) then
    guard (0 ≤ x);;
    '(c, e', x', rest) ← frame_of (drop (Z.to_nat (1 + x)) stk);
    Some (St c rest (WPtr (next h)) e' x'
       (<[next h := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: e :: take (Z.to_nat (1 + x)) stk)]> h))
  else
  guard (0 ≤ rp ≤ x);; w ← stk !! Z.to_nat rp; isa ← is_accu_word h w;
  if (isa : bool) then
    let args := take (Z.to_nat rp) stk in
    let rest := take (Z.to_nat (x - rp)) (drop (S (Z.to_nat rp)) stk) in
    '(c, e', x', stk3) ← frame_of (drop (Z.to_nat (x - rp)) (drop (S (Z.to_nat rp)) stk));
    guard (Z.to_nat (x - rp) ≤ length (drop (S (Z.to_nat rp)) stk))%nat;;
    let h1 := <[next h := Block Closure_tag (WCode (pc + 1) :: WInt 2 :: e :: args)]> h in
    let h2 := <[next h1 := Block Atom_fix_tag [w; WPtr (next h)]]> h1 in
    Some (St c stk3 (WPtr (next h2)) e' x'
       (<[next h2 := Block Closure_tag (WCode acc :: WInt 2 :: WPtr (next h1) :: rest)]> h2))
  else
    '(be, k) ← ptr_of e; bl ← hblk h be;
    match blk_fields bl !! Z.to_nat (k + 1) with
    | Some (WInt info) =>
        guard (- 2 ^ 31 + 2 ≤ info < 2 ^ 31);;
        guard (0 ≤ k + info - 2 < Z.of_nat (length (blk_fields bl)));;
        Some (St (pc + 2) stk a (ptr_word be (k + info - 2)) x h)
    | _ => None
    end.

Definition exec_substinstance (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  n ← opd pc; wu ← gfield h n;
  '(_, li) ← inst_words h a; '(qu, lu) ← inst_words h wu;
  lr ← wsubst_levels h li lu;
  if bool_decide (lr = lu) then Some (St (pc + 1) stk wu e x h)
  else
    let bl := next h in let bp := Pos.succ bl in
    Some (St (pc + 1) stk (WPtr bp) e x (<[bp := Block 0 [qu; WPtr bl]]> (<[bl := Block 0 lr]> h))).

Definition exec_op (op : opcode) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  match op with
  | ACC0 => exec_acc 0 σ | ACC1 => exec_acc 1 σ | ACC2 => exec_acc 2 σ | ACC3 => exec_acc 3 σ
  | ACC4 => exec_acc 4 σ | ACC5 => exec_acc 5 σ | ACC6 => exec_acc 6 σ | ACC7 => exec_acc 7 σ
  | ACC => n ← opd pc; guard (0 ≤ n);; exec_acc (Z.to_nat n) (St (pc + 1) stk a e x h)
  | PUSH => Some (St pc (a :: stk) a e x h)
  | PUSHACC1 => exec_pushacc 1 σ | PUSHACC2 => exec_pushacc 2 σ | PUSHACC3 => exec_pushacc 3 σ
  | PUSHACC4 => exec_pushacc 4 σ | PUSHACC5 => exec_pushacc 5 σ | PUSHACC6 => exec_pushacc 6 σ
  | PUSHACC7 => exec_pushacc 7 σ
  | PUSHACC => n ← opd pc; guard (0 ≤ n);; exec_pushacc (Z.to_nat n) (St (pc + 1) stk a e x h)
  | PUSHACCMANY => exec_pushaccmany σ
  | POP => n ← opd pc; guard (0 ≤ n);; guard (Z.to_nat n ≤ length stk)%nat;;
           Some (St (pc + 1) (drop (Z.to_nat n) stk) a e x h)
  | ENVACC0 => exec_envacc 0 σ | ENVACC1 => exec_envacc 1 σ
  | ENVACC2 => exec_envacc 2 σ | ENVACC3 => exec_envacc 3 σ
  | ENVACC => n ← opd pc; guard (0 ≤ n);; exec_envacc (Z.to_nat n) (St (pc + 1) stk a e x h)
  | PUSHENVACC0 => exec_pushenvacc 0 σ | PUSHENVACC1 => exec_pushenvacc 1 σ
  | PUSHENVACC2 => exec_pushenvacc 2 σ | PUSHENVACC3 => exec_pushenvacc 3 σ
  | PUSHENVACC => n ← opd pc; guard (0 ≤ n);; exec_pushenvacc (Z.to_nat n) (St (pc + 1) stk a e x h)
  | PUSHENVACCMANY => exec_pushenvaccmany σ
  | PUSH_RETADDR => ofs ← opd pc; Some (St (pc + 1) (WRet (pc + ofs) :: e :: WInt x :: stk) a e 0 h)
  | APPLY => n ← opd pc; enter σ stk (n - 1)
  | APPLY1 => exec_apply_k 1 σ | APPLY2 => exec_apply_k 2 σ
  | APPLY3 => exec_apply_k 3 σ | APPLY4 => exec_apply_k 4 σ
  | APPTERM => exec_appterm σ
  | APPTERM1 => exec_appterm_k 1 σ | APPTERM2 => exec_appterm_k 2 σ | APPTERM3 => exec_appterm_k 3 σ
  | RETURN => exec_return σ
  | RESTART => exec_restart σ
  | GRAB => exec_grab σ
  | GRABREC => exec_grabrec σ
  | CLOSURE => exec_closure σ
  | CLOSUREREC => exec_closurerec σ
  | OFFSETCLOSURE0 => Some (St pc stk e e x h)
  | PUSHOFFSETCLOSURE0 => Some (St pc (a :: stk) e e x h)
  | OFFSETCLOSURE1 => w ← offset_env h e 1; Some (St pc stk w e x h)
  | PUSHOFFSETCLOSURE1 => w ← offset_env h e 1; Some (St pc (a :: stk) w e x h)
  | OFFSETCLOSURE => n ← opd pc; w ← offset_env h e n; Some (St (pc + 1) stk w e x h)
  | PUSHOFFSETCLOSURE => n ← opd pc; w ← offset_env h e n; Some (St (pc + 1) (a :: stk) w e x h)
  | GETGLOBAL => exec_getglobal false σ
  | PUSHGETGLOBAL => exec_getglobal true σ
  | MAKEBLOCK => exec_makeblock σ
  | MAKEBLOCK1 => exec_makeblock_n 1 σ | MAKEBLOCK2 => exec_makeblock_n 2 σ
  | MAKEBLOCK3 => exec_makeblock_n 3 σ | MAKEBLOCK4 => exec_makeblock_n 4 σ
  | SWITCH => exec_switch σ
  | PUSHFIELDS => exec_pushfields σ
  | GETFIELD0 => w ← bfield h a 0; Some (St pc stk w e x h)
  | GETFIELD1 => w ← bfield h a 1; Some (St pc stk w e x h)
  | GETFIELD => n ← opd pc; guard (0 ≤ n);; w ← bfield h a (Z.to_nat n); Some (St (pc + 1) stk w e x h)
  | CONST0 => Some (St pc stk (WInt 0) e x h) | CONST1 => Some (St pc stk (WInt 1) e x h)
  | CONST2 => Some (St pc stk (WInt 2) e x h) | CONST3 => Some (St pc stk (WInt 3) e x h)
  | CONSTINT => n ← opd pc; Some (St (pc + 1) stk (WInt n) e x h)
  | PUSHCONST0 => Some (St pc (a :: stk) (WInt 0) e x h)
  | PUSHCONST1 => Some (St pc (a :: stk) (WInt 1) e x h)
  | PUSHCONST2 => Some (St pc (a :: stk) (WInt 2) e x h)
  | PUSHCONST3 => Some (St pc (a :: stk) (WInt 3) e x h)
  | PUSHCONSTINT => n ← opd pc; Some (St (pc + 1) (a :: stk) (WInt n) e x h)
  | ACCUMULATE => exec_accumulate σ
  | MAKESWITCHBLOCK => exec_makeswitchblock σ
  | MAKEACCU => exec_makeaccu σ
  | PROJ => exec_proj σ
  | BRANCH => ofs ← opd pc; Some (St (pc + ofs) stk a e x h)
  | ENSURESTACKCAPACITY => _ ← opd pc; Some (St (pc + 1) stk a e x h)
  | SUBSTINSTANCE => exec_substinstance σ
  | _ => None
  end.

(** ** Soundness *)

(** [(op, n) ∈ l], for a concrete list. *)
Local Ltac in_list := repeat first [apply: list_elem_of_here | apply: list_elem_of_further].
(** The tests in front succeed. *)
Local Ltac guards :=
  repeat match goal with
  | |- guard ?P ≫= _ = _ → _ => let H := fresh in move=> H; case: (guard_bind_inv P _ _ H) => {H} ? /=
  end.

Local Abbreviation ok op σ σ' := (handler_full prog acc gdp op σ σ').

Lemma enter_inv σ stk x σ' : enter σ stk x = Some σ' →
  ∃ c, closure_code σ σ.(st_accu) = Some c ∧ σ' = St c stk σ.(st_accu) σ.(st_accu) x σ.(st_heap).
Proof. rw /enter. case: (closure_code _ _) => [c|] //= [<-]. by exists c. Qed.

Lemma envfield_inv h e n w : envfield h e n = Some w →
  ∃ b k bl, e = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ blk_fields bl !! (Z.to_nat k + 2 + n)%nat = Some w.
Proof.
  rw /envfield. case E: (ptr_of e) => [[b k]|] //=. case Eb: (hblk h b) => [bl|] //=; move/hblk_ok: Eb => [Eb Ebo] Hw.
  have [-> Hk] := ptr_of_ok _ _ _ E. by exists b, k, bl.
Qed.

Lemma bfield_inv h a n w : bfield h a n = Some w →
  ∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ blk_fields bl !! n = Some w.
Proof. case: a => //= b. case Eb: (hblk h b) => [bl|] //=; move/hblk_ok: Eb => [Eb Ebo] Hw. by exists b, bl. Qed.

Lemma gfield_inv h n w : gfield h n = Some w →
  0 ≤ n ∧ ∃ bg gbl, ir_gdata gdp = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧ blk_fields gbl !! Z.to_nat n = Some w.
Proof.
  rw /gfield. guards. case Eg: (ir_gdata gdp) => [|bg| | | |] //=.
  case Eb: (hblk h bg) => [gbl|] //=; move/hblk_ok: Eb => [Eb Ebo] Hw. split=> //. by exists bg, gbl.
Qed.

Lemma offset_env_inv h e n w : offset_env h e n = Some w →
  ∃ b k bl, e = ptr_word b k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ 0 ≤ k < Z.of_nat (length (blk_fields bl)) ∧
    0 ≤ k - 3 * n < Z.of_nat (length (blk_fields bl)) ∧ w = ptr_word b (k - 3 * n).
Proof.
  rw /offset_env. case E: (ptr_of e) => [[b k]|] //=. case Eb: (hblk h b) => [bl|] //=; move/hblk_ok: Eb => [Eb Ebo].
  guards; move=> [<-]. have [-> _] := ptr_of_ok _ _ _ E. by exists b, k, bl.
Qed.

Lemma atom_tag_inv h a : atom_tag_ok h a = Some tt →
  ∃ b bl atom t, a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ blk_fields bl !! 2%nat = Some atom ∧
    word_tag h atom = Some t ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag.
Proof.
  rw /atom_tag_ok. case E: (bfield h a 2) => [atom|] //=. case Et: (word_tag h atom) => [t|] //=.
  guards; move=> _. have [b [bl [? [? [? ?]]]]] := bfield_inv _ _ _ _ E.
  by exists b, bl, atom, t.
Qed.

Lemma exec_acc_ok op n σ σ' :
  (op, n) ∈ [(ACC0, 0%nat); (ACC1, 1%nat); (ACC2, 2%nat); (ACC3, 3%nat);
             (ACC4, 4%nat); (ACC5, 5%nat); (ACC6, 6%nat); (ACC7, 7%nat)] →
  exec_acc n σ = Some σ' → ok op σ σ'.
Proof.
  move=> Hop. case: σ => pc stk a e x h /=. case E: (stk !! n) => [w|] //= [<-].
  left; left. exact: h_acc_n Hop E.
Qed.

Lemma exec_pushacc_ok op n σ σ' :
  (op, n) ∈ [(PUSHACC1, 1%nat); (PUSHACC2, 2%nat); (PUSHACC3, 3%nat); (PUSHACC4, 4%nat);
             (PUSHACC5, 5%nat); (PUSHACC6, 6%nat); (PUSHACC7, 7%nat)] →
  exec_pushacc n σ = Some σ' → ok op σ σ'.
Proof.
  move=> Hop. case: σ => pc stk a e x h. rw /exec_pushacc. case E: ((a :: stk) !! n) => [w|] //= [<-].
  left; right. exact: hx_pushacc_n Hop E.
Qed.

Lemma exec_envacc_ok op n σ σ' :
  (op, n) ∈ [(ENVACC0, 0%nat); (ENVACC1, 1%nat); (ENVACC2, 2%nat); (ENVACC3, 3%nat)] →
  exec_envacc n σ = Some σ' → ok op σ σ'.
Proof.
  move=> Hop. case: σ => pc stk a e x h /=. case E: (envfield h e n) => [w|] //= [<-].
  have [b [k [bl [He [Hk [Hb [Hbo Hw]]]]]]] := envfield_inv _ _ _ _ E.
  right. exact: hy_envacc_n_ptr Hop He Hk Hb Hbo Hw.
Qed.

Lemma exec_pushenvacc_ok op n σ σ' :
  (op, n) ∈ [(PUSHENVACC0, 0%nat); (PUSHENVACC1, 1%nat); (PUSHENVACC2, 2%nat); (PUSHENVACC3, 3%nat)] →
  exec_pushenvacc n σ = Some σ' → ok op σ σ'.
Proof.
  move=> Hop. case: σ => pc stk a e x h /=. case E: (envfield h e n) => [w|] //= [<-].
  have [b [k [bl [He [Hk [Hb [Hbo Hw]]]]]]] := envfield_inv _ _ _ _ E.
  right. exact: hy_pushenvacc_n_ptr Hop He Hk Hb Hbo Hw.
Qed.

Lemma exec_makeblock_n_ok op n σ σ' :
  (op, n) ∈ [(MAKEBLOCK1, 1%nat); (MAKEBLOCK2, 2%nat); (MAKEBLOCK3, 3%nat); (MAKEBLOCK4, 4%nat)] →
  exec_makeblock_n n σ = Some σ' → ok op σ σ'.
Proof.
  move=> Hop. case: σ => pc stk a e x h /=. case E: (opd pc) => [tag|] //=. guards; move=> [<-].
  left; left. apply: h_makeblock_n => //. exact: next_fresh.
Qed.

Lemma exec_makeblock_ok σ σ' : exec_makeblock σ = Some σ' → ok MAKEBLOCK σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. case Et: (opd (pc + 1)) => [tag|] //=.
  case: bool_decide_reflect => [?|_].
  - subst n. move=> [<-]. left; left. exact: h_makeblock_0.
  - guards; move=> [<-]. left; left. apply: h_makeblock => //. exact: next_fresh.
Qed.

Lemma exec_closure_ok σ σ' : exec_closure σ = Some σ' → ok CLOSURE σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. case Et: (opd (pc + 1)) => [ofs|] //=.
  guards; move=> [<-]. left; left. apply: h_closure => //. exact: next_fresh.
Qed.

Lemma exec_apply_k_ok op k σ σ' :
  (op, k) ∈ [(APPLY1, 1%nat); (APPLY2, 2%nat); (APPLY3, 3%nat); (APPLY4, 4%nat)] →
  exec_apply_k k σ = Some σ' → ok op σ σ'.
Proof.
  move=> Hop. case: σ => pc stk a e x h /=. guards; move=> /enter_inv [c [Hc ->]].
  left; left. exact: h_apply_k.
Qed.

Lemma exec_grab_ok σ σ' : exec_grab σ = Some σ' → ok GRAB σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [req|] //=. case: bool_decide_reflect => [?|_].
  - move=> [<-]. left; left. exact: h_grab_enough.
  - guards.
    case Ef: (frame_of _) => [[[[c e'] x'] rest]|] //= [<-].
    left; left. apply: h_grab_partial => //; [exact: frame_of_ok Ef|exact: next_fresh].
Qed.

Lemma exec_return_ok σ σ' : exec_return σ = Some σ' → ok RETURN σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. guards. case: bool_decide_reflect => [?|_].
  - case Ef: (frame_of _) => [[[[c e'] x'] rest]|] //= [<-].
    left; left. apply: h_return => //. exact: frame_of_ok Ef.
  - guards; move=> /enter_inv [c [Hc ->]]. left; left. exact: h_return_extra.
Qed.

Lemma exec_switch_ok σ σ' : exec_switch σ = Some σ' → ok SWITCH σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [sizes|] //=. case: a => [n|b|t|?|?|? ?] //=.
  - case Eo: (opd _) => [ofs|] //= [<-]. left; left. exact: h_switch_int.
  - guards. case Eb: (hblk h b) => [[tag fs]|] //=; move/hblk_ok: Eb => [Eb Ebo]. case Eo: (opd _) => [ofs|] //= [<-].
    left; left. exact: h_switch_block.
  - guards. case Eo: (opd _) => [ofs|] //= [<-]. left; left. exact: h_switch_atom.
Qed.

Lemma exec_accumulate_ok σ σ' : exec_accumulate σ = Some σ' → ok ACCUMULATE σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case: e => [?|be|?|?|?|? ?] //=.
  case Eb: (hblk h be) => [benv|] //=; move/hblk_ok: Eb => [Eb Ebo]. guards.
  case Ef: (frame_of _) => [[[[c e'] x'] rest]|] //= [<-].
  left; left. apply: h_accumulate => //; [exact: frame_of_ok Ef|exact: next_fresh].
Qed.

Lemma exec_pushaccmany_ok σ σ' : exec_pushaccmany σ = Some σ' → ok PUSHACCMANY σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [f|] //=. case Es: (opd (pc + 1)) => [s|] //=.
  guards. case Ew: (_ !! _) => [w|] //= [<-]. left; right. exact: hx_pushaccmany.
Qed.

Lemma exec_pushenvaccmany_ok σ σ' : exec_pushenvaccmany σ = Some σ' → ok PUSHENVACCMANY σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [f|] //=. case Es: (opd (pc + 1)) => [s|] //=.
  guards. case Ep: (ptr_of e) => [[be k]|] //=. have [He Hk] := ptr_of_ok _ _ _ Ep.
  case Eb: (hblk h be) => [bl|] //=; move/hblk_ok: Eb => [Eb Ebo]. case Ew: (_ !! _) => [w|] //=. guards; move=> [<-].
  right. exact: hy_pushenvaccmany_ptr.
Qed.

Lemma exec_appterm_ok σ σ' : exec_appterm σ = Some σ' → ok APPTERM σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. case Es: (opd (pc + 1)) => [s|] //=.
  guards. move=> /enter_inv [c [Hc ->]]. left; right. exact: hx_appterm.
Qed.

Lemma exec_appterm_k_ok op k σ σ' :
  (op, k) ∈ [(APPTERM1, 1%nat); (APPTERM2, 2%nat); (APPTERM3, 3%nat)] →
  exec_appterm_k k σ = Some σ' → ok op σ σ'.
Proof.
  move=> Hop. case: σ => pc stk a e x h /=. case E: (opd pc) => [s|] //=.
  guards. move=> /enter_inv [c [Hc ->]]. left; right. exact: hx_appterm_k.
Qed.

Lemma exec_restart_ok σ σ' : exec_restart σ = Some σ' → ok RESTART σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case: e => [?|be|?|?|?|? ?] //=.
  case Eb: (hblk h be) => [[tag [|f0 [|f1 [|e' args]]]]|] //=; move/hblk_ok: Eb => [Eb Ebo] [<-]. left; right. exact: hx_restart.
Qed.

Lemma exec_pushfields_ok σ σ' : exec_pushfields σ = Some σ' → ok PUSHFIELDS σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. guards.
  case: a => [?|b|?|?|?|? ?] //=. case Eb: (hblk h b) => [bl|] //=; move/hblk_ok: Eb => [Eb Ebo]. guards; move=> [<-].
  left; right. exact: hx_pushfields.
Qed.

Lemma exec_save_ok h an stk sz sv h1 : exec_save h an stk sz = Some (sv, h1) → save_stack h an stk sz sv h1.
Proof.
  rw /exec_save. case: bool_decide_reflect => [->|Hsz]; first by move=> [<- <-]; constructor.
  case E: (bfield h an 1) => [f1|] //=. guards; move=> [<- <-].
  have [b [bl [-> [Hb [Hbo Hf]]]]] := bfield_inv _ _ _ _ E.
  apply: (ss_block _ _ _ _ _ _ _ _ _ eq_refl Hb Hbo Hf) => //; [lia|exact: next_fresh].
Qed.

Lemma exec_makeswitchblock_ok σ σ' : exec_makeswitchblock σ = Some σ' → ok MAKESWITCHBLOCK σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E0: (opd pc) => [tofs|] //=. case E1: (opd (pc + 1)) => [sofs|] //=.
  case E2: (opd (pc + 2)) => [annot|] //=. case E3: (opd (pc + 3)) => [sz|] //=. guards.
  case Ea: (atom_tag_ok h a) => [[]|] //=. case Eg: (gfield h annot) => [an|] //=.
  case Es: (exec_save h an stk (Z.to_nat sz)) => [[sv h1]|] //= [<-].
  have [bm [[tm fm] [atom [t [-> [Hbm [Htm [Hfm [Ht [Ht6 Ht7]]]]]]]]]] := atom_tag_inv _ _ Ea.
  have [Han [bg [gbl [Hg [Hbg [Hgo Hw]]]]]] := gfield_inv _ _ _ Eg.
  right. eapply hy_makeswitchblock; try eassumption; [done|exact: exec_save_ok Es| |].
  - by rw !NoDup_cons !elem_of_cons !elem_of_nil; split_and!; try (exact: NoDup_nil_2); lia.
  - by repeat constructor; apply: next_fresh_ge; lia.
Qed.

Lemma exec_getglobal_ok (push : bool) σ σ' :
  exec_getglobal push σ = Some σ' → ok (if push then PUSHGETGLOBAL else GETGLOBAL) σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. case Eg: (gfield h n) => [w|] //= [<-].
  have [Hn [bg [gbl [Hg [Hbg [Hgo Hw]]]]]] := gfield_inv _ _ _ Eg.
  by right; case: push; [apply: hy_pushgetglobal|apply: hy_getglobal]; eassumption.
Qed.

Lemma exec_makeaccu_ok σ σ' : exec_makeaccu σ = Some σ' → ok MAKEACCU σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. guards.
  case Eb: (bfield _ _ _) => [w|] //=. case Ef: (frame_of _) => [[[[c e'] x'] rest]|] //= [<-].
  have [ba [abl [Ha [Hba [Hbo Hw]]]]] := bfield_inv _ _ _ _ Eb.
  right. eapply hy_makeaccu; try eassumption; [exact: frame_of_ok Ef|exact: next_fresh].
Qed.

Lemma exec_proj_ok σ σ' : exec_proj σ = Some σ' → ok PROJ σ σ'.
Proof.
  case: σ => pc stk a e x h. rw /exec_proj. case E: (opd pc) => [n|] //=. guards.
  case: a => [?|b|?|?|?|? ?] //. case Eb: (hblk h b) => [bl|] //=; move/hblk_ok: Eb => [Eb Ebo]. case: bool_decide_reflect => Ht.
  - case Ea: (atom_tag_ok h (WPtr b)) => [[]|] //= [<-].
    have [bm [[tm fm] [atom [t [[<-] [Hbm [Htm [Hfm [Htt [Ht6 Ht7]]]]]]]]]] := atom_tag_inv _ _ Ea.
    move: Hbm. rw Eb => -[?]. subst bl. rw /= in Ht. subst tm.
    right. eapply hy_proj_accu; try eassumption; try done; [lia|exact: next_fresh|apply: next_fresh_ge; lia].
  - case Ew: (_ !! _) => [w|] //= [<-]. right. exact: hy_proj.
Qed.

Lemma exec_closurerec_ok σ σ' : exec_closurerec σ = Some σ' → ok CLOSUREREC σ σ'.
Proof.
  case: σ => pc stk a e x h. rw /exec_closurerec. case E0: (opd pc) => [nf|] //=.
  case E1: (opd (pc + 1)) => [nv|] //=. case E2: (opd (pc + 2)) => [st|] //=.
  guards. move=> [<-]. right.
  apply: hy_closurerec => //; [exact: next_fresh|exact: collect_id|exact: next_fresh].
Qed.

Lemma exec_grabrec_ok σ σ' : exec_grabrec σ = Some σ' → ok GRABREC σ σ'.
Proof.
  case: σ => pc stk a e x h. rw /exec_grabrec. case E: (opd pc) => [rp|] //=. case: bool_decide_reflect => [?|_].
  { guards. case Ef: (frame_of _) => [[[[c e'] x'] rest]|] //= [<-].
    right. apply: hy_grabrec_partial => //; [exact: frame_of_ok Ef|exact: next_fresh]. }
  guards. case Ew: (stk !! _) => [w|] //=. case Ei: (is_accu_word h w) => [[]|] //=.
  - case Ef: (frame_of _) => [[[[c e'] x'] stk3]|] //=. guards; move=> [<-].
    right. apply: (hy_grabrec_accu _ _ _ _ _ _ _ _ _ _ _ (take (Z.to_nat rp) stk)) => //.
    + rw -(frame_of_ok _ _ _ _ _ Ef) (take_drop (Z.to_nat (x - rp))).
      by rw take_drop_middle.
    + rw length_take. have := lookup_lt_Some _ _ _ Ew. lia.
    + rw length_take. lia.
    + exact: next_fresh.
    + exact: collect_id.
    + exact: next_fresh.
    + exact: collect_id.
    + exact: next_fresh.
  - case Ep: (ptr_of e) => [[be k]|] //=. have [He Hk] := ptr_of_ok _ _ _ Ep.
    case Eb: (hblk h be) => [bl|] //=; move/hblk_ok: Eb => [Eb Ebo]. case Ef: (_ !! _) => [[info| | | | |]|] //=.
    guards. move=> [<-]. right. exact: hy_grabrec.
Qed.

Lemma exec_offset_ok h e n w pc stk a x : offset_env h e n = Some w →
  (opd pc = Some n → ok OFFSETCLOSURE (St pc stk a e x h) (St (pc + 1) stk w e x h) ∧
     ok PUSHOFFSETCLOSURE (St pc stk a e x h) (St (pc + 1) (a :: stk) w e x h)) ∧
  (n = 1 → ok OFFSETCLOSURE1 (St pc stk a e x h) (St pc stk w e x h) ∧
     ok PUSHOFFSETCLOSURE1 (St pc stk a e x h) (St pc (a :: stk) w e x h)).
Proof.
  move=> /offset_env_inv [b [k [bl [He [Hb [Hbo [Hk [Hk' ->]]]]]]]]. split.
  - by move=> Hn; split; right; [apply: hy_offsetclosure|apply: hy_pushoffsetclosure]; eassumption.
  - move=> ?. subst n. rw Z.mul_1_r in Hk' |- *.
    by split; right; [apply: hy_offsetclosure1|apply: hy_pushoffsetclosure1]; try eassumption; lia.
Qed.

Lemma exec_getfield_ok h a n w pc stk e x : bfield h a n = Some w →
  (n = 0%nat → ok GETFIELD0 (St pc stk a e x h) (St pc stk w e x h)) ∧
  (n = 1%nat → ok GETFIELD1 (St pc stk a e x h) (St pc stk w e x h)) ∧
  (∀ i, opd pc = Some i → 0 ≤ i → n = Z.to_nat i →
     ok GETFIELD (St pc stk a e x h) (St (pc + 1) stk w e x h)).
Proof.
  move=> /bfield_inv [b [bl [Ha [Hb [Hbo Hw]]]]]. split_and!.
  - move=> ?. subst n. left; right. apply: hx_getfield_n Ha Hb Hbo Hw. by in_list.
  - move=> ?. subst n. left; right. apply: hx_getfield_n Ha Hb Hbo Hw. by in_list.
  - move=> i Hi H0 ?. subst n. left; right. exact: hx_getfield Hi H0 Ha Hb Hbo Hw.
Qed.

(** The opcodes with an operand [n] that then read as one of the above. *)
Lemma exec_acc_arg_ok pc stk a e x h n σ' : opd pc = Some n → 0 ≤ n →
  (exec_acc (Z.to_nat n) (St (pc + 1) stk a e x h) = Some σ' → ok ACC (St pc stk a e x h) σ') ∧
  (exec_pushacc (Z.to_nat n) (St (pc + 1) stk a e x h) = Some σ' → ok PUSHACC (St pc stk a e x h) σ') ∧
  (exec_envacc (Z.to_nat n) (St (pc + 1) stk a e x h) = Some σ' → ok ENVACC (St pc stk a e x h) σ') ∧
  (exec_pushenvacc (Z.to_nat n) (St (pc + 1) stk a e x h) = Some σ' → ok PUSHENVACC (St pc stk a e x h) σ').
Proof.
  move=> Hn H0. rw /exec_acc /exec_pushacc /exec_envacc /exec_pushenvacc. split_and!.
  - case E: (stk !! _) => [w|] //= [<-]. left; left. exact: h_acc.
  - case E: (_ !! _) => [w|] //= [<-]. left; right. exact: hx_pushacc.
  - case E: (envfield _ _ _) => [w|] //= [<-]. have [b [k [bl [He [Hk [Hb [Hbo Hw]]]]]]] := envfield_inv _ _ _ _ E.
    have Ek : Z.to_nat (k + 2 + n) = (Z.to_nat k + 2 + Z.to_nat n)%nat by lia.
    rw -Ek in Hw. right. exact: hy_envacc_ptr Hn H0 He Hk Hb Hbo Hw.
  - case E: (envfield _ _ _) => [w|] //= [<-]. have [b [k [bl [He [Hk [Hb [Hbo Hw]]]]]]] := envfield_inv _ _ _ _ E.
    have Ek : Z.to_nat (k + 2 + n) = (Z.to_nat k + 2 + Z.to_nat n)%nat by lia.
    rw -Ek in Hw. right. exact: hy_pushenvacc_ptr Hn H0 He Hk Hb Hbo Hw.
Qed.

Lemma exec_const_ok op n pc stk a e x h :
  ((op, n) ∈ [(CONST0, 0); (CONST1, 1); (CONST2, 2); (CONST3, 3)] →
   ok op (St pc stk a e x h) (St pc stk (WInt n) e x h)) ∧
  ((op, n) ∈ [(PUSHCONST0, 0); (PUSHCONST1, 1); (PUSHCONST2, 2); (PUSHCONST3, 3)] →
   ok op (St pc stk a e x h) (St pc (a :: stk) (WInt n) e x h)).
Proof. by split=> Hop; left; right; constructor. Qed.

Arguments exec_acc : simpl never.
Arguments exec_pushacc : simpl never.
Arguments exec_envacc : simpl never.
Arguments exec_pushenvacc : simpl never.
Arguments enter : simpl never.

Lemma exec_substinstance_ok σ σ' :
  exec_substinstance σ = Some σ' → handler_u prog gdp SUBSTINSTANCE σ σ'.
Proof.
  case: σ => pc stk a e x h /=. case E: (opd pc) => [n|] //=. case Eg: (gfield h n) => [wu|] //=.
  have [Hn [bg [gbl [Hg [Hbg [Hgo Hw]]]]]] := gfield_inv _ _ _ Eg.
  case Ea: (inst_words h a) => [[qi li]|] //=. case Eu: (inst_words h wu) => [[qu lu]|] //=.
  case Es: (wsubst_levels h li lu) => [lr|] //=. case: bool_decide_reflect => [?|Hne] [<-].
  - subst lr. exact: hu_same E Hn Hg Hbg Hgo Hw Ea Eu Es.
  - apply: hu_fresh E Hn Hg Hbg Hgo Hw Ea Eu Es Hne _ _ _; [apply: next_fresh_ge; lia|exact: next_fresh|lia].
Qed.

Lemma exec_op_full op σ σ' : op ≠ SUBSTINSTANCE → exec_op op σ = Some σ' → ok op σ σ'.
Proof.
  case: σ => pc stk a e x h. case: op => //; move=> _; rw /exec_op.
  (* the opcodes with their own function *)
  all: lazymatch goal with
  | |- exec_acc _ _ = _ → _ => apply: exec_acc_ok; in_list
  | |- exec_pushacc _ _ = _ → _ => apply: exec_pushacc_ok; in_list
  | |- exec_envacc _ _ = _ → _ => apply: exec_envacc_ok; in_list
  | |- exec_pushenvacc _ _ = _ → _ => apply: exec_pushenvacc_ok; in_list
  | |- exec_makeblock_n _ _ = _ → _ => apply: exec_makeblock_n_ok; in_list
  | |- exec_apply_k _ _ = _ → _ => apply: exec_apply_k_ok; in_list
  | |- exec_appterm_k _ _ = _ → _ => apply: exec_appterm_k_ok; in_list
  | |- exec_makeblock _ = _ → _ => exact: exec_makeblock_ok
  | |- exec_closure _ = _ → _ => exact: exec_closure_ok
  | |- exec_grab _ = _ → _ => exact: exec_grab_ok
  | |- exec_return _ = _ → _ => exact: exec_return_ok
  | |- exec_switch _ = _ → _ => exact: exec_switch_ok
  | |- exec_accumulate _ = _ → _ => exact: exec_accumulate_ok
  | |- exec_pushaccmany _ = _ → _ => exact: exec_pushaccmany_ok
  | |- exec_pushenvaccmany _ = _ → _ => exact: exec_pushenvaccmany_ok
  | |- exec_appterm _ = _ → _ => exact: exec_appterm_ok
  | |- exec_restart _ = _ → _ => exact: exec_restart_ok
  | |- exec_pushfields _ = _ → _ => exact: exec_pushfields_ok
  | |- exec_makeswitchblock _ = _ → _ => exact: exec_makeswitchblock_ok
  | |- exec_getglobal ?b _ = _ → _ => exact: (exec_getglobal_ok b)
  | |- exec_makeaccu _ = _ → _ => exact: exec_makeaccu_ok
  | |- exec_proj _ = _ → _ => exact: exec_proj_ok
  | |- exec_closurerec _ = _ → _ => exact: exec_closurerec_ok
  | |- exec_grabrec _ = _ → _ => exact: exec_grabrec_ok
  | |- Some (St _ _ (WInt _) _ _ _) = _ → _ => move=> [<-]; apply exec_const_ok; in_list
  (* an operand *)
  | |- opd _ ≫= _ = _ → _ => case E: (opd pc) => [n|] //=; guards
  | |- _ => idtac
  end.
  all: lazymatch goal with
  | |- exec_acc _ _ = _ → _ => by apply exec_acc_arg_ok
  | |- exec_pushacc _ _ = _ → _ => by apply exec_acc_arg_ok
  | |- exec_envacc _ _ = _ → _ => by apply exec_acc_arg_ok
  | |- exec_pushenvacc _ _ = _ → _ => by apply exec_acc_arg_ok
  | |- offset_env _ _ _ ≫= _ = _ → _ =>
      case Ew: (offset_env _ _ _) => [w|] //= [<-]; by apply (exec_offset_ok _ _ _ _ _ _ _ _ Ew)
  | |- bfield _ _ _ ≫= _ = _ → _ =>
      case Ew: (bfield _ _ _) => [w|] //= [<-]; have [G0 [G1 G2]] := exec_getfield_ok _ _ _ _ pc stk e x Ew;
      first [exact: G0|exact: G1|exact: (G2 n)]
  | |- _ => idtac
  end.
  all: lazymatch goal with
  | |- Some _ = _ → _ => move=> [<-]
  | |- _ => move=> /enter_inv [c [Hc ->]]
  end.
  all: lazymatch goal with
  | |- handler_full _ _ _ PUSH _ _ => left; left; exact: h_push
  | |- handler_full _ _ _ APPLY _ _ => left; left; exact: h_apply
  | |- handler_full _ _ _ POP _ _ => left; right; exact: hx_pop
  | |- handler_full _ _ _ PUSH_RETADDR _ _ => left; right; exact: hx_push_retaddr
  | |- handler_full _ _ _ CONSTINT _ _ => left; right; exact: hx_constint
  | |- handler_full _ _ _ PUSHCONSTINT _ _ => left; right; exact: hx_pushconstint
  | |- handler_full _ _ _ OFFSETCLOSURE0 _ _ => right; exact: hy_offsetclosure0
  | |- handler_full _ _ _ PUSHOFFSETCLOSURE0 _ _ => right; exact: hy_pushoffsetclosure0
  | |- handler_full _ _ _ BRANCH _ _ => right; exact: hy_branch
  | |- handler_full _ _ _ ENSURESTACKCAPACITY _ _ => right; apply: hy_ensurestackcapacity; eassumption
  end.
Qed.

Theorem exec_op_ok op σ σ' : exec_op op σ = Some σ' → handler_pi prog acc gdp op σ σ'.
Proof.
  case: op; try by move=> H; left; left; exact: exec_op_full H.
  move=> H. right; right. case: σ H => pc stk a e x h. exact: exec_substinstance_ok.
Qed.

(** ** The handlers of primitive arrays *)

(** The operation of an OCaml closure [Block camlprim_tag [WInt i]]. *)
Definition prim_of (h : gmap blk block) (wf : word) : option arr_op :=
  match wf with
  | WPtr b =>
      match h !! b with
      | Some (Block t [WInt i]) =>
          guard (t = camlprim_tag);;
          List.find (λ op, bool_decide (Z.of_nat (arr_index op) = i))
            [Arraymake; Arrayget; Arraydefault; Arrayset; Arraycopy; Arraylength]
      | _ => None
      end
  | _ => None
  end.

Definition arr_set_outb (op : arr_op) (h : gmap blk block) (ws : list word) : bool :=
  match op, ws with
  | Arrayset, [t; i; _] =>
      match arr_handle h t, word_int i with
      | Some (l, _), Some n => bool_decide (length l ≤ int_nat n)%nat
      | _, _ => false
      end
  | _, _ => false
  end.

(** The result of the OCaml function, with a new handle at [next h]. *)
Definition exec_call_result (op : arr_op) (h : gmap blk block) (ws : list word) : option (word * gmap blk block) :=
  r ← arr_eval_words op h ws;
  match r with
  | ARval v => Some (v, h)
  | ARint i => Some (WInt (PrimInt.imm_of_int i), h)
  | ARarr l d =>
      if arr_set_outb op h ws then Some (head_or ws, h)
      else Some (WPtr (next h), <[next h := Block parray_tag (d :: l)]> h)
  end.

(** A handler that takes [k] arguments and tests the first [nt]; no
    collection. *)
Definition exec_ccall (k nt : nat) (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  let ts := take nt (a :: stk) in
  if existsb (λ w, bool_decide (is_accu_word h w = Some true)) ts then
    ofs ← opd pc; Some (St (pc + ofs) stk a e x h)
  else
    guard (forallb (λ w, bool_decide (is_accu_word h w = Some false)) ts = true);;
    n ← opd (pc + 1); wf ← gfield h n; op ← prim_of h wf;
    guard (arr_nargs op = k);; guard (k - 1 ≤ length stk)%nat;;
    '(w, h2) ← exec_call_result op h (take k (a :: stk));
    Some (St (pc + 2) (drop (k - 1) stk) w e x h2).

Definition no_refb (ws : list word) (h : gmap blk block) (t : blk) : bool :=
  forallb (λ w, bool_decide (word_blk w ≠ Some t)) ws &&
  forallb (λ kv, forallb (λ w, bool_decide (word_blk w ≠ Some t)) kv.2.(blk_fields)) (map_to_list h).

(** The adoption of a literal, with the handle at [next h]. *)
Definition exec_adopt (σ : state) : option state :=
  let 'St pc stk a e x h := σ in
  guard (opd pc = Some 0);;
  match a with
  | WPtr k =>
      match h !! k with
      | Some (Block 0 [war; d]) =>
          l ← arr_elems h war;
          let roots := stk ++ e :: ir_list gdp in
          guard (no_refb roots h k = true);;
          guard (match war with
                 | WPtr ar => no_refb (WPtr k :: d :: roots) (delete k h) ar
                 | _ => true
                 end = true);;
          Some (St (pc + 1) stk (WPtr (next h)) e x
                  (<[next h := Block parray_tag (d :: l)]>
                     (delete k (match war with WPtr ar => delete ar h | _ => h end))))
      | _ => None
      end
  | _ => None
  end.

Lemma prim_of_ok h wf op : prim_of h wf = Some op → ocaml_prim_word h wf op.
Proof using Type.
  rw /prim_of. case: wf => // b. case Eb: (h !! b) => [[t fs]|] //.
  case: fs Eb => [|w [|? ?]] Eb //; last by case: w Eb.
  case: w Eb => // i Eb.
  case: (decide (t = camlprim_tag)) => [Ht|Ht]; last by rw option_guard_False.
  subst t. rw option_guard_True //= => H. exists b. split=> //. rw Eb. move: H.
  by repeat case: bool_decide_reflect => [<- [<-] //|_].
Qed.

Lemma exec_call_result_ok op h ws w h2 :
  exec_call_result op h ws = Some (w, h2) → arr_call_result op h ws w h2.
Proof using Type.
  rw arr_call_result_unseal /arr_call_result_def /exec_call_result.
  case: (arr_eval_words op h ws) => [[v|i|l d]|] //= => [[<- <-]|[<- <-]|] //.
  have Hout : arr_set_outb op h ws = true ↔ arr_set_out op h ws.
  { rw /arr_set_outb /arr_set_out. case: op => //. case: ws => [|t [|i [|z [|? ?]]]] //.
    case Eh: (arr_handle h t) => [[l' d']|]; last by split=> // -[? [? [? [E _]]]].
    case Ei: (word_int i) => [n|]; last by split=> // -[? [? [? [_ [E _]]]]].
    split; first by move=> /bool_decide_eq_true H; exists l', d', n.
    move=> [l1 [d1 [n1 [[<- _] [[<-] H]]]]]. exact/bool_decide_eq_true. }
  case Eo: arr_set_outb => -[<- <-].
  - left. split=> //. exact/Hout.
  - right. split; first by move=> /Hout; rw Eo.
    exists (next h). split; [exact: next_fresh|done].
Qed.

Lemma exec_ccall_ok k nt σ σ' : exec_ccall k nt σ = Some σ' → ccall_step prog gdp k nt σ σ'.
Proof using Type.
  case: σ => pc stk a e x h /=. case Ex: existsb.
  - case E: (opd pc) => [ofs|] //= [<-]. move: Ex => /existsb_exists [w [/list_elem_of_In Hw /bool_decide_eq_true Hacc]].
    exact: cc_accu Hw Hacc E.
  - guards. case E: (opd (pc + 1)) => [n|] //=. case Eg: (gfield h n) => [wf|] //=.
    case Ep: (prim_of h wf) => [op|] //=. guards.
    case Er: exec_call_result => [[w h2]|] //= [<-].
    have [Hn [bg [gbl [Hg [Hbg [Hgo Hw]]]]]] := gfield_inv _ _ _ Eg.
    apply: cc_call.
    + apply/Forall_forall => w' /list_elem_of_In Hw'.
      match goal with H : forallb _ _ = true |- _ => move/forallb_forall: H => /(_ w' Hw') /bool_decide_eq_true end.
      done.
    + apply: (ccall_call_intro _ _ _ _ _ _ _ _ _ _ _ _ _ op h) => //.
      * exact: prim_of_ok.
      * exact: collect_id.
      * exact: exec_call_result_ok.
Qed.

Lemma no_refb_ok ws h t : no_refb ws h t = true → no_ref ws h None t.
Proof using Type.
  rw /no_refb => /andb_prop [/forallb_forall H1 /forallb_forall H2]. split.
  - move=> w /list_elem_of_In Hw. exact: bool_decide_eq_true_1 (H1 w Hw).
  - move=> b bl w Hb _ /list_elem_of_In Hw.
    have /H2 /forallb_forall /(_ w Hw) /bool_decide_eq_true // : List.In (b, bl) (map_to_list h).
    apply/list_elem_of_In. exact/elem_of_map_to_list.
Qed.

Lemma exec_adopt_ok σ σ' : st_pc σ - 1 ∈ lit → exec_adopt σ = Some σ' → handler_pa prog lit acc gdp MAKEBLOCK1 σ σ'.
Proof using Type.
  case: σ => pc stk a e x h /= Hl. guards. case: a => [?|k|?|?|?|? ?] //.
  case Ek: (h !! k) => [[[|t|t] [|war [|d [|? ?]]]]|] //=.
  case El: (arr_elems h war) => [l|] //=. guards. move=> [<-].
  apply: hpa_adopt => //; last exact: next_fresh.
  split; first exact: no_refb_ok.
  move=> ar Ew. subst war. exact: no_refb_ok.
Qed.

(** ** Runs *)

(** MAKEBLOCK1 0 at a position of [lit], where the machine adopts a
    literal. *)
Definition at_lit (σ : state) : bool :=
  bool_decide (st_pc σ ∈ lit) && bool_decide (opd (st_pc σ + 1) = Some 0).

Definition exec_step (σ : state) : option state :=
  w ← opd (st_pc σ); op ← Machine.opcode_of_word w; guard (w = Z.of_nat (opcode_number op));;
  let σf := St (st_pc σ + 1) (st_stack σ) (st_accu σ) (st_env σ) (st_extra σ) (st_heap σ) in
  if bool_decide (w = Z.of_nat (opcode_number MAKEBLOCK1)) && at_lit σ then exec_adopt σf else
  if camlcall_kn op is Some (k, nt) then exec_ccall k nt σf else exec_op op σf.

Definition at_stop (σ : state) : bool :=
  bool_decide (opd (st_pc σ) = Some (Z.of_nat (opcode_number STOP))).

(** Runs [σ] to STOP, in at most [fuel] steps. *)
Fixpoint exec_run (fuel : nat) (σ : state) : option state :=
  match fuel with
  | O => None
  | S fuel => if at_stop σ then Some σ else exec_step σ ≫= exec_run fuel
  end.

Lemma exec_step_ok σ σ' : exec_step σ = Some σ' → vm_step_pa prog lit acc gdp σ σ'.
Proof using Type.
  rw /exec_step. case Ew: (opd (st_pc σ)) => [w|] //=. case Eo: (Machine.opcode_of_word w) => [op|] //=.
  guards. subst w. case El: (_ && _) => H; left; exists op; split=> //.
  - move: El => /andb_prop [/bool_decide_eq_true Ew1 /andb_prop [/bool_decide_eq_true Hl _]].
    have Eop : op = MAKEBLOCK1 by move: Eo; rw Ew1 => /= -[].
    subst op. apply: (exec_adopt_ok (Loop.fetched σ) σ' _ H). by rw /Loop.fetched /= Z.add_simpl_r.
  - case Ek: (camlcall_kn op) H => [[k nt]|] H.
    + apply: hpa_call Ek _. exact: exec_ccall_ok.
    + apply: hpa_pi; last exact: exec_op_ok.
      move=> [Eop [Hl Ho]]. subst op. move: El Hl Ho. rw /at_lit /Loop.fetched /= Z.add_simpl_r => El Hl Ho.
      by move: El; rw !bool_decide_eq_true_2.
Qed.

Theorem exec_run_ok fuel σ σ' : exec_run fuel σ = Some σ' →
  rtc (vm_step_pa prog lit acc gdp) σ σ' ∧ final prog σ' (st_accu σ').
Proof.
  elim: fuel σ => [|fuel IH] σ //=. case Es: (at_stop σ).
  - move=> [<-]. split; first exact: rtc_refl. split=> //. exact: bool_decide_eq_true_1 Es.
  - case E: (exec_step σ) => [σ1|] //= /IH [Hr Hf]. split=> //. exact: rtc_l (exec_step_ok _ _ E) Hr.
Qed.

End exec.
