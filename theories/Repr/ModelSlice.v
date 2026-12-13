(** * Preconditions of the slice handlers GRAB, CLOSURE, SWITCH, ACCUMULATE
    and MAKEBLOCK, derived from the L3 handler relation ([Repr/Model.v]) *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
Local Open Scope Z_scope.

Section handlers.
  Context (prog : list Z).

  (** GRAB, partial application, in the form of the C post-condition. *)
  Lemma handler_grab_partial' pc stk a e x h req b c e' x' rest :
    0 ≤ pc → prog !! Z.to_nat pc = Some req → x < req → 0 ≤ x →
    drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest → h !! b = None →
    handler prog GRAB (St pc stk a e x h)
      (St c (drop (S (Z.to_nat x + 3)) stk) (WPtr b) e' x'
          (<[b := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: e :: take (S (Z.to_nat x)) stk)]> h)).
  Proof.
    move=> ? ? ? ? Hd ?.
    have -> : S (Z.to_nat x + 3) = (Z.to_nat (1 + x) + 3)%nat by lia.
    have -> : S (Z.to_nat x) = Z.to_nat (1 + x) by lia.
    rw -drop_drop Hd /=. apply: h_grab_partial; try done; try lia. by apply operand_lookup.
  Qed.

  (** The same, with the frame position as Lithium normalises it. *)
  Lemma handler_grab_partial_S pc stk a e x h req b c e' x' rest :
    0 ≤ pc → prog !! Z.to_nat pc = Some req → x < req → 0 ≤ x →
    drop (S (Z.to_nat x)) stk = WRet c :: e' :: WInt x' :: rest → h !! b = None →
    handler prog GRAB (St pc stk a e x h)
      (St c (drop (S (Z.to_nat x + 3)) stk) (WPtr b) e' x'
          (<[b := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: e :: take (S (Z.to_nat x)) stk)]> h)).
  Proof.
    move=> ? ? ? ? Hd ?. apply: handler_grab_partial' => //.
    by have -> : Z.to_nat (1 + x) = S (Z.to_nat x) by lia.
  Qed.
End handlers.

(** Inversion of a handler step for a fixed opcode: the cases of the
    opcode tables ([(op, n) ∈ [...]]) of other opcodes are contradictory. *)
Ltac vm_inv H :=
  inversion H; subst;
  try (exfalso; match goal with Hm : (_, _) ∈ _ |- _ =>
         repeat (apply elem_of_cons in Hm as [Hm|Hm]; [discriminate Hm|]);
         by apply elem_of_nil in Hm end).

Lemma operand_Some prog i n : operand prog i = Some n → 0 ≤ i ∧ prog !! Z.to_nat i = Some n.
Proof. rw /operand. by case_bool_decide. Qed.

(** The preconditions of the C handlers ([c/src/vm_slice.c]). *)
Lemma pre_GRAB prog pc0 stk a e x h σ' :
  handler prog GRAB (St pc0 stk a e x h) σ' → c_ok prog GRAB (St pc0 stk a e x h) →
  ∃ req, 2 ≤ pc0 ∧ prog !! Z.to_nat pc0 = Some req ∧ 0 ≤ x ≤ tagged_max ∧
    (x < req → 0 ≤ x ∧ ∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest).
Proof.
  move=> Hh Hc. rw /c_ok /= in Hc. case: Hc => Hpc Hx. vm_inv Hh;
    match goal with H : operand prog _ = Some ?r |- _ =>
      case: (operand_Some _ _ _ H) => _ Hr; exists r end.
  - split_and! => //; lia.
  - split_and! => //; try lia. move=> _. split; [lia|]. by do 4 eexists.
Qed.

Lemma bool_decide_gt0 (n : Z) : bool_decide (n > 0) = bool_decide (0 < n).
Proof. apply bool_decide_ext. lia. Qed.

Section closure.
  Context (prog : list Z).

  Lemma handler_closure' pc stk a e x h nv ofs b :
    0 ≤ pc → prog !! Z.to_nat pc = Some nv → prog !! Z.to_nat (pc + 1) = Some ofs → 0 ≤ nv →
    (Z.to_nat nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat → h !! b = None →
    handler prog CLOSURE (St pc stk a e x h)
      (St (pc + 2) (drop (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x
          (<[b := Block Closure_tag (WCode (pc + 1 + ofs) :: WInt 2 ::
                   take (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h)).
  Proof.
    move=> ? Hn Ho ? Hl ?. rw bool_decide_gt0 in Hl *.
    apply: (h_closure prog pc stk a e x h nv ofs b) => //; apply operand_lookup => //; lia.
  Qed.
End closure.

Lemma pre_CLOSURE prog pc0 stk a e x h σ' :
  handler prog CLOSURE (St pc0 stk a e x h) σ' → c_ok prog CLOSURE (St pc0 stk a e x h) →
  ∃ nv ofs, 0 ≤ pc0 ∧ prog !! Z.to_nat pc0 = Some nv ∧
    prog !! Z.to_nat (pc0 + 1) = Some ofs ∧ 0 ≤ nv ∧ 2 + nv < 2 ^ 31 ∧
    0 ≤ pc0 + 1 + ofs ≤ Z.of_nat (length prog) ∧
    (Z.to_nat nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat.
Proof.
  move=> Hh Hc. rw /c_ok /= in Hc. vm_inv Hh.
  match goal with H1 : operand prog _ = Some ?n, H2 : operand prog (_ + 1) = Some ?o |- _ =>
    case: (Hc n o H1 H2) => ??; case: (operand_Some _ _ _ H1) => ??; case: (operand_Some _ _ _ H2) => ??;
    exists n, o end.
  rw bool_decide_gt0. split_and! => //; cbv zeta in *; lia.
Qed.

(** ** ACCUMULATE *)

(** The block of a pointer word, and the fields of the block of [w] in [h]
    (as the loop invariants of the C code state them). *)
Definition wptr_blk (w : word) : blk := match w with WPtr b => b | _ => 1%positive end.
Definition env_fields (h : gmap blk block) (w : word) : list word :=
  match w with
  | WInfix b k => drop (Z.to_nat k) (from_option blk_fields [] (h !! b))
  | _ => from_option blk_fields [] (h !! wptr_blk w)
  end.
(** Not unfolded by [simpl]: the loop invariants and specifications state
    [env_fields h (WPtr b)], which [vm_env_rw] (RulesSlice.v) rewrites. *)
Arguments env_fields : simpl never.

(** The fields from field [k] on, for a pointer to field [k]. *)
Lemma env_fields_ptr_word h b k bl :
  h !! b = Some bl → env_fields h (ptr_word b k) = drop (Z.to_nat k) bl.(blk_fields).
Proof. move=> Hb. rw /ptr_word. case_bool_decide as E; rw /env_fields /= Hb //. subst k. by rw drop_0. Qed.

(** A collection keeps the blocks of the roots. *)
Lemma collect_root_word ws h h2 w b : collect ws h h2 → w ∈ ws → word_blk w = Some b → h2 !! b = h !! b.
Proof.
  move=> [R [HR [_ ->]]] Hw Hb. have ? := HR w b Hw Hb.
  case E: (h !! b) => [bl|].
  - apply map_lookup_filter_Some. split; [done|]. done.
  - apply map_lookup_filter_None. by left.
Qed.

Lemma collect_root ws h h2 b : collect ws h h2 → WPtr b ∈ ws → h2 !! b = h !! b.
Proof.
  move=> [R [HR [_ ->]]] Hb. have ? := HR (WPtr b) b Hb eq_refl.
  case E: (h !! b) => [bl|].
  - apply map_lookup_filter_Some. split; [done|]. done.
  - apply map_lookup_filter_None. by left.
Qed.

Lemma pre_ACCUMULATE prog pc0 stk a e x h σ' :
  handler prog ACCUMULATE (St pc0 stk a e x h) σ' →
  ∃ be benv c e' x' rest, e = WPtr be ∧ h !! be = Some benv ∧ 0 ≤ x ∧
    drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: rest.
Proof. move=> Hh. vm_inv Hh. by do 6 eexists. Qed.

Lemma handler_accumulate' prog pc stk a be x h benv b c e' x' rest :
  h !! be = Some benv → 0 ≤ x →
  drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: rest → h !! b = None →
  handler prog ACCUMULATE (St pc stk a (WPtr be) x h)
    (St c (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e' x'
        (<[b := Block Closure_tag (env_fields h (WPtr be) ++ take (Z.to_nat (x + 1)) stk)]> h)).
Proof.
  move=> Hbe ? Hd ?. rw /env_fields /= Hbe /= -drop_drop Hd /=.
  exact: h_accumulate.
Qed.

Lemma handler_accumulate2 prog pc stk a be x h benv b c e' x' rest m :
  m = Z.to_nat (x + 1) → h !! be = Some benv → 0 ≤ x →
  drop m stk = WRet c :: e' :: WInt x' :: rest → h !! b = None →
  handler prog ACCUMULATE (St pc stk a (WPtr be) x h)
    (St c (drop (m + 3) stk) (WPtr b) e' x'
        (<[b := Block Closure_tag (blk_fields benv ++ take m stk)]> h)).
Proof. move=> -> Hbe ? Hd ?. rw -drop_drop Hd /=. exact: h_accumulate. Qed.

(** ** MAKEBLOCK *)
Lemma pre_MAKEBLOCK prog pc0 stk a e x h σ' :
  handler prog MAKEBLOCK (St pc0 stk a e x h) σ' → c_ok prog MAKEBLOCK (St pc0 stk a e x h) →
  ∃ ws tag, 0 ≤ pc0 ∧ prog !! Z.to_nat pc0 = Some ws ∧ prog !! Z.to_nat (pc0 + 1) = Some tag ∧
    0 ≤ ws ∧ 0 ≤ tag < 256 ∧ (Z.to_nat ws - 1 ≤ length stk)%nat.
Proof.
  move=> Hh Hc. rw /c_ok /= in Hc. vm_inv Hh;
    match goal with H1 : operand prog _ = Some ?n, H2 : operand prog (_ + 1) = Some ?t |- _ =>
      let Ht := fresh "Ht" in
      have Ht := Hc t H2; case: (operand_Some _ _ _ H1) => ??; case: (operand_Some _ _ _ H2) => ??;
      exists n, t end; (split; [done|]); (split; [done|]); (split; [done|]); simpl; lia.
Qed.

(** Both cases, in the form of the C post-condition. *)
Lemma handler_makeblock' prog pc stk a e x h ws tag b :
  0 ≤ pc → prog !! Z.to_nat pc = Some ws → prog !! Z.to_nat (pc + 1) = Some tag → 0 ≤ ws →
  (Z.to_nat ws - 1 ≤ length stk)%nat → h !! b = None →
  handler prog MAKEBLOCK (St pc stk a e x h)
    (St (pc + 2) (drop (Z.to_nat ws - 1) stk) (if bool_decide (ws = 0) then WAtom tag else WPtr b) e x
        (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (Z.to_nat ws - 1) stk)]> h)).
Proof.
  move=> ? Hw Ht ? ? ?. case_bool_decide as Hz.
  - subst. rw /= drop_0. apply: h_makeblock_0; apply operand_lookup => //; lia.
  - apply: h_makeblock => //; try (apply operand_lookup => //; lia). lia.
Qed.

Lemma handler_makeblock_zero prog pc stk a e x h tag :
  0 ≤ pc → prog !! Z.to_nat pc = Some 0 → prog !! (Z.to_nat pc + 1)%nat = Some tag →
  handler prog MAKEBLOCK (St pc stk a e x h) (St (pc + 2) stk (WAtom tag) e x h).
Proof.
  move=> ? ? Ht. apply: h_makeblock_0; apply operand_lookup => //; [lia|].
  by rw Z2Nat.inj_add.
Qed.

Lemma handler_makeblock_pos prog pc stk a e x h ws tag b :
  ws ≠ 0 → 0 ≤ ws → 0 ≤ pc → prog !! Z.to_nat pc = Some ws → prog !! (Z.to_nat pc + 1)%nat = Some tag →
  (Z.to_nat ws - 1 ≤ length stk)%nat → h !! b = None →
  handler prog MAKEBLOCK (St pc stk a e x h)
    (St (pc + 2) (drop (Z.to_nat ws - 1) stk) (WPtr b) e x
        (<[b := Block tag (a :: take (Z.to_nat ws - 1) stk)]> h)).
Proof.
  move=> ? ? ? ? Ht ? ?. apply: h_makeblock => //; try (apply operand_lookup => //; lia).
  - apply operand_lookup; [lia|]. by rw Z2Nat.inj_add.
  - lia.
Qed.
