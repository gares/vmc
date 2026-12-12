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
  ∃ req, 2 ≤ pc0 ∧ prog !! Z.to_nat pc0 = Some req ∧ x + 4 ≤ Max_young_wosize ∧
    (x < req → 0 ≤ x ∧ ∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest).
Proof.
  move=> Hh [Hpc Hx]. vm_inv Hh;
    match goal with H : operand prog _ = Some ?r |- _ =>
      case: (operand_Some _ _ _ H) => _ Hr; exists r end.
  - split_and! => // ?. lia.
  - split_and! => // _. split; [lia|]. by do 4 eexists.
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
    prog !! Z.to_nat (pc0 + 1) = Some ofs ∧ 0 ≤ nv ∧ 2 + nv ≤ Max_young_wosize ∧
    0 ≤ pc0 + 1 + ofs ≤ Z.of_nat (length prog) ∧
    (Z.to_nat nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat.
Proof.
  move=> Hh Hc. rw /c_ok /= in Hc. vm_inv Hh.
  match goal with H1 : operand prog _ = Some ?n, H2 : operand prog (_ + 1) = Some ?o |- _ =>
    case: (Hc n o H1 H2) => ??; case: (operand_Some _ _ _ H1) => ??; case: (operand_Some _ _ _ H2) => ??;
    exists n, o end.
  rw bool_decide_gt0. split_and! => //; cbv zeta in *; lia.
Qed.
