(** * The specifications of the C handlers of primitive integers

    The definitions that the specifications of c/src/vm_int63.h use, on top
    of the L3 model of these handlers ([ModelInt63.handler_i]):

    - [apply2_pre]: what the fallback of [CheckInt2()] needs (the operand,
      the constant's global value and its code, the extra arguments as a
      tagged integer); [prim_apply2]: the step of that fallback, [*--sp =
      accu; accu = Field(rocq_global_data, *pc++)] followed by the code at
      [apply2] (rocq_interp.c:224-231, 551-566), as [hi_apply] makes it.
    - [word_int]: the integer of an immediate.
    - [i_run]: a step of [handler_i] followed by the collections of the
      stack check (the [goto check_stack] of APPLY2), the postcondition of
      each [step_CHECK<OP>INT63].
    - [c_long w]: the C test [Is_long(w)] on the word [w]: the immediates
      and the return addresses ([StoreRA(p)] is odd). The handlers require
      that neither [accu] nor [sp[0]] is a return address, so that this
      test agrees with [ModelInt63.is_long]. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap relations.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes Capacity PrimInt.
From VMC.Repr Require Import Model ModelInt63.
Local Open Scope Z_scope.

(** The integer of an immediate. *)
Definition word_int (w : word) : Z := if w is WInt n then n else 0.

(** [Is_long(w)] in C. *)
Definition c_long (w : word) : bool := match w with WInt _ | WRet _ => true | _ => false end.

(** What the fallback needs, at the operand [pc] (the slot of the constant
    in the global data). *)
Definition apply2_pre (prog : list Z) (gdp : iroots) (pc : Z) (h : gmap blk block) (x : Z) : Prop :=
  ∃ n bg gbl b k bl c, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
    ir_gdata gdp = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧
    gbl.(blk_fields) !! Z.to_nat n = Some (ptr_word b k) ∧ 0 ≤ k ∧
    h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max.

(** The step of the fallback ([hi_apply] without its opcode). *)
Inductive prim_apply2 (prog : list Z) (gdp : iroots) : state → state → Prop :=
| pa2 pc y rest accu env x h n bg gbl g c :
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
    closure_code (St pc (y :: rest) accu env x h) g = Some c →
    prim_apply2 prog gdp (St pc (y :: rest) accu env x h)
      (St c (accu :: y :: WRet (pc + 1) :: env :: WInt x :: rest) g g 1 h).

Lemma prim_apply2_handler prog acc gdp op pop σ σ' :
  prim_op_of_opcode op = Some pop → prim_apply2 prog gdp σ σ' →
  (∀ y rest, σ.(st_stack) = y :: rest → ¬ (is_long σ.(st_accu) ∧ is_long y)) →
  handler_i prog acc gdp op σ σ'.
Proof.
  move=> Hop [pc y rest accu env x h n bg gbl g c Hn Hn0 Hg Hgbl Hgo Hf Hc] /= Hl.
  have Hl' := Hl y rest eq_refl.
  by apply: (hi_apply prog acc gdp op pop pc (y :: rest) accu env x h n bg gbl g c y rest).
Qed.

(** The postcondition of a handler: its step, then collections. *)
Definition i_run (prog : list Z) (acc : Z) (gdp : iroots) (op : opcode) (σ σ2 : state) : Prop :=
  ∃ σ', handler_i prog acc gdp op σ σ' ∧ rtc (gc_step_full gdp) σ' σ2.
