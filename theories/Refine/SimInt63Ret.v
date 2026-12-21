(** * L3 to L2: the arguments of a check are not return addresses

    The handlers of the operations on primitive integers test
    [Is_uint63 = Is_long], the low bit of a word, on [accu] and [sp[0]]
    (rocq_uint63_native.h:10, [CheckInt2], rocq_interp.c:224-234). A return
    address stored on the stack ([StoreRA(p)], [WRet c] in the L3 model) is
    an odd word: the C would compute on it, while the model
    ([ModelInt63.is_long]) takes the fallback. So the condition [c_ok_i] of
    a check (Repr/ModelInt63.v) asks that neither [accu] nor [sp[0]] is a
    return address, an assumption of the VM made explicit: compiled code
    never passes a return address to a primitive operation.

    This file discharges it from L2, where [Vretaddr] values do exist (the
    stack words that MAKESWITCHBLOCK copies into the block of a stuck
    match, which an untyped program could read back with GETFIELD): the
    L3 word [WRet c] represents an L2 return address or a foreign value
    only ([repr_val_wret]); L2's check is stuck on a foreign value
    and on a saved count [Vextra n], whose word is the immediate
    [WInt n] (Machine/Machine.v, [is_opaque]); and the runs of compiled code never reach a check
    with an L2 return address in [accu] or [sp[0]] ([Dyn.dyn_instr] of
    [Icheckint63], from the L1–L2 simulation, Compile/Sim.v
    [vrel_not_retaddr]: no L1 value is related to one). The last fact is
    the hypothesis [l2_noret] here.

    - [repr_val_wret]: what a return address represents.
    - [check_args_not_ret]: the conjuncts of [c_ok_i] on [accu] and
      [sp[0]], from the L2 state of the check; [l2_noret_g] and
      [vals_not_ret]: the same for the ten other operations
      ([ModelInt63.c_ok_ig]), on [accu] and their stack arguments. *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
From VMC.Refine Require Import Repr.
Local Open Scope Z_scope.

(** The L2 arguments of a check are not return addresses (the condition
    of [Dyn.dyn_instr] on [Icheckint63]). *)
Definition l2_noret (s : M.state) : Prop :=
  (∀ cp, M.st_accu s ≠ Vretaddr cp) ∧ (∀ cp sp, M.st_sp s ≠ SVal (Vretaddr cp) :: sp).

(** The same for the ten other operations, of arity [k + 1]: [accu] and
    the [k] stack arguments (the condition of [Dyn.dyn_instr] on
    [Icheckint63g]). *)
Definition l2_noret_g (k : nat) (s : M.state) : Prop :=
  (∀ cp, M.st_accu s ≠ Vretaddr cp) ∧ (∀ cp, ¬ In (SVal (Vretaddr cp)) (firstn k (M.st_sp s))).

Section ret.
  Context (acc_pc : Z) (fw : nat → word).
  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).

  (** A return address represents an L2 return address ([RRetaddr]) or a
      foreign value whose word it is ([RForeign]: [fgn_ok] does not
      exclude it); no other rule gives a [WRet] ([ptr_word] is a pointer). *)
  Lemma repr_val_wret {m} h v c :
    repr_val m h v (WRet c) → (∃ cp, v = Vretaddr cp) ∨ (∃ k, v = Vforeign k).
  Proof.
    move=> H. inversion H; subst; try by [left; eexists|right; eexists].
    all: match goal with E : ptr_word _ _ = WRet _ |- _ => move: E; rw /ptr_word; by case_bool_decide end.
  Qed.

  Lemma repr_val_not_ret {m} h v w :
    repr_val m h v w → (∀ cp, v ≠ Vretaddr cp) → (∀ k, v ≠ Vforeign k) → ∀ c, w ≠ WRet c.
  Proof.
    move=> Hr Hn Hf c E. subst w.
    case: (repr_val_wret _ _ _ Hr) => [[cp E]|[k E]]; [exact: Hn E|exact: Hf E].
  Qed.

  (** The conjuncts of [c_ok_i] on the arguments of a check: [accu] and
      [sp[0]] represent L2 values that are neither return addresses
      ([l2_noret]) nor foreign values (the check is not stuck). *)
  Lemma check_args_not_ret {m} h accu a y sp' stk :
    repr_val m h accu a → Forall2 (repr_item m h) (SVal y :: sp') stk →
    (M.is_opaque accu || M.is_opaque y) = false →
    (∀ cp, accu ≠ Vretaddr cp) → (∀ cp sp, SVal y :: sp' ≠ SVal (Vretaddr cp) :: sp) →
    (∀ c, a ≠ WRet c) ∧ (∀ c rest, stk ≠ WRet c :: rest).
  Proof.
    move=> Ha Hst Hf Hna Hny.
    have [Hfa Hfy] : (∀ k, accu ≠ Vforeign k) ∧ (∀ k, y ≠ Vforeign k).
    { by split=> k E; subst; move: Hf => /=; [|rw Bool.orb_true_r]. }
    have Hny' : ∀ cp, y ≠ Vretaddr cp by move=> cp E; subst y; exact: (Hny cp sp').
    split; first exact: repr_val_not_ret Ha Hna Hfa.
    move=> c rest E. subst stk. inversion Hst as [|? ? ? ? Hy _]; subst.
    exact: repr_val_not_ret Hy Hny' Hfy c eq_refl.
  Qed.

  (** The same on a list of arguments (those of [Icheckint63g]). *)
  Lemma vals_not_ret {m} h vs ws :
    Forall2 (repr_val m h) vs ws → existsb M.is_opaque vs = false →
    (∀ cp, ¬ In (Vretaddr cp) vs) → ∀ c, WRet c ∉ ws.
  Proof.
    elim=> [|v w vs' ws' Hv _ IH] /= Hop Hn c; first exact: not_elem_of_nil.
    case Ev: (M.is_opaque v) Hop => //= Hop.
    rw elem_of_cons => -[E|H].
    - subst w.
      have Hnr : ∀ cp, v ≠ Vretaddr cp by move=> cp E; subst; apply: (Hn cp); left.
      have Hnf : ∀ k, v ≠ Vforeign k by move=> k E; subst.
      exact: repr_val_not_ret Hv Hnr Hnf c eq_refl.
    - apply: IH Hop _ c H. move=> cp Hin. apply: (Hn cp). by right.
  Qed.
End ret.
