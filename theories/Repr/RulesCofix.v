(** * Lithium rules for the cofixpoint handlers (c/src/vm_cofix.c)

    Imported by vm_cofix.c for its proofs. [caml_modify] (vm_state.h)
    writes a field of a block of the heap: the C takes the block out of
    [heap_own] to compute the field's address ([Rules.type_cast_vmword_ptr]),
    and [subsume_heap_own_delete_setfield] puts it back with the field
    written, as the heap [ModelCofix.setfield_heap] of the specifications. *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelCofix Types Rules.
Local Open Scope Z_scope.
Set Default Proof Using "Type".

Section rules.
  Context `{!typeG Σ}.

  Lemma heap_own_setfield L h b blk n w :
    h !! b = Some blk → b ∈ dom (vl_addr L) →
    heap_own L (delete b h) -∗
    block_hdr (addr_of L b) (length blk.(blk_fields)) blk.(blk_tag) -∗
    (addr_of L b) ◁ₗ array value_ly (<[Z.to_nat n := w @ vmword L]> (blk.(blk_fields) `at_type` vmword L)) -∗
    heap_own L (setfield_heap h (WPtr b) n w).
  Proof.
    iIntros (Hb Hdom) "Hh Hhdr Harr". rw /setfield_heap Hb.
    rw /heap_own -insert_delete_eq big_sepM_insert; last exact: lookup_delete_eq.
    iFrame "Hh". iSplit; first done. rw /block_own /= length_insert list_fmap_insert. iFrame.
  Qed.

  (** Putting back a block taken out by [type_cast_vmword_ptr], with field
      [n] written by [caml_modify]. Tried before [subsume_heap_own_delete],
      whose goal pattern is more general. *)
  Lemma subsume_heap_own_delete_setfield A M L1 h1 b (L2 : A → vmlay) h2 b2 n w T :
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ ⌜b = b2 x⌝ ∗
      li_tactic (vm_find_block h1 b) (λ ob,
        match ob with
        | Some blk =>
            ⌜b ∈ dom (vl_addr L1)⌝ ∗
            block_hdr (addr_of L1 b) (length blk.(blk_fields)) blk.(blk_tag) ∗
            (addr_of L1 b) ◁ₗ array value_ly
              (<[Z.to_nat (n x) := (w x) @ vmword L1]> (blk.(blk_fields) `at_type` vmword L1)) ∗ T x
        | None => False
        end))
    ⊢ subsume (heap_own L1 (delete b h1)) M
        (λ x : A, heap_own (L2 x) (setfield_heap (h2 x) (WPtr (b2 x)) (n x) (w x))) T.
  Proof.
    iIntros "(%x & -> & -> & -> & HT) Hh". iExists x. rw /li_tactic /vm_find_block.
    case Hlk: (h2 x !! b2 x) => [blk|]; [|by iDestruct "HT" as %[]].
    iDestruct "HT" as "(% & Hhdr & Harr & HT)". iFrame "HT". iModIntro.
    iApply (heap_own_setfield with "Hh Hhdr Harr"); done.
  Qed.
  Definition subsume_heap_own_delete_setfield_inst := [instance subsume_heap_own_delete_setfield].
  Global Existing Instance subsume_heap_own_delete_setfield_inst | 2.
End rules.
