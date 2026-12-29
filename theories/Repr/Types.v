(** * RefinedC types refining the L3 model ([Repr/Model.v])

    - [vmlay]: where the L3 state lives in memory (bytecode array, VM stack,
      address of every live block). The address map [vl_addr] is what a
      moving GC changes: an allocation returns a new [vmlay] (see the spec of
      [rocq_alloc_small] in [c/src/vm_runtime.h]).
    - [vmword L]: a C [value] that represents an L3 [word] under [L].
    - [block_own L l blk]: the header and the fields of a block at address [l]
      (Repr/TypesBlock.v, re-exported here).
    - [heap_own L h]: every block of the L3 heap [h] at its address in [L]:
      [block_own] for an [ordinary_block], the trusted [pseudo_own] of
      Repr/ModelParray.v for a pseudo-tag block ([blk_own]).
    - [stack_tys L σ]: the element types of the VM stack array.

    Rooting discipline ("unrooted values"). A [w @ vmword L] in a C local is
    only meaningful while [L] is the current layout. Every allocation returns
    a fresh layout [L'] about which nothing is known except for the roots
    (registers, VM stack, heap) that the allocator re-types at [L']. The types
    [vmword L] and [vmword L'] are unrelated for RefinedC (no subsumption
    between them), so using a stale, unrooted value after an allocation is a
    type error. *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model.
From VMC.Repr Require Export TypesBlock.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import ModelParray.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** The largest VM stack, in words (exclusive): the stack array of
    [vl_cap L] words lies in the 64-bit address space, so
    [8 * vl_cap L < 2^64] ([stack_cap_lt] derives it from the stack array).
    It bounds the ghost capacity of the loop's runs (Repr/Loop.v), hence
    [rocq_extra_args], which counts arguments on the stack
    (Refine/Safe.v, [l2_pending]). *)
Definition stack_max : Z := 2 ^ 61.

Lemma stack_max_tagged : stack_max < tagged_max.
Proof. unfold stack_max, tagged_max. by vm_compute. Qed.

(** Number of free words below [sp]. A definition (not unfolded by [simpl]),
    so that Lithium can instantiate the stack of a [vm_state] by unification. *)
Definition stack_free (L : vmlay) (ws : list word) : nat := (vl_cap L - length ws)%nat.

Section types.
  Context `{!typeG Σ}.

  (** The memory of a block of a pseudo-tag at [l]: the trusted resources
      of Repr/ModelParray.v. *)
  Definition pseudo_own (L : vmlay) (l : loc) (bl : block) : iProp Σ :=
    if decide (bl.(blk_tag) = parray_tag) then
      match bl.(blk_fields) with d :: ws => parray_at L l ws d | [] => False%I end
    else if decide (bl.(blk_tag) = camlprim_tag) then
      match bl.(blk_fields) with
      | [WInt i] => (∃ op, ⌜i = Z.of_nat (arr_index op)⌝ ∗ ocaml_prim_closure l op)%I
      | _ => False%I
      end
    else False%I.

  Definition blk_own (L : vmlay) (l : loc) (bl : block) : iProp Σ :=
    if decide (ordinary_block bl) then block_own L l bl else pseudo_own L l bl.

  Definition heap_own (L : vmlay) (h : gmap blk block) : iProp Σ :=
    [∗ map] b ↦ blk ∈ h, ⌜b ∈ dom L.(vl_addr)⌝ ∗ blk_own L (addr_of L b) blk.

  Lemma blk_own_ordinary L l bl : ordinary_block bl → blk_own L l bl ⊣⊢ block_own L l bl.
  Proof. move=> H. rw /blk_own decide_True //. Qed.

  Lemma blk_own_pseudo L l bl : ¬ ordinary_block bl → blk_own L l bl ⊣⊢ pseudo_own L l bl.
  Proof. move=> H. rw /blk_own decide_False //. Qed.

  (** The header that a pseudo-tag block shows ([parray_at_hdr],
      [ocaml_prim_closure_hdr]), and the rest of its memory. *)
  Definition pseudo_hdr (bl : block) (t : Z) : Prop :=
    (bl.(blk_tag) = parray_tag ∧ t = 0) ∨ (bl.(blk_tag) = camlprim_tag ∧ t = Closure_tag).

  Definition pseudo_rest (L : vmlay) (l : loc) (bl : block) (n t : Z) : iProp Σ :=
    (block_hdr l n t -∗ pseudo_own L l bl)%I.

  Lemma pseudo_own_open L l bl :
    pseudo_own L l bl ⊢ ∃ n t, ⌜pseudo_hdr bl t⌝ ∗ block_hdr l n t ∗ pseudo_rest L l bl n t.
  Proof.
    rw /pseudo_own /pseudo_rest /pseudo_hdr. case: bl => t fs /=.
    case: (decide (t = parray_tag)) => [->|Ht].
    - case: fs => [|d ws]; first by iIntros "[]".
      iIntros "H". iDestruct (parray_at_hdr with "H") as "[Hh Hr]".
      iExists 1, 0. iFrame "Hh". iSplit; first by iPureIntro; left.
      iIntros "Hh". iDestruct ("Hr" with "Hh") as "$".
    - case: (decide (t = camlprim_tag)) => [->|Ht2]; last by iIntros "[]".
      case: fs => [|w [|w' ws]] /=; [by iIntros "[]"| |by case: w => *; iIntros "[]"].
      case: w => [i|?|?|?|?|? ?] /=; try by iIntros "[]".
      iIntros "[%op [-> H]]". have [n Hn] := ocaml_prim_closure_hdr l op.
      iDestruct (Hn with "H") as "[Hh Hr]".
      iExists n, Closure_tag. iFrame "Hh". iSplit; first by iPureIntro; right.
      iIntros "Hh". rw /pseudo_own /=. iExists op. iSplit; first done. by iApply "Hr".
  Qed.

  (** ** The VM stack

      The stack array covers [rocq_stack_low .. rocq_stack_high]; the
      [vl_cap - length stack] words below [sp] are free. *)
  Definition stack_tys (L : vmlay) (ws : list word) : list type :=
    replicate (stack_free L ws) (uninit value_ly) ++ (ws `at_type` vmword L)%I.

  (** The type of [sp]: a pointer into the stack array at the first used
      word. Kept folded (unlike [array_ptr]) in [struct vm_state], so that
      Lithium can infer the stack of a [vm_state] by unification. *)
  Definition stkptr (L : vmlay) (ws : list word) : type :=
    array_ptr value_ly (vl_stk L) (stack_free L ws) (vl_cap L).

  (** Lithium support for [heap_own]: found by its layout, matched by equality. *)
  Definition FindHeapOwn := {| fic_A := iProp Σ; fic_Prop P := P; |}.
  Global Instance related_to_heap_own A (L : A → vmlay) h :
    RelatedTo (λ x : A, heap_own (L x) (h x)) := {| rt_fic := FindHeapOwn |}.

  Lemma find_in_context_heap_own T:
    find_in_context FindHeapOwn T :-
      pattern: L h, heap_own L h; return T (heap_own L h).
  Proof. iDestruct 1 as (L h) "[Hb HT]". iExists (heap_own _ _). iFrame. Qed.
  Definition find_in_context_heap_own_inst :=
    [instance find_in_context_heap_own with FICSyntactic].
  Global Existing Instance find_in_context_heap_own_inst | 1.

  Lemma subsume_heap_own A M L1 L2 h1 h2 T:
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ T x)
    ⊢ subsume (heap_own L1 h1) M (λ x : A, heap_own (L2 x) (h2 x)) T.
  Proof. iIntros "[% [-> [-> ?]]] ? !>". iExists _. iFrame. Qed.
  Definition subsume_heap_own_inst := [instance subsume_heap_own].
  Global Existing Instance subsume_heap_own_inst | 20.
End types.

Global Typeclasses Opaque heap_own pseudo_own pseudo_rest stkptr.

(** The stack array fits in memory. *)
Lemma stack_cap_lt `{!typeG Σ} (L : vmlay) (ws : list word) :
  (length ws ≤ vl_cap L)%nat →
  vl_stk L ◁ₗ array value_ly (stack_tys L ws) -∗ ⌜Z.of_nat (vl_cap L) < stack_max⌝.
Proof.
  iIntros (Hl) "Ha". rw /ty_own /=. iDestruct "Ha" as "(_ & Hb & _)".
  iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[H1 H2]. iPureIntro.
  have E : length (stack_tys L ws) = vl_cap L.
  { rw /stack_tys length_app length_replicate length_fmap /stack_free. lia. }
  rw E in H2. have Hs : ly_size value_ly = 8%nat by done.
  rw Hs in H2. move: H1 H2. rw /min_alloc_start /max_alloc_end /stack_max.
  have -> : (2 ^ (bytes_per_addr * bits_per_byte) = 2 ^ 64)%Z by done. lia.
Qed.

(** The memory of an L3 state besides the registers (which are in
    [struct vm_state]): bytecode, VM stack (and its bound: here rather than
    in the struct, so that a callee's stack is determined by the stack
    array before the bound is checked), heap. A notation, so that
    Lithium sees the three separate resources. The bound [stack_max] on the
    capacity follows from the stack array ([stack_cap_lt]); it is stated so
    that the loop's side conditions see it. *)
Abbreviation vm_mem L sg :=
  ((vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)) ∗
   (vl_stk L ◁ₗ array value_ly (stack_tys L (st_stack sg))) ∗
   ⌜(length (st_stack sg) ≤ vl_cap L)%nat⌝ ∗ ⌜Z.of_nat (vl_cap L) < stack_max⌝ ∗
   heap_own L (st_heap sg))%I (L in scope bi_scope, sg in scope bi_scope).


(** ** Partially initialised blocks

    The field types of a fresh block while a loop fills it: a prefix [pre],
    the words [ws] already copied, and [n] uninitialised fields. Opaque, so
    that loop invariants match it syntactically. Here rather than in
    RulesSlice.v, so that specifications (of the extracted copy loops) can
    use it. *)
Definition blk_tys `{!typeG Σ} (L : vmlay) (pre : list type) (ws : list word) (n : nat) : list type :=
  pre ++ (ws `at_type` vmword L)%I ++ replicate n (uninit value_ly).
Global Typeclasses Opaque blk_tys.
Arguments blk_tys : simpl never.

(** ** Notations of the specifications of the instructions

    [vl_operand L i] is the word at position [i] of the bytecode, [None] when
    [i] is negative or too large. [truncn n] is [n] as a [nat], 0 when [n] is
    negative (the name and the behaviour of MathComp's [truncn]). *)
Abbreviation vl_operand L i := (operand (vl_prog L) i).
Abbreviation truncn := Z.to_nat.

(** Lithium works on the lookup in the bytecode that [operand] stands for. *)
Global Instance simpl_both_operand_Some prog i n :
  SimplBoth (operand prog i = Some n) (0 ≤ i ∧ prog !! Z.to_nat i = Some n).
Proof. constructor. rw /operand. case_bool_decide; naive_solver. Qed.
