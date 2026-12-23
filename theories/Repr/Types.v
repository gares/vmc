(** * RefinedC types refining the L3 model ([Repr/Model.v])

    - [vmlay]: where the L3 state lives in memory (bytecode array, VM stack,
      address of every live block). The address map [vl_addr] is what a
      moving GC changes: an allocation returns a new [vmlay] (see the spec of
      [rocq_alloc_small] in [c/src/vm_runtime.h]).
    - [vmword L]: a C [value] that represents an L3 [word] under [L].
    - [block_own L l blk]: the header and the fields of a block at address [l].
    - [heap_own L h]: every block of the L3 heap [h] at its address in [L].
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
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** C [value] is OCaml's [intnat], 64 bits. *)
Abbreviation value_it := i64 (only parsing).
Definition value_ly : layout := it_layout i64.
Definition code_ly : layout := it_layout i32.

Record vmlay := VmLay {
  vl_prog : list Z;          (** the bytecode *)
  vl_code : loc;             (** address of [prog[0]] *)
  vl_atoms : loc;            (** [caml_atom_table] *)
  vl_addr : gmap blk loc;    (** address of the first field of each block *)
  vl_stk : loc;              (** [rocq_stack_low] *)
  vl_cap : nat;              (** stack capacity in words *)
  vl_gdp : iroots;           (** [rocq_global_data] and [rocq_atom_tbl]: the words of the
                                 global data and of the atom table, fixed for a run (like
                                 [vl_prog]); GC roots (CAMLparam2), so their blocks, if any,
                                 move with the collections *)
}.

(** Same placement of everything except the address map. *)
Definition vmlay_set_addr (L : vmlay) (A : gmap blk loc) : vmlay :=
  VmLay L.(vl_prog) L.(vl_code) L.(vl_atoms) A L.(vl_stk) L.(vl_cap) L.(vl_gdp).

(** Address of block [b] (the first field). *)
Definition addr_of (L : vmlay) (b : blk) : loc := L.(vl_addr) !!! b.

(** An OCaml header: [wosize] above bit 10, the 2-bit GC colour in bits 8-9,
    the tag in bits 0-7 (OCaml 4.14 [Make_header]). *)
Definition header_val (wosize tag : Z) (color : Z) : Z :=
  wosize * 1024 + (color `mod` 4) * 256 + tag `mod` 256.

(** The bytecode is not empty and lies in the range of [intnat] (so that
    [StoreRA] does not overflow). A notation, so that Lithium sees through it. *)
Abbreviation code_wf L :=
  ((0 < length (vl_prog L))%nat ∧ 0 ≤ (vl_code L).2 ∧
   (vl_code L).2 + 4 * Z.of_nat (length (vl_prog L)) < max_int i64) (L in scope nat_scope, only parsing).

(** Alignment of the placement (a constraint of [struct vm_state], provided
    by the caller of the loop and by the trusted runtime functions that
    change the layout): the bytecode is an array of 32-bit words, the atom
    table an array of headers, and every block (its first field) is
    word-aligned, as OCaml allocates them. Used to tell a pointer from the
    tagged integer [Val_true] (MAKESWITCHBLOCK's [Is_tailrec_switch]).
    Moreover every block starts below [2^62] (user-space addresses of the
    64-bit platforms are below [2^48]), so that, with its size below [2^54]
    words (the wosize of its header), every pointer into a block is an
    [intnat] (the interior pointers of RulesFix.v). *)
Definition vm_aligned (L : vmlay) : Prop :=
  (vl_code L).2 `mod` 4 = 0 ∧ (vl_atoms L).2 `mod` 8 = 0 ∧
  map_Forall (λ _ l, l.2 `mod` 8 = 0) (vl_addr L) ∧
  map_Forall (λ _ l, l.2 ≤ 2 ^ 62) (vl_addr L).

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

  (** ** Words

      Code pointers ([WCode], the [Code_val] of a closure) are stored as
      integers with provenance, i.e. as written by [(value)p]; return
      addresses ([WRet], [StoreRA(p)] = [(value)p + 1]) are plain integers,
      whose provenance [LoadRA] restores with [copy_alloc_id] (see
      c/DISCREPANCIES.md, category [caesium]). Both point into the bytecode.
      An interior pointer [WInfix b k] is the address of field [k] of the
      block [b], with the provenance of the block. *)
  Definition word_val (L : vmlay) (w : word) (v : val) : iProp Σ :=
    match w with
    | WInt n => ⌜val_to_Z v i64 = Some (2 * n + 1)%Z⌝
    | WPtr b => ⌜b ∈ dom L.(vl_addr)⌝ ∗ v ◁ᵥ (addr_of L b) @ intptr i64
    | WAtom t => v ◁ᵥ (L.(vl_atoms) offset{value_ly}ₗ (t + 1)) @ intptr i64
    | WCode c => ⌜0 ≤ c ≤ length L.(vl_prog)⌝ ∗ v ◁ᵥ (L.(vl_code) offset{code_ly}ₗ c) @ intptr i64
    | WRet c => ⌜0 ≤ c ≤ length L.(vl_prog)⌝ ∗
                ⌜val_to_Z v i64 = Some ((L.(vl_code) offset{code_ly}ₗ c).2 + 1)%Z⌝
    | WInfix b k => ⌜b ∈ dom L.(vl_addr)⌝ ∗ v ◁ᵥ (addr_of L b offset{value_ly}ₗ k) @ intptr i64
    end%I.

  Global Instance word_val_persistent L w v : Persistent (word_val L w v).
  Proof. destruct w; apply _. Qed.

  Lemma word_val_Z L w v : word_val L w v ⊢ ⌜∃ z, val_to_Z v i64 = Some z⌝.
  Proof.
    destruct w => /=; try by iIntros "%"; iPureIntro; eauto.
    - iIntros "(_&H)". iDestruct (intptr_wand_int with "H") as "H".
      unfold int; simpl_type. iDestruct "H" as %?. eauto.
    - iIntros "H"; iDestruct (intptr_wand_int with "H") as "H".
      unfold int; simpl_type; iDestruct "H" as %?; eauto.
    - iIntros "(_&H)"; iDestruct (intptr_wand_int with "H") as "H".
      unfold int; simpl_type; iDestruct "H" as %?; eauto.
    - iIntros "(_&%)"; iPureIntro; eauto.
    - iIntros "(_&H)"; iDestruct (intptr_wand_int with "H") as "H".
      unfold int; simpl_type; iDestruct "H" as %?; eauto.
  Qed.

  Program Definition vmword_type (L : vmlay) (w : word) : type := {|
    ty_has_op_type ot mt := is_int_ot ot i64;
    ty_own β l := ∃ v, ⌜l `has_layout_loc` i64⌝ ∗ word_val L w v ∗ l ↦[β] v;
    ty_own_val v := word_val L w v;
  |}%I.
  Next Obligation.
    iIntros (L w l E ?) "(%v&%&#?&H)". iExists v. iSplitR; first done. iSplitR; first done.
    by iApply heap_mapsto_own_state_share.
  Qed.
  Next Obligation. iIntros (?????->%is_int_ot_layout) "(%&$&_)". Qed.
  Next Obligation.
    iIntros (L w ot mt v ->%is_int_ot_layout) "H".
    iDestruct (word_val_Z with "H") as %[z Hz]. iPureIntro. by apply: val_to_Z_length.
  Qed.
  Next Obligation. iIntros (?????? ) "(%v&%&?&?)". eauto with iFrame. Qed.
  Next Obligation. iIntros (??????->%is_int_ot_layout ?) "Hl ?". iExists _. by iFrame. Qed.
  Next Obligation.
    iIntros (L w v ot mt st ?). apply: (mem_cast_compat_int (word_val L w) v ot st mt i64) => //. apply word_val_Z.
  Qed.

  Definition vmword (L : vmlay) : rtype word := RType (vmword_type L).

  Global Program Instance vmword_copyable w L : Copyable (w @ vmword L).
  Next Obligation. move=> w L v. exact: (word_val_persistent L w v). Qed.
  Next Obligation.
    move=> w L E ot l ? Hot. move: Hot. unfold vmword; simpl_type.
    move=> /is_int_ot_layout ->. iIntros "(%v&%Hl&#Hv&Hl)".
    iMod (heap_mapsto_own_state_to_mt with "Hl") as (q) "[_ Hl]" => //.
    iSplitR => //. iExists q, v. iFrame "∗#". iModIntro. eauto with iFrame.
  Qed.

  (** A tagged integer is a [vmword] under any layout: integers do not move. *)
  Lemma vmword_int_val v n L : v ◁ᵥ (WInt n) @ vmword L ⊣⊢ v ◁ᵥ (2 * n + 1) @ int i64.
  Proof. unfold vmword, int; simpl_type. done. Qed.

  (** ** Blocks and the heap *)

  (** The header of the block whose first field is at [l], one word before
      it. The colour bits belong to the GC. *)
  Definition block_hdr (l : loc) (wosize tag : Z) : iProp Σ :=
    ∃ col, (l offset{value_ly}ₗ -1) ◁ₗ (header_val wosize tag col) @ int u64.

  (** The block whose first field is at [l]: header and fields. *)
  Definition block_own (L : vmlay) (l : loc) (blk : block) : iProp Σ :=
    block_hdr l (length blk.(blk_fields)) blk.(blk_tag) ∗
    l ◁ₗ array value_ly ((blk.(blk_fields) `at_type` vmword L)%I).

  Definition heap_own (L : vmlay) (h : gmap blk block) : iProp Σ :=
    [∗ map] b ↦ blk ∈ h, ⌜b ∈ dom L.(vl_addr)⌝ ∗ block_own L (addr_of L b) blk.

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

Global Typeclasses Opaque vmword_type vmword heap_own block_hdr stkptr.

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

Notation "vmword< L >" := (vmword L) (only printing, format "'vmword<' L '>'") : printing_sugar.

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
