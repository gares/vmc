(** * Words and blocks in memory

    The first half of the RefinedC types that link the C memory to the L3
    model ([Repr/Model.v]); [Repr/Types.v] re-exports it and adds the heap.

    - [vmlay]: where the L3 state lives in memory (bytecode array, VM stack,
      address of every live block). The address map [vl_addr] is what a
      moving GC changes: an allocation returns a new [vmlay] (see the spec of
      [rocq_alloc_small] in [c/src/vm_runtime.h]).
    - [vmword L]: a C [value] that represents an L3 [word] under [L].
    - [block_hdr l n t], [block_own L l blk]: the header, and the header and
      the fields, of a block at address [l]. *)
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
End types.

Global Typeclasses Opaque vmword_type vmword block_hdr.

Notation "vmword< L >" := (vmword L) (only printing, format "'vmword<' L '>'") : printing_sugar.
