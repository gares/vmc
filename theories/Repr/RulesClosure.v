(** * Lithium rules for CLOSURE and SWITCH (c/src/vm_slice.c) *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Util Require Import Arith.
From VMC.Repr Require Import Model Types Rules ModelSlice RulesSlice ModelClosure.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** ** Finding the VM stack of a moved stack pointer

    After [*--sp = w] the stack array is [<[free - 1 := w]> (stack_tys L stk)];
    [simplify_hyp_stack_push] refolds it into [stack_tys L (w :: stk)]. A
    callee whose specification asks for the stack of [sp]
    ([stkptr L ?ws] with [?ws] still an evar) then takes it from the stack
    array of the context ([simplify_goal_stkptr_find]), instead of an
    equation on [stack_free] that unification cannot solve. *)
Class VmHasEvar {A} (a : A) : Prop := vm_has_evar : True.
Global Hint Extern 1 (VmHasEvar ?a) =>
  first [has_evar a | match a with context [li_fst _] => idtac end]; exact I : typeclass_instances.

Section rules.
  Context `{!typeG Σ}.

  Lemma stack_tys_push_eq L w stk :
    (length stk < vl_cap L)%nat →
    <[(vl_cap L - length stk - 1)%nat := (w @ vmword L)%I]> (stack_tys L stk) = stack_tys L (w :: stk).
  Proof.
    move=> Hlt. rw /stack_tys /stack_free /=.
    set n := (vl_cap L - S (length stk))%nat.
    have Hn : (vl_cap L - length stk = S n)%nat by rw /n; lia.
    have Hn1 : (S n - 1 = n)%nat by lia.
    rw Hn Hn1 replicate_S_end -app_assoc.
    rw insert_app_r_alt ?length_replicate // Nat.sub_diag. done.
  Qed.

  Lemma simplify_hyp_stack_push L β w stk M T :
    (⌜(length stk < vl_cap L)%nat⌝ ∗
     (vl_stk L ◁ₗ{β} array value_ly (stack_tys L (w :: stk)) -∗ ‖M‖ T))
    ⊢ simplify_hyp (vl_stk L ◁ₗ{β} array value_ly
         (<[Z.to_nat (stack_free L stk - 1) := (w @ vmword L)%I]> (stack_tys L stk))) M T.
  Proof.
    iIntros "[% HT] Hl".
    have -> : Z.to_nat (stack_free L stk - 1) = (vl_cap L - length stk - 1)%nat by rw /stack_free; lia.
    rw stack_tys_push_eq //. by iApply "HT".
  Qed.
  Definition simplify_hyp_stack_push_inst := [instance simplify_hyp_stack_push with 0%N].
  Global Existing Instance simplify_hyp_stack_push_inst | 1.

  (** The stack array, found by its layout. *)
  Definition FindStack (L : vmlay) := {| fic_A := list word; fic_Prop ws := (vl_stk L ◁ₗ array value_ly (stack_tys L ws))%I; |}.
  Lemma find_in_context_stack L T :
    find_in_context (FindStack L) T :- pattern: ws, vl_stk L ◁ₗ array value_ly (stack_tys L ws); return T ws.
  Proof. iDestruct 1 as (ws) "[Hs HT]". iExists ws. iFrame. Qed.
  Definition find_in_context_stack_inst := [instance find_in_context_stack with FICSyntactic].
  Global Existing Instance find_in_context_stack_inst | 1.


  (** A stack array whose target stack is not determined yet: unify. *)
  Lemma subsume_stack_array_ex A M l β L1 ws1 (L2 : A → vmlay) (ws2 : A → list word)
      `{!∀ x, VmHasEvar (ws2 x)} T :
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜ws1 = ws2 x⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ{β} array value_ly (stack_tys L1 ws1)) M
        (λ x, l ◁ₗ{β} array value_ly (stack_tys (L2 x) (ws2 x))) T.
  Proof. iIntros "(%x & -> & -> & HT) Hl !>". iExists x. iFrame. Qed.
  Definition subsume_stack_array_ex_inst := [instance subsume_stack_array_ex].
  Global Existing Instance subsume_stack_array_ex_inst | 0.
End rules.

(** The stack of a callee after one push: [free - 1 = stack_free ?ws] is
    solved by [?ws = ?w :: stk] (the word comes from the stack array). *)
Global Instance simpl_and_push_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - length stk - 1)%nat = (c - length ws)%nat) (∃ w, ws = w :: stk).
Proof. split => -[w ->] /=. lia. Qed.

(** Side conditions of CLOSURE: lengths of [take]/[drop] of the stack after
    the optional push. *)
Ltac closure_side :=
  vm_compare_to_inequalities; vm_refine_context; vm_lookups;
  repeat match goal with H : ?S = (if _ then _ else _) |- _ => subst S end;
  rw ?length_take ?length_drop ?length_cons; repeat case_bool_decide; simpl in *; vm_bounds_lia.

(** CLOSURE: the collection happens after the optional push. *)
Ltac closure_collection_step :=
  apply: rtc_once; split; [rw /st_roots /=|reflexivity];
  match goal with H : collect _ _ _ |- _ =>
    apply: (collect_sub _ _ _ _ H); move=> w;
    try match goal with |- context [if ?c then _ else _] => destruct c end; set_solver end.

(** [handler_closure'] with the optional push decided (the two branches of
    [step_CLOSURE] once the closure is built by [rocq_closure_alloc]). *)
Lemma handler_closure_push prog pc stk a e x h nv ofs b :
  0 ≤ pc → prog !! Z.to_nat pc = Some nv → prog !! (Z.to_nat pc + 1)%nat = Some ofs → nv > 0 →
  (Z.to_nat nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat → h !! b = None →
  handler prog CLOSURE (St pc stk a e x h)
    (St (pc + 2) (drop (Z.to_nat nv) (a :: stk)) (WPtr b) e x
        (<[b := Block Closure_tag (WCode (pc + 1 + ofs) :: WInt 2 :: take (Z.to_nat nv) (a :: stk))]> h)).
Proof.
  move=> ? ? Ho Hn Hl ?. have E : bool_decide (nv > 0) = true by apply bool_decide_true.
  rw E in Hl. have := handler_closure' prog pc stk a e x h nv ofs b. rw E. apply => //; try lia.
  rw Z2Nat.inj_add; [exact Ho|lia|lia].
Qed.
Lemma handler_closure_nopush prog pc stk a e x h nv ofs b :
  0 ≤ pc → prog !! Z.to_nat pc = Some nv → prog !! (Z.to_nat pc + 1)%nat = Some ofs → 0 ≤ nv → ¬ nv > 0 →
  (Z.to_nat nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat → h !! b = None →
  handler prog CLOSURE (St pc stk a e x h)
    (St (pc + 2) (drop (Z.to_nat nv) stk) (WPtr b) e x
        (<[b := Block Closure_tag (WCode (pc + 1 + ofs) :: WInt 2 :: take (Z.to_nat nv) stk)]> h)).
Proof.
  move=> ? ? Ho ? Hn Hl ?. have E : bool_decide (nv > 0) = false by apply bool_decide_false.
  rw E in Hl. have := handler_closure' prog pc stk a e x h nv ofs b. rw E. apply => //.
  rw Z2Nat.inj_add; [exact Ho|lia|lia].
Qed.
Ltac closure_step :=
  vm_compare_to_inequalities;
  first [ apply: handler_closure_push | apply: handler_closure_nopush ]; first [ eassumption | lia ].

(** Leaving the copy loop: every field is written (the header fields are
    written after the loop, so the prefix is unfolded). *)
Ltac closure_block_filled :=
  vm_compare_to_inequalities;
  match goal with
  | |- blk_tys _ _ (take ?k ?S) (?n - ?k) = _ =>
      let E := fresh "E" in
      assert (E : k = n) by lia; rw E Nat.sub_diag /blk_tys app_nil_r; reflexivity
  | |- _ ++ replicate (?n - ?k) _ = _ =>
      let E := fresh "E" in
      assert (E : k = n) by lia; rw E Nat.sub_diag /= app_nil_r; reflexivity
  end.

(** A total lookup in a concrete list at an index equal, up to arithmetic,
    to a small constant (e.g. the slot of a stack word after [sp] moved).
    The index is first bounded by 3 (one [lia] instead of four when it is
    not a small constant; the same lookups are rewritten). *)
Ltac vm_total_idx :=
  match goal with
  | |- context [?l !!! ?i] =>
      assert_succeeds (assert (i ≤ 3)%nat by (unfold stack_free in *; simpl in *; lia));
      let E := fresh "E" in
      first [ assert (E : i = 0%nat) by (unfold stack_free in *; simpl in *; lia)
            | assert (E : i = 1%nat) by (unfold stack_free in *; simpl in *; lia)
            | assert (E : i = 2%nat) by (unfold stack_free in *; simpl in *; lia)
            | assert (E : i = 3%nat) by (unfold stack_free in *; simpl in *; lia) ];
      rw E list_lookup_total_alt /=; clear E; done
  end.
(** A lookup at an index equal, up to arithmetic, to that of a hypothesis. *)
Ltac vm_lookup_arith :=
  match goal with
  | H : ?l !! ?i = Some ?w |- ?l !! ?j = Some ?w =>
      first [ exact H
            | let E := fresh "E" in
              assert (E : i = j) by (unfold stack_free in *; simpl in *; lia); rw -E; exact H ]
  end.
Ltac unsolved_sidecond_hook ::=
  try (solve [ vm_total_idx | apply: hx_pushacc_n; [vm_in_opcode_table|vm_lookup_arith] ]).

(** ** SWITCH: [Is_block] and [Tag_val] *)

Lemma Z_land_odd (n : Z) : Z.land (2 * n + 1) 1 = 1.
Proof.
  rw (Z.land_ones _ 1) //. change (Z.ones 1) with 1. change (2 ^ 1) with 2.
  have -> : 2 * n + 1 = 1 + n * 2 by lia. rw Z_mod_plus_full. done.
Qed.
#[export] Hint Rewrite Z_land_odd : lithium_rewrite vmh_Z_land_odd.

(** The low byte of a little-endian 64-bit integer. *)
Lemma val_to_Z_low_byte (b : mbyte) (w : val) N :
  val_to_Z (b :: w) u64 = Some N → val_to_Z [b] u8 = Some (N `mod` 256).
Proof.
  rw /val_to_Z. case_bool_decide as H1; last done.
  destruct b as [byte p| |] => //=.
  case Hz: (val_to_Z_go w) => [z|] //= [<-].
  have := byte_constr byte. change byte_modulus with 256. move=> ?.
  f_equal. rw Z.mul_0_r Z.add_0_l Z.add_comm Z.mul_comm Z_mod_plus_full Z.mod_small; lia.
Qed.

Lemma header_low_byte n t col : 0 ≤ t < 256 → header_val n t col `mod` 256 = t.
Proof.
  move=> ?. rw /header_val.
  have -> : n * 1024 + col `mod` 4 * 256 + t `mod` 256 = t `mod` 256 + (n * 4 + col `mod` 4) * 256 by lia.
  rw Z_mod_plus_full Z.mod_mod // Z.mod_small //.
Qed.

(** Guards: [w] is a variable; [w] is a word that SWITCH excludes. *)
Class VmIsVar {A} (a : A) : Prop := vm_is_var : True.
Global Hint Extern 1 (VmIsVar ?a) => is_var a; exact I : typeclass_instances.
Class VmNotValue (w : word) : Prop := vm_not_value : True.
Global Instance vm_not_value_atom t : VmNotValue (WAtom t) := I.
Global Instance vm_not_value_code c : VmNotValue (WCode c) := I.
Global Instance vm_not_value_ret c : VmNotValue (WRet c) := I.

(** Lithium tactic: expose the hypotheses that a case analysis made
    reducible ([switch_pre] on a constructor). *)
Definition vm_case_simpl {Σ} (T : unit → iProp Σ) : iProp Σ := T tt.
Arguments vm_case_simpl : simpl never.
Global Typeclasses Opaque vm_case_simpl.
Lemma vm_case_simpl_tac {Σ} Δ M (T : unit → iProp Σ) :
  LiEntailsShelved Δ M (T tt) → LiEntails Δ M (li_tactic vm_case_simpl T).
Proof. done. Qed.
Ltac vm_case_simpl_hyps :=
  repeat match goal with H : switch_pre _ _ _ _ _ |- _ => rw /switch_pre /switch_idx in H end;
  repeat match goal with H : False |- _ => destruct H end;
  vm_refine_destruct.
Global Hint Extern 10 (LiEntails _ _ (li_tactic vm_case_simpl _)) =>
  vm_case_simpl_hyps; eapply vm_case_simpl_tac; shelve : li_entails.

(** The tag of a block of the heap is the low byte of its header. *)
Section switch.
  Context `{!typeG Σ}.

  (** The header of the block at [l0], as the place of its first byte. *)
  Program Definition hdr_ty (l0 : loc) (n t : Z) : type := {|
    ty_own β l := (⌜l = l0 offset{value_ly}ₗ -1⌝ ∗ ∃ col, l ◁ₗ{β} (header_val n t col) @ int u64)%I;
    ty_has_op_type _ _ := False;
    ty_own_val _ := True%I;
  |}.
  Solve Obligations with try done.
  Next Obligation.
    iIntros (l0 n t l E ?) "[$ [%col Hl]]". iExists col. by iApply ty_share.
  Qed.

  Lemma simplify_hyp_hdr_ty l l0 n t M T :
    (block_hdr l0 n t -∗ ‖M‖ T)
    ⊢ simplify_hyp (l ◁ₗ hdr_ty l0 n t) M T.
  Proof. iIntros "HT Hl". rw /ty_own/=. iDestruct "Hl" as "[-> Hl]". iApply "HT". rw /block_hdr. done. Qed.
  Definition simplify_hyp_hdr_ty_inst := [instance simplify_hyp_hdr_ty with 0%N].
  Global Existing Instance simplify_hyp_hdr_ty_inst.

  Definition FindHdr (l : loc) := {| fic_A := Z * Z; fic_Prop '(n, t) := block_hdr l n t; |}.
  Lemma find_in_context_hdr l T :
    find_in_context (FindHdr l) T :- pattern: n t, block_hdr l n t; return T (n, t).
  Proof. iDestruct 1 as (n t) "[Hb HT]". iExists (n, t). iFrame. Qed.
  Definition find_in_context_hdr_inst := [instance find_in_context_hdr with FICSyntactic].
  Global Existing Instance find_in_context_hdr_inst | 1.

  Lemma int_lib_keep l β n it :
    l ◁ₗ{β} n @ int it -∗ l ◁ₗ{β} n @ int it ∗ loc_in_bounds l (bytes_per_int it).
  Proof. apply: bi.entails_wand. apply: bi.persistent_entails_r. apply: bi.wand_entails. iApply int_loc_in_bounds. Qed.

  (** [((unsigned char * )v)[-8]] for a block [v]: the place of the first
      byte of the header. *)
  Lemma type_place_hdr_byte K l tys v tyv T :
    (v ◁ᵥ tyv -∗ ∃ i, v ◁ᵥ i @ int i64 ∗ ⌜i = -8⌝ ∗
      find_in_context (FindHdr l) (λ '(n, t),
        typed_place K (l offset{value_ly}ₗ -1) Own (hdr_ty l n t)
          (λ l2 β2 ty2 typ R, T l2 β2 ty2 (λ _, array value_ly tys)
             (λ ty', (l offset{value_ly}ₗ -1) ◁ₗ typ ty' ∗ R ty'))))
    ⊢ typed_place (BinOpPCtx (PtrOffsetOp (it_layout u8)) (IntOp i64) v tyv :: K) l Own (array value_ly tys) T.
  Proof.
    iIntros "HT" (Φ) "Hl HΦ" => /=. iIntros "Hv".
    iDestruct ("HT" with "Hv") as (i) "(Hi & -> & HT)".
    iDestruct "HT" as ([n t]) "[Hhdr HT]".
    unfold int; simpl_type. iDestruct "Hi" as %Hi.
    have Heq : (l offset{it_layout u8}ₗ -8) = (l offset{value_ly}ₗ -1) by rw /offset_loc.
    rw /block_hdr. iDestruct "Hhdr" as (col) "Hhdr".
    iDestruct (int_lib_keep with "Hhdr") as "[Hhdr #Hb]".
    iApply wp_ptr_offset => //; [by apply val_to_of_loc| |].
    { rw Heq. iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iIntros "!#". iExists _. iSplit => //. rw Heq.
    iApply ("HT" with "[Hhdr]").
    { rw /ty_own/=. iSplit; [done|]. by iExists col. }
    iIntros (l2 β2 ty2 typ R) "Hl2 Hc HT". iApply ("HΦ" with "Hl2 [Hc Hl] HT").
    iIntros (ty') "Hl3". iMod ("Hc" with "Hl3") as "[$ $]". by iFrame "Hl".
  Qed.
  Definition type_place_hdr_byte_inst := [instance type_place_hdr_byte].
  Global Existing Instance type_place_hdr_byte_inst | 0.

  (** The same for a pseudo-tag block, from its anchor. *)
  Lemma type_place_hdr_byte_anchor K l v tyv T :
    (v ◁ᵥ tyv -∗ ∃ i, v ◁ᵥ i @ int i64 ∗ ⌜i = -8⌝ ∗
      find_in_context (FindHdr l) (λ '(n, t),
        typed_place K (l offset{value_ly}ₗ -1) Own (hdr_ty l n t)
          (λ l2 β2 ty2 typ R, T l2 β2 ty2 (λ _, hdr_anchor)
             (λ ty', (l offset{value_ly}ₗ -1) ◁ₗ typ ty' ∗ R ty'))))
    ⊢ typed_place (BinOpPCtx (PtrOffsetOp (it_layout u8)) (IntOp i64) v tyv :: K) l Own hdr_anchor T.
  Proof.
    iIntros "HT" (Φ) "Hl HΦ" => /=. iIntros "Hv".
    iDestruct ("HT" with "Hv") as (i) "(Hi & -> & HT)".
    iDestruct "HT" as ([n t]) "[Hhdr HT]".
    unfold int; simpl_type. iDestruct "Hi" as %Hi.
    have Heq : (l offset{it_layout u8}ₗ -8) = (l offset{value_ly}ₗ -1) by rw /offset_loc.
    rw /block_hdr. iDestruct "Hhdr" as (col) "Hhdr".
    iDestruct (int_lib_keep with "Hhdr") as "[Hhdr #Hb]".
    iApply wp_ptr_offset => //; [by apply val_to_of_loc| |].
    { rw Heq. iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iIntros "!#". iExists _. iSplit => //. rw Heq.
    iApply ("HT" with "[Hhdr]").
    { rw /ty_own/=. iSplit; [done|]. by iExists col. }
    iIntros (l2 β2 ty2 typ R) "Hl2 Hc HT". iApply ("HΦ" with "Hl2 [Hc Hl] HT").
    iIntros (ty') "Hl3". iMod ("Hc" with "Hl3") as "[$ $]". by iFrame "Hl".
  Qed.
  Definition type_place_hdr_byte_anchor_inst := [instance type_place_hdr_byte_anchor].
  Global Existing Instance type_place_hdr_byte_anchor_inst | 0.

  (** Reading the first byte of a header: the tag. *)
  Lemma type_read_hdr_byte a E l l0 n t mc T :
    (⌜0 ≤ t < 256⌝ ∗ ∀ v, T v (hdr_ty l0 n t) (t @ int u8))
    ⊢ typed_read_end a E l Own (hdr_ty l0 n t) (IntOp u8) mc T.
  Proof.
    iIntros "[%Ht HT]". rw /typed_read_end. iIntros "Hh". rw {1}/ty_own/=. iDestruct "Hh" as "[%Hl [%col Hh]]".
    iApply fupd_mask_intro; [destruct a; solve_ndisj|]. iIntros "Hclose".
    rw /ty_own/=. iDestruct "Hh" as (w Hw Hly) "Hm".
    have Hlen := val_to_Z_length _ _ _ Hw. destruct w as [|b w']; [done|].
    rw /heap_mapsto_own_state. iDestruct (heap_mapsto_cons with "Hm") as "[Hb Hrest]".
    iExists 1%Qp, [b], (t @ int u8)%I. iFrame "Hb". iSplit.
    { iPureIntro. rw /has_layout_loc /aligned_to. case: caesium_config.enforce_alignment => //. by apply Z.divide_1_l. }
    iSplit; [done|].
    have Hb : val_to_Z [b] u8 = Some t.
    { rw (val_to_Z_low_byte b w' _ Hw) header_low_byte //. }
    iSplitR. { iNext. unfold int; simpl_type. done. }
    iIntros "!>" (st) "Hb _". iMod "Hclose". iModIntro.
    iExists (hdr_ty l0 n t), (t @ int u8)%I.
    have -> : (if mc then mem_cast [b] (IntOp u8) st else [b]) = [b].
    { destruct mc => //. by apply: mem_cast_id_int. }
    iSplitR. { unfold int; simpl_type. done. }
    iSplitR "HT"; [|iApply "HT"].
    rw /ty_own/=. iSplit; [done|]. iExists col, (b :: w'). iFrame "%".
    rw /heap_mapsto_own_state. iApply heap_mapsto_cons. iFrame.
  Qed.
  Definition type_read_hdr_byte_inst := [instance type_read_hdr_byte].
  Global Existing Instance type_read_hdr_byte_inst | 0.

  (** Blocks of the heap are aligned. *)
  Lemma block_hdr_aligned l n t : block_hdr l n t -∗ ⌜l `aligned_to` 8%nat⌝.
  Proof.
    rw /block_hdr. iIntros "[%col Hh]". rw /ty_own /=. iDestruct "Hh" as (v Hv Hly) "_".
    iPureIntro. move: Hly. rw /has_layout_loc /aligned_to /offset_loc /=.
    case: caesium_config.enforce_alignment => // H.
    have Hs : ly_size value_ly = 8%nat by done. have Ha : ly_align u64 = 8%nat by done. rw Hs Ha in H.
    have -> : l.2 = (l.2 + Z.of_nat 8%nat * -1) + 8 by lia.
    apply: Z.divide_add_r; first exact H. done.
  Qed.

  Lemma heap_own_aligned L h b blk :
    h !! b = Some blk → heap_own L h -∗ ⌜(addr_of L b) `aligned_to` 8%nat⌝ ∗ heap_own L h.
  Proof.
    move=> Hlk. iIntros "Hh". unfold heap_own.
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hlk with "Hh") as "[[% Hb] Hclose]".
    case: (decide (ordinary_block blk)) => Ho.
    - rw blk_own_ordinary //. iDestruct "Hb" as "[Hhdr Harr]".
      rw !/(ty_own (array _ _))/=. iDestruct "Harr" as "(%Hly & Hb & Harr)".
      iSplit; [done|]. iApply "Hclose". iSplit; [done|].
      rw /block_own. iFrame. rw !/(ty_own (array _ _))/=. iFrame. done.
    - rw blk_own_pseudo //. iDestruct (pseudo_own_open with "Hb") as (n t ?) "[Hhdr Hr]".
      iDestruct (block_hdr_aligned with "Hhdr") as %Hal. iSplit; [done|].
      iApply "Hclose". iSplit; [done|]. rw /pseudo_rest. by iApply "Hr".
  Qed.

  (** [v & 1] for a pointer to a block of the heap: blocks are aligned. *)
  Lemma type_and_vmword_ptr v1 L b v2 n T :
    find_in_context (FindHeap L) (λ h, heap_own L h -∗
      li_tactic (vm_find_block h b) (λ ob, ⌜is_Some ob⌝ ∗ ⌜n = 1⌝ ∗ T (i2v 0 i64) (0 @ int i64)))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ (WPtr b) @ vmword L) v2 (v2 ◁ᵥ n @ int i64) AndOp (IntOp i64) (IntOp i64) T.
  Proof.
    iIntros "(%h & Hh & HT) Hv1 Hv2". iRevert "HT". rw /li_tactic /vm_find_block.
    case Hlk: (h !! b) => [blk|]; iIntros "HT"; last first.
    { iDestruct ("HT" with "Hh") as "[%Hs _]". by destruct Hs. }
    iDestruct (heap_own_aligned with "Hh") as "[%Hal Hh]"; first done.
    iDestruct ("HT" with "Hh") as (_ ->) "HT".
    unfold vmword; simpl_type. iDestruct "Hv1" as (?) "Hv1".
    iDestruct (intptr_wand_int with "Hv1") as "Hv1".
    iApply (type_arithop_int_int _ 1 _ AndOp i64 with "[HT] Hv1 Hv2"); [done|].
    iIntros (? ?). have Hen : caesium_config.enforce_alignment = true by apply: caesium_config_enforce_alignment.
    move: Hal. rw /aligned_to Hen => Hal. rw aligned8_land1 //. by iSplit.
  Qed.
  Definition type_and_vmword_ptr_inst := [instance type_and_vmword_ptr].
  Global Existing Instance type_and_vmword_ptr_inst | 20.

  (** [v & 1] for a word that is not a tagged integer or a block pointer:
      excluded by the precondition of the handler. *)
  Lemma type_and_vmword_absurd v1 L w v2 n `{!VmNotValue w} T :
    ⌜False⌝ ⊢ typed_bin_op v1 (v1 ◁ᵥ w @ vmword L) v2 (v2 ◁ᵥ n @ int i64) AndOp (IntOp i64) (IntOp i64) T.
  Proof. by iIntros "[]". Qed.
  Definition type_and_vmword_absurd_inst := [instance type_and_vmword_absurd].
  Global Existing Instance type_and_vmword_absurd_inst | 20.

  (** [v & 1] for a word of unknown shape: case on it, then expose the
      facts of the precondition about that case. *)
  Lemma type_and_vmword_case v1 L w v2 P `{!VmIsVar w} T :
    case_destruct w (λ w' _, li_tactic vm_case_simpl (λ _,
      typed_bin_op v1 (v1 ◁ᵥ w' @ vmword L) v2 P AndOp (IntOp i64) (IntOp i64) T))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ w @ vmword L) v2 P AndOp (IntOp i64) (IntOp i64) T.
  Proof. iIntros "[% HT]". rw /li_tactic /vm_case_simpl. done. Qed.
  Definition type_and_vmword_case_inst := [instance type_and_vmword_case].
  Global Existing Instance type_and_vmword_case_inst | 50.
End switch.

(** Side conditions of SWITCH. *)
Ltac vm_lookup_lens :=
  repeat match goal with
  | H : ?l !! ?i = Some _ |- _ =>
      lazymatch goal with
      | _ : (i < length l)%nat |- _ => fail
      | _ => have := lookup_lt_Some _ _ _ H; move=> ?
      end
  end.
(** Two lookups in the same list at indices equal up to arithmetic. *)
Ltac vm_lookup_merge :=
  repeat match goal with
  | H1 : ?l !! ?i = Some ?a, H2 : ?l !! ?j = Some ?b |- _ =>
      is_var b; tryif constr_eq a b then fail else
      let E := fresh "E" in assert (E : j = i) by (unfold stack_free in *; lia);
      rw E H1 in H2; injection H2 as <-; clear E
  end.
(** A list with an element re-inserted at its own index. *)
Ltac vm_insert_id :=
  repeat match goal with
  | H : context [<[?i := ?x]> ?l], H' : ?l !! ?i = Some ?x |- _ => rw (list_insert_id _ _ _ H') in H
  end.
Ltac vm_switch_norm :=
  vm_compare_to_inequalities; vm_case_simpl_hyps; vm_lookups; vm_insert_id;
  repeat match goal with H : context [Z.land (2 * ?n + 1) 1] |- _ => rw Z_land_odd in H end;
  try (exfalso; lia);
  unfold switch_idx, Closure_tag in *;
  repeat match goal with
  | H : context [bool_decide ?P] |- _ => destruct (bool_decide_reflect P); try (exfalso; lia)
  | |- context [bool_decide ?P] => destruct (bool_decide_reflect P); try (exfalso; lia)
  end;
  simplify_eq;
  repeat match goal with
  | H : context [Z.shiftr ?a ?k] |- _ => rw (Z.shiftr_div_pow2 a k ltac:(lia)) in H
  | |- context [Z.shiftr ?a ?k] => rw (Z.shiftr_div_pow2 a k ltac:(lia))
  end;
  vm_lookup_merge; vm_lookup_lens.
Ltac switch_side :=
  vm_switch_norm;
  first [ done | vm_bounds_lia
        | match goal with
          | H1 : ?l !! ?i = Some ?a, H2 : ?l !! ?j = Some ?b |- ?a = ?b =>
              let E := fresh "E" in assert (E : i = j) by lia; rw E H1 in H2; by injection H2
          | H1 : ?l !! ?i = Some ?a, H2 : ?l !! ?j = Some ?b |- ?b = ?a =>
              let E := fresh "E" in assert (E : i = j) by lia; rw E H1 in H2; by injection H2
          end ].
Ltac vm_switch_fix :=
  unfold switch_idx, Closure_tag in *;
  repeat match goal with |- context [bool_decide ?P] => destruct (bool_decide_reflect P); try (exfalso; lia) end;
  repeat match goal with |- context [Z.shiftr ?a ?k] => rw (Z.shiftr_div_pow2 a k ltac:(lia)) end.
Ltac switch_step :=
  vm_switch_norm;
  first [ eapply handler_switch_block'; [lia | eassumption | lia | eassumption | first [lia | vm_bounds_lia] | reflexivity | |]
        | eapply handler_switch_int'; [lia | eassumption | reflexivity | |] ];
  vm_switch_fix; first [lia | vm_lookup_arith].
