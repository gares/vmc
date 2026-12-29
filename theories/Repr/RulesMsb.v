(** * Lithium rules and tactics for MAKESWITCHBLOCK (c/src/vm_ext.c and vm_force.c) *)
From refinedc.typing Require Import typing.
From iris.proofmode Require Import environments.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt ModelExt2 ModelY ModelSwitch Types Rules RulesStack
  RulesSlice RulesClosure RulesExt RulesExt2.
Local Open Scope Z_scope.
Set Default Proof Using "Type".

(** ** Putting a block back into the heap before reading another one

    [Field(accu, 2)] takes the block of [accu] out of [heap_own]
    ([type_cast_vmword_ptr]); [Tag_val] of the field then needs the block
    [bat], which may or may not be the first one. Instead of a case split,
    the first block is put back ([subsume_heap_own_delete]) before the
    second cast. *)
Definition vm_heap_restore {Σ} (h : gmap blk block) (b : blk)
    (T : option (blk * gmap blk block) → iProp Σ) : iProp Σ :=
  ∃ o, ⌜match o with Some (b', h') => h = delete b' h' | None => True end⌝ ∗ T o.
Arguments vm_heap_restore : simpl never.
Global Typeclasses Opaque vm_heap_restore.

Lemma vm_heap_restore_some {Σ} Δ M h' b' b (T : option (blk * gmap blk block) → iProp Σ) :
  LiEntailsShelved Δ M (T (Some (b', h'))) → LiEntails Δ M (li_tactic (vm_heap_restore (delete b' h') b) T).
Proof.
  rw /LiEntails /LiEntailsShelved /li_tactic /vm_heap_restore envs_entails_unseal => ->.
  apply li_modal_mono. iIntros "H". iExists (Some (b', h')). by iFrame.
Qed.
Lemma vm_heap_restore_none {Σ} Δ M h b (T : option (blk * gmap blk block) → iProp Σ) :
  LiEntailsShelved Δ M (T None) → LiEntails Δ M (li_tactic (vm_heap_restore h b) T).
Proof.
  rw /LiEntails /LiEntailsShelved /li_tactic /vm_heap_restore envs_entails_unseal => ->.
  apply li_modal_mono. iIntros "H". iExists None. by iFrame.
Qed.
(** Restore only when the original rule would be stuck: neither [b = b']
    nor [b ≠ b'] is known. *)
Ltac vm_heap_restore_tac :=
  lazymatch goal with
  | |- LiEntails _ _ (li_tactic (vm_heap_restore (delete ?b' ?h') ?b) _) =>
      first [ constr_eq b b'; eapply vm_heap_restore_none
            | assert (b' ≠ b) by done; eapply vm_heap_restore_none
            | eapply vm_heap_restore_some ]
  | |- _ => eapply vm_heap_restore_none
  end.
Global Hint Extern 10 (LiEntails _ _ (li_tactic (vm_heap_restore _ _) _)) =>
  vm_heap_restore_tac; shelve : li_entails.

Section restore.
  Context `{!typeG Σ}.

  Lemma type_cast_vmword_ptr_restore v L b T :
    (⌜b ∈ dom (vl_addr L)⌝ -∗
     find_in_context (FindHeap L) (λ h,
       li_tactic (vm_heap_restore h b) (λ o,
         match o with
         | Some (b', h') =>
             subsume (heap_own L h) lm_id (λ _ : unit, heap_own L h') (λ _, heap_own L h' -∗
               typed_un_op v (v ◁ᵥ (WPtr b) @ vmword L) (CastOp PtrOp) (IntOp i64) T)
         | None =>
             li_tactic (vm_find_block h b) (λ ob,
               match ob with
               | Some blk =>
                   li_tactic (vm_ordinary blk) (λ o,
                     if o then
                       heap_own L (delete b h) -∗
                       block_hdr (addr_of L b) (length blk.(blk_fields)) blk.(blk_tag) -∗
                       (addr_of L b) ◁ₗ array value_ly (blk.(blk_fields) `at_type` vmword L) -∗
                       T (val_of_loc (addr_of L b)) ((addr_of L b) @ frac_ptr Own (place (addr_of L b)))
                     else
                       heap_own L (delete b h) -∗ ∀ n t,
                       ⌜pseudo_hdr blk t⌝ -∗
                       block_hdr (addr_of L b) n t -∗
                       pseudo_rest L (addr_of L b) blk n t -∗
                       (addr_of L b) ◁ₗ hdr_anchor -∗
                       T (val_of_loc (addr_of L b)) ((addr_of L b) @ frac_ptr Own (place (addr_of L b))))
               | None =>
                   heap_own L h -∗
                   ((∃ n t, block_hdr (addr_of L b) n t) ∗ True) ∧
                   T (val_of_loc (addr_of L b)) ((addr_of L b) @ frac_ptr Own (place (addr_of L b)))
               end)
         end)))
    ⊢ typed_un_op v (v ◁ᵥ (WPtr b) @ vmword L) (CastOp PtrOp) (IntOp i64) T.
  Proof.
    iIntros "HT Hv". iAssert (⌜b ∈ dom (vl_addr L)⌝)%I as %Hb.
    { unfold vmword; simpl_type. by iDestruct "Hv" as "[$ _]". }
    iDestruct ("HT" with "[//]") as (h) "[Hh HT]".
    rw /li_tactic /vm_heap_restore. iDestruct "HT" as (o Hh) "HT". destruct o as [[bb hh] | ].
    - rw /subsume. iDestruct ("HT" with "Hh") as "HT". rw lm_id_eq.
      iDestruct "HT" as (?) "[Hh HT]". by iApply ("HT" with "Hh").
    - iApply (type_cast_vmword_ptr with "[HT Hh] Hv"). iIntros (_). iExists h. iFrame.
  Qed.
  Definition type_cast_vmword_ptr_restore_inst := [instance type_cast_vmword_ptr_restore].
  Global Existing Instance type_cast_vmword_ptr_restore_inst | 0.
End restore.

(** ** Code pointers kept in C locals across a layout change

    [typlbl] and [swlbl] are computed under the layout [L] of the entry and
    cast to [value] after the save helper and the allocations, whose
    layouts have the same bytecode ([vl_code], [vl_prog]) by their
    postconditions. The cast is done with the bytecode array of the current
    layout, found in the context. Declared after [type_cast_code_ptr_int]
    with the same priority, so it is tried first. *)
Section code.
  Context `{!typeG Σ}.

  Definition FindCode := {| fic_A := vmlay * list type;
    fic_Prop '(L, tys) := (vl_code L ◁ₗ array code_ly tys)%I; |}.
  Lemma find_in_context_code T :
    find_in_context FindCode T :-
      pattern: L tys, vl_code L ◁ₗ array code_ly tys; return T (L, tys).
  Proof. iDestruct 1 as (L tys) "[Hc HT]". iExists (L, tys). iFrame. Qed.
  Definition find_in_context_code_inst := [instance find_in_context_code with FICSyntactic].
  Global Existing Instance find_in_context_code_inst | 1.

  Lemma type_cast_code_ptr_int_any (p : loc) β c (n : nat) idx it T :
    find_in_context FindCode (λ '(L, tys),
      subsume (vl_code L ◁ₗ array code_ly tys) lm_id
        (λ _ : unit, vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)) (λ _,
      ⌜c = vl_code L⌝ ∗ ⌜n = length (vl_prog L)⌝ ∗
      (⌜0 ≤ idx ≤ length (vl_prog L)⌝ -∗
        ⌜(0 < length (vl_prog L))%nat⌝ ∗ ⌜(vl_code L offset{code_ly}ₗ idx).2 ∈ it⌝ ∗
        (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32) -∗
         p ◁ₗ{β} array_ptr code_ly (vl_code L) idx (length (vl_prog L)) -∗
         ∀ v, T v ((vl_code L offset{code_ly}ₗ idx) @ intptr it)))))
    ⊢ typed_un_op p (p ◁ₗ{β} array_ptr code_ly c idx n) (CastOp (IntOp it)) PtrOp T.
  Proof.
    iDestruct 1 as ([L tys]) "[Hc HT]". iIntros "Hp".
    rw /subsume. iDestruct ("HT" with "Hc") as "HT". rw lm_id_eq.
    iDestruct "HT" as (?) "[Hc (-> & -> & HT)]".
    iApply (type_cast_code_ptr_int with "[Hc HT] Hp"). iIntros (Hidx).
    iDestruct ("HT" $! Hidx) as "(% & % & HT)". by iFrame.
  Qed.
  Definition type_cast_code_ptr_int_any_inst := [instance type_cast_code_ptr_int_any].
  Global Existing Instance type_cast_code_ptr_int_any_inst | 0.
End code.

(** ** Putting a fresh block into the heap

    After [rocq_alloc_small] and the writes of its fields, the new block
    [b] (with [h !! b = None] for the current heap [h]) is added to
    [heap_own] when the heap is next needed (the next allocation, or the
    postcondition), so that it survives the change of layout. Its fields
    are read off the types of the block array. *)
Class VmFresh (h : gmap blk block) (b : blk) : Prop := vm_fresh : h !! b = None.
Global Hint Mode VmFresh + - : typeclass_instances.
Global Hint Extern 1 (VmFresh ?h _) =>
  lazymatch h with
  | delete _ _ => fail
  | <[_ := _]> _ => fail
  | _ => match goal with H : h !! _ = None |- _ => exact H end
  end : typeclass_instances.

Definition vm_ty_words `{!typeG Σ} (L : vmlay) (ty : type) (T : option (list word) → iProp Σ) : iProp Σ :=
  ∃ o, ⌜match o with
        | Some ws => ∀ l, (l ◁ₗ ty ⊢ l ◁ₗ array value_ly (ws `at_type` vmword L))
        | None => True end⌝ ∗ T o.
Arguments vm_ty_words : simpl never.
Global Typeclasses Opaque vm_ty_words.

Lemma vm_ty_words_some `{!typeG Σ} Δ M L ty ws (T : option (list word) → iProp Σ) :
  (∀ l, (l ◁ₗ ty ⊢ l ◁ₗ array value_ly (ws `at_type` vmword L))) →
  LiEntailsShelved Δ M (T (Some ws)) → LiEntails Δ M (li_tactic (vm_ty_words L ty) T).
Proof.
  rw /LiEntails /LiEntailsShelved /li_tactic /vm_ty_words envs_entails_unseal => Hle ->.
  apply li_modal_mono. iIntros "H". iExists (Some ws). by iFrame.
Qed.
Lemma vm_ty_words_none `{!typeG Σ} Δ M L ty (T : option (list word) → iProp Σ) :
  LiEntailsShelved Δ M (T None) → LiEntails Δ M (li_tactic (vm_ty_words L ty) T).
Proof.
  rw /LiEntails /LiEntailsShelved /li_tactic /vm_ty_words envs_entails_unseal => ->.
  apply li_modal_mono. iIntros "H". iExists None. by iFrame.
Qed.

(** A concrete list of field types: inserts into [replicate]. *)
Ltac vm_rep n u :=
  lazymatch n with
  | O => constr:(@nil _)
  | S ?n' => let r := vm_rep n' u in constr:(u :: r)
  end.
Ltac vm_set i t l :=
  lazymatch l with
  | ?x :: ?r =>
      lazymatch i with
      | O => constr:(t :: r)
      | S ?i' => let r' := vm_set i' t r in constr:(x :: r')
      end
  end.
Ltac vm_tys_norm tys :=
  lazymatch tys with
  | <[?i := ?t]> ?l =>
      let l' := vm_tys_norm l in let i' := eval vm_compute in i in vm_set i' t l'
  | replicate ?n ?u => let n' := eval vm_compute in n in vm_rep n' u
  | ?t :: ?l => let l' := vm_tys_norm l in constr:(t :: l')
  | [] => tys
  end.
(** The word of a field type. *)
Ltac vm_word_of t :=
  lazymatch t with
  | with_refinement (vmword _) ?w => w
  | with_refinement (intptr _) (offset_loc (vl_code _) code_ly ?c) => constr:(WCode c)
  | with_refinement (int _) (Z.shiftl ?m 1 + 1)%Z => constr:(WInt m)
  | with_refinement (int _) ?n =>
      let m := eval vm_compute in ((n - 1) `div` 2)%Z in constr:(WInt m)
  end.
Ltac vm_words_of tys :=
  lazymatch tys with
  | [] => constr:(@nil word)
  | ?t :: ?r => let w := vm_word_of t in let ws := vm_words_of r in constr:(w :: ws)
  end.
(** [0 ≤ c ≤ length (vl_prog L)] for a code pointer, after the layout
    changes (whose bytecode is that of the entry). *)
Ltac vm_code_bound :=
  cbn [vl_prog vmlay_set_addr] in *;
  repeat match goal with H : vl_prog ?X = vl_prog ?Y |- _ => rw H in *; clear H end;
  vm_compare_to_inequalities; lia.
Ltac vm_field_le :=
  move=> ?;
  first [ reflexivity
        | apply: intptr_code_le; [reflexivity|vm_code_bound]
        | apply: int_vmword_le; vm_compute; reflexivity
        | apply: int_vmword_le; rw Z_shiftl_1; lia ].
Ltac vm_tys_le :=
  first [ apply: tys_le_refl
        | apply: tys_le_cons; [vm_field_le|vm_tys_le] ].
Ltac vm_ty_words_tac :=
  lazymatch goal with
  | |- LiEntails _ _ (li_tactic (vm_ty_words ?L (array value_ly ?tys)) _) =>
      first [ let tys' := vm_tys_norm tys in
              let ws := vm_words_of tys' in
              eapply (vm_ty_words_some _ _ L _ ws);
              [ move=> ?; apply: tys_le_array; change tys with tys'; vm_tys_le | ]
            | eapply vm_ty_words_none ]
  | |- _ => eapply vm_ty_words_none
  end.
Global Hint Extern 10 (LiEntails _ _ (li_tactic (vm_ty_words _ _) _)) =>
  vm_ty_words_tac; shelve : li_entails.

Section fresh.
  Context `{!typeG Σ}.

  Lemma subsume_heap_own_fresh A M L1 h1 b `{!VmFresh h1 b} (L2 : A → vmlay) h2 T :
    find_in_context (FindHdr (addr_of L1 b)) (λ '(n, t),
    find_in_context (FindLoc (addr_of L1 b)) (λ '(β, ty),
      li_tactic (vm_ty_words L1 ty) (λ o,
        match o with
        | Some ws => ⌜β = Own⌝ ∗ ⌜n = Z.of_nat (length ws)⌝ ∗ ⌜b ∈ dom (vl_addr L1)⌝ ∗ ⌜t < 256⌝ ∗
            subsume (heap_own L1 (<[b := Block t ws]> h1)) M (λ x, heap_own (L2 x) (h2 x)) T
        | None => block_hdr (addr_of L1 b) n t -∗ (addr_of L1 b) ◁ₗ{β} ty -∗
            ∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ T x
        end)))
    ⊢ subsume (heap_own L1 h1) M (λ x, heap_own (L2 x) (h2 x)) T.
  Proof.
    iIntros "Hf Hh". iDestruct "Hf" as ([n t]) "[Hhdr Hf]". iDestruct "Hf" as ([β ty]) "[Hl Hf]".
    rw /li_tactic /vm_ty_words. iDestruct "Hf" as (o Ho) "Hf". destruct o as [ws | ].
    - iDestruct "Hf" as (-> -> Hb Ht) "Hsub". iApply "Hsub".
      iApply (heap_own_insert with "Hh"); [done|done|done|]. rw /block_own /=. iFrame. by iApply Ho.
    - iDestruct ("Hf" with "Hhdr Hl") as (x -> ->) "HT". iModIntro. iExists x. by iFrame.
  Qed.
  Definition subsume_heap_own_fresh_inst := [instance subsume_heap_own_fresh].
  Global Existing Instance subsume_heap_own_fresh_inst | 5.
End fresh.

(** The stack of the save helper after two pushes: [free - 2 = stack_free
    (?an :: ?w :: ?rest)] is solved by [?rest = stk]. *)
Global Instance simpl_and_push2_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (S (length ws)))%nat = (c - length stk - 1 - 1)%nat) (ws = stk).
Proof. split => -> /=. lia. Qed.

(** The stack of an allocation after a push on [k] known words. *)
Global Instance simpl_and_pushk1_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (length stk) - 1)%nat = (c - length ws)%nat)
    (∃ w1 w2, ws = w1 :: w2 :: stk).
Proof. split => -[w1 [w2 ->]] /=. lia. Qed.
Global Instance simpl_and_pushk2_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (S (length stk)) - 1)%nat = (c - length ws)%nat)
    (∃ w1 w2 w3, ws = w1 :: w2 :: w3 :: stk).
Proof. split => -[w1 [w2 [w3 ->]]] /=. lia. Qed.
Global Instance simpl_and_pushk3_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (S (S (length stk))) - 1)%nat = (c - length ws)%nat)
    (∃ w1 w2 w3 w4, ws = w1 :: w2 :: w3 :: w4 :: stk).
Proof. split => -[w1 [w2 [w3 [w4 ->]]]] /=. lia. Qed.

(** The stack of an allocation after [sp += 3] over four known words. *)
Global Instance simpl_and_pop3_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - length ws)%nat = (c - S (S (S (S (length stk)))) + 1 + 1 + 1)%nat)
    ((∃ w, ws = w :: stk) ∧ (S (S (S (S (length stk)))) ≤ c)%nat).
Proof. split => -[[w ->] ?] /=. lia. Qed.

(** The stack after [sp += 3] (resp. [sp++]) at the next allocation: the
    popped words become uninitialised. Declared after
    [subsume_stack_array_ex] (same priority), so tried first; they only
    match a target whose remaining stack is a suffix of the current one. *)
Section pop.
  Context `{!typeG Σ}.

  Lemma subsume_stack_pop3 A M l L1 a1 a2 a3 a4 rest (L2 : A → vmlay) (w : A → word) T :
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜w x = a4⌝ ∗ ⌜(length (a1 :: a2 :: a3 :: a4 :: rest) ≤ vl_cap L1)%nat⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (stack_tys L1 (a1 :: a2 :: a3 :: a4 :: rest))) M
        (λ x, l ◁ₗ array value_ly (stack_tys (L2 x) (w x :: rest))) T.
  Proof.
    iIntros "(%x & -> & <- & % & HT) Hl !>". iExists x. iFrame "HT".
    iApply (tys_le_array with "Hl"). by apply: (tys_le_stack_pop _ [a1; a2; a3] (w x :: rest)).
  Qed.
  Definition subsume_stack_pop3_inst := [instance subsume_stack_pop3].
  Global Existing Instance subsume_stack_pop3_inst | 0.

  Lemma subsume_stack_pop1 A M l L1 a1 rest (L2 : A → vmlay) T :
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜(length (a1 :: rest) ≤ vl_cap L1)%nat⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly (stack_tys L1 (a1 :: rest))) M
        (λ x, l ◁ₗ array value_ly (stack_tys (L2 x) rest)) T.
  Proof.
    iIntros "(%x & -> & % & HT) Hl !>". iExists x. iFrame "HT".
    iApply (tys_le_array with "Hl"). by apply: (tys_le_stack_pop _ [a1] rest).
  Qed.
  Definition subsume_stack_pop1_inst := [instance subsume_stack_pop1].
  Global Existing Instance subsume_stack_pop1_inst | 0.
End pop.
Global Instance simpl_and_pop1_stack (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (length stk) + 1)%nat = (c - length ws)%nat)
    (ws = stk ∧ (S (length stk) ≤ c)%nat).
Proof. split => -[-> ?] /=. lia. Qed.

(** ** Side conditions

    Solved by [sidecond_hook] (below), before Lithium's default solver,
    which spends tens of seconds on them without solving them. Note:
    [sidecond_hook] is redefined for every proof that loads this file
    (the generated proofs of c/src/vm_ext.c and vm_force.c); it only solves the goals it
    recognises. *)
Ltac msb_layout_eqs :=
  cbn [vl_prog vl_code vl_gdp vl_atoms vl_cap vmlay_set_addr];
  repeat match goal with
  | H : vl_prog ?X = vl_prog ?Y |- context [vl_prog ?X] => rw H
  | H : vl_code ?X = vl_code ?Y |- context [vl_code ?X] => rw H
  | H : vl_prog ?X = vl_prog ?Y, H' : context [vl_prog ?X] |- _ =>
      lazymatch type of H' with vl_prog X = _ => fail | _ => rw H in H' end
  end.
Ltac msb_code_side :=
  lazymatch goal with
  | |- @eq Z (Z.of_nat (length (vl_prog _))) (Z.of_nat (length (vl_prog _))) =>
      msb_layout_eqs; reflexivity
  | |- @eq nat (length (vl_prog _)) (length (vl_prog _)) => msb_layout_eqs; reflexivity
  | |- (vl_code _).2 + _ ∈ i64 => msb_layout_eqs; vm_bounds_lia
  end.

Lemma operand_add prog pc k v :
  0 ≤ pc → 0 ≤ k → prog !! (Z.to_nat pc + Z.to_nat k)%nat = Some v → operand prog (pc + k) = Some v.
Proof. move=> ? ? H. rw /operand bool_decide_true; [|lia]. by rw Z2Nat.inj_add. Qed.

(** The pure postcondition: [makeswitch_step] with its premises in the
    shape of the facts the specifications give. *)
Lemma msb_final prog acc g g' pc stk e x h bm tm fm bat t afs bg gbl tofs sofs annot sz an
    sv H1 saved h2 h3 h4 h5 h6 bt bw bz ba bc :
  0 ≤ pc →
  prog !! Z.to_nat pc = Some tofs →
  prog !! (Z.to_nat pc + 1)%nat = Some sofs →
  prog !! (Z.to_nat pc + 1 + 1)%nat = Some annot →
  prog !! (Z.to_nat pc + 1 + 1 + 1)%nat = Some sz →
  0 ≤ annot → 0 ≤ sz →
  h !! bm = Some (Block tm fm) → tm < 256 → fm !! 2%nat = Some (WPtr bat) →
  h !! bat = Some (Block t afs) → t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
  ir_gdata g = WPtr bg → h !! bg = Some gbl → ordinary_block gbl → gbl.(blk_fields) !! Z.to_nat annot = Some an →
  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧
     (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat) →
  (sz = 0 → sv = WAtom 0 ∧ H1 = h) →
  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧
     (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) stk) ∧
     ∃ bs h1, sv = WPtr bs ∧ collect (WPtr bat :: e :: an :: WPtr bm :: stk ++ ir_list g) h h1 ∧ h1 !! bs = None ∧
              H1 = <[bs := Block Default_tag saved]> h1) →
  g' = g →
  collect (sv :: e :: sv :: an :: WPtr bm :: stk ++ ir_list g') H1 h2 → h2 !! bt = None →
  collect (WPtr bt :: e :: WPtr bt :: sv :: an :: WPtr bm :: stk ++ ir_list g')
    (<[bt := Block 251 [WCode (pc + tofs)]]> h2) h3 → h3 !! bw = None →
  collect (WPtr bw :: e :: WPtr bt :: sv :: an :: WPtr bm :: stk ++ ir_list g')
    (<[bw := Block 251 [WCode (pc + 1 + sofs)]]> h3) h4 → h4 !! bz = None →
  collect (WPtr bz :: e :: WPtr bm :: stk ++ ir_list g')
    (<[bz := Block 0 [WPtr bt; WPtr bw; an; sv; e]]> h4) h5 → h5 !! ba = None →
  collect (WPtr ba :: e :: stk ++ ir_list g') (<[ba := Block 5 [WPtr bm; WPtr bz]]> h5) h6 → h6 !! bc = None →
  ∃ h0, rtc (gc_step_full g) (St pc stk (WPtr bm) e x h) (St pc stk (WPtr bm) e x h0) ∧
    handler_y prog acc g MAKESWITCHBLOCK (St pc stk (WPtr bm) e x h0)
      (St (pc + 4) stk (WPtr bc) e x (<[bc := Block 247 [WCode acc; WInt 2; WPtr ba]]> h6)).
Proof.
  move=> Hpc Hp0 Hp1 Hp2 Hp3 Hann Hsz Hbm Htm Hat Hbat Hnc Hnce Eg Hbg Hgo Han Hpo Hz Hpos Eg'.
  have Hpos' : 0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧
      abl.(blk_fields) !! 1%nat = Some f1 ∧
      (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) stk) ∧
      ∃ bs h1, sv = WPtr bs ∧ collect (WPtr bat :: e :: an :: WPtr bm :: stk ++ ir_list g) h h1 ∧ h1 !! bs = None ∧
               H1 = <[bs := Block Default_tag saved]> h1.
  { move=> /[dup] /Hpo [b1 [abl' [f1' [E1 [Hb1 [Hao _]]]]]] /Hpos [b2 [abl [f1 [E2 [Hb2 Hr]]]]].
    subst an. case: E2 => ?; subst b2. rw Hb1 in Hb2. case: Hb2 => ?; subst abl'. by exists b1, abl, f1. }
  subst g'. apply: (makeswitch_step prog acc g pc stk (WPtr bm) e x h tofs sofs annot sz bm tm fm
    (WPtr bat) t bg gbl an saved sv H1) => //.
  - by rw /operand bool_decide_true.
  - apply: operand_add; [lia|lia|]. by rw (_ : (Z.to_nat pc + Z.to_nat 1 = Z.to_nat pc + 1)%nat); [|lia].
  - apply: operand_add; [lia|lia|]. by rw (_ : (Z.to_nat pc + Z.to_nat 2 = Z.to_nat pc + 1 + 1)%nat); [|lia].
  - apply: operand_add; [lia|lia|]. by rw (_ : (Z.to_nat pc + Z.to_nat 3 = Z.to_nat pc + 1 + 1 + 1)%nat); [|lia].
  - by rw /word_tag Hbat.
Qed.

(** The layouts of the parts of the handler ([rocq_makeswitchblock_save],
    [rocq_makeswitchblock_wrappers], [rocq_makeswitchblock_accu]): each
    specification relates the projections of its final layout to those of
    its initial one; the save's is a case on [sz = 0]. *)
Ltac msb_if_layout :=
  match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Ltac msb_proj_chain :=
  repeat match goal with
  | E : ?f ?X = ?f ?Y |- ?f ?X = _ => rw E
  end;
  first [ reflexivity | msb_if_layout ].
Lemma msb_gdp_if (b : bool) L A : vl_gdp (if b then L else vmlay_set_addr L A) = vl_gdp L.
Proof. by case: b. Qed.
(** The root [rocq_global_data] of every collection, as [vl_gdp] of the
    entry layout. *)
Ltac msb_gdp_norm :=
  repeat match goal with
  | H : context [vl_gdp (if ?b then ?L else vmlay_set_addr ?L ?A)] |- _ => rw (msb_gdp_if b L A) in H
  end;
  repeat match goal with
  | E : vl_gdp ?X = vl_gdp ?Y, H : context [vl_gdp ?X] |- _ =>
      lazymatch type of H with vl_gdp X = _ => fail | _ => rw E in H end
  end.

Ltac msb_final_tac :=
  msb_gdp_norm;
  match goal with |- context [gc_step_full ?g] => eapply (msb_final _ _ g g) end;
  first [eassumption | reflexivity].

(** The collections of [rocq_makeswitchblock_wrappers] and
    [rocq_makeswitchblock_accu], whose intermediate heaps and blocks
    appear only there: from the hypotheses given by the allocations. *)
Ltac makeswitchblock_collect_side :=
  repeat eexists; repeat split; eassumption.

Ltac sidecond_hook ::=
  try (solve [msb_code_side]);
  try (lazymatch goal with
       | |- ∃ _, collect _ _ _ ∧ _ => solve [makeswitchblock_collect_side]
       end);
  try (lazymatch goal with
       | |- ∃ _, _ ∧ handler_y _ _ _ MAKESWITCHBLOCK _ _ => solve [msb_final_tac]
       | |- vl_prog _ = vl_prog _ => solve [msb_proj_chain]
       | |- vl_code _ = vl_code _ => solve [msb_proj_chain]
       | |- vl_atoms _ = vl_atoms _ => solve [msb_proj_chain]
       | |- vl_gdp _ = vl_gdp _ => solve [msb_proj_chain]
       end).
