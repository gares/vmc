(** * Lithium rules for the cofixpoint handlers (c/src/vm_cofix.c)

    Imported by vm_cofix.c for its proofs. [caml_modify] (vm_state.h)
    writes a field of a block of the heap: the C takes the block out of
    [heap_own] to compute the field's address ([Rules.type_cast_vmword_ptr]),
    and [subsume_heap_own_delete_setfield] puts it back with the field
    written, as the heap [ModelCofix.setfield_heap] of the specifications. *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelFix ModelCofix CofixAlloc Types Rules RulesSlice RulesFix.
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
  (** [subsume_heap_own_delete_setfield] when a new block [bx] (the atom
      of rocq_closurecofix_fun) is also put into the heap: its header and
      fields first, then the block written. *)
  Lemma subsume_heap_own_delete_setfield_insert A M L1 h1 b (L2 : A → vmlay) h2 b2 n w bx tag fields T :
    (∃ x, ⌜L1 = L2 x⌝ ∗ ⌜h1 = h2 x⌝ ∗ ⌜b = b2 x⌝ ∗
      find_in_context (FindDirect (λ '(b', n'), block_hdr (addr_of L1 b') n' (tag x))) (λ '(b', n'),
      ⌜b' = bx x⌝ ∗ ⌜n' = length (fields x)⌝ ∗
      (addr_of L1 (bx x)) ◁ₗ array value_ly ((fields x `at_type` vmword L1)%I) ∗
      ⌜h1 !! bx x = None⌝ ∗ ⌜bx x ∈ dom (vl_addr L1)⌝ ∗
      li_tactic (vm_find_block h1 b) (λ ob,
        match ob with
        | Some blk =>
            ⌜b ∈ dom (vl_addr L1)⌝ ∗
            block_hdr (addr_of L1 b) (length blk.(blk_fields)) blk.(blk_tag) ∗
            (addr_of L1 b) ◁ₗ array value_ly
              (<[Z.to_nat (n x) := (w x) @ vmword L1]> (blk.(blk_fields) `at_type` vmword L1)) ∗ T x
        | None => False
        end)))
    ⊢ subsume (heap_own L1 (delete b h1)) M
        (λ x : A, heap_own (L2 x)
           (setfield_heap (<[bx x := Block (tag x) (fields x)]> (h2 x)) (WPtr (b2 x)) (n x) (w x))) T.
  Proof.
    iIntros "(%x & -> & -> & -> & HF) Hh". iExists x.
    iDestruct "HF" as ([b' n']) "(Hhdr' & -> & -> & Harr' & %Hbx & %Hdx & HT)".
    rw /li_tactic /vm_find_block.
    case Hlk: (h2 x !! b2 x) => [blk|]; [|by iDestruct "HT" as %[]].
    iDestruct "HT" as "(% & Hhdr & Harr & HT)". iFrame "HT". iModIntro.
    have Hne : b2 x ≠ bx x by move=> E; rw E Hbx in Hlk.
    have -> : setfield_heap (<[bx x := Block (tag x) (fields x)]> (h2 x)) (WPtr (b2 x)) (n x) (w x)
            = <[bx x := Block (tag x) (fields x)]> (setfield_heap (h2 x) (WPtr (b2 x)) (n x) (w x)).
    { rw /setfield_heap (lookup_insert_ne _ _ _ _ (not_eq_sym Hne)) Hlk. exact: insert_insert_ne. }
    iDestruct (heap_own_setfield with "Hh Hhdr Harr") as "Hh"; [done|done|].
    iApply (heap_own_insert with "Hh"); [|done|].
    - by rw /setfield_heap Hlk (lookup_insert_ne _ _ _ _ Hne).
    - rw /block_own /=. iFrame.
  Qed.
  Definition subsume_heap_own_delete_setfield_insert_inst := [instance subsume_heap_own_delete_setfield_insert].
  Global Existing Instance subsume_heap_own_delete_setfield_insert_inst | 1.
End rules.

(** Side conditions of the CLOSURECOFIX functions (vm_cofix.c). *)
Ltac cofix_proj1 f :=
  repeat match goal with
  | H : f ?L1 = f ?L, Hc : context [f ?L1] |- _ =>
      lazymatch type of Hc with f _ = _ => fail | _ => rw H in Hc end
  | H : f ?L1 = f ?L |- context [f ?L1] => rw H
  end.
(** The projections of the layouts of the callees as those of the entry
    layout. *)
Ltac cofix_gdp :=
  cofix_proj1 vl_gdp; cofix_proj1 vl_prog; cofix_proj1 vl_atoms; cofix_proj1 vl_code;
  cofix_proj1 vl_stk; cofix_proj1 vl_cap.

Ltac cofix_side :=
  first [ congruence
        | (exists []; split_and!; [done|done|exact: accus_start])
        | lazymatch goal with
          | Hb : ?H2 !! ?b = None, Hi : accus_inv _ _ _ ?bas ?H |- ∃ bas0, _ =>
              exists (b :: bas); split_and!; [done|rw /=; lia|];
              cofix_gdp; apply: accus_step; [exact: Hi|eassumption|exact: Hb]
          end ].

(** The fields of the closure of a cofixpoint while its free variables
    are copied: [blk_tys], then the last field, already written. Kept
    folded, so that the slots are found by [cofix_ctys_lookup_uninit]. *)
Definition cofix_ctys `{!typeG Σ} (L : vmlay) (pre : list type) (ws : list word) (n : nat) (t : type)
    : list type :=
  blk_tys L pre ws n ++ [t].
Global Typeclasses Opaque cofix_ctys.
Arguments cofix_ctys : simpl never.

Section blk.
  Context `{!typeG Σ}.

  Lemma cofix_ctys_lookup_uninit L pre ws n t j :
    (length pre + length ws ≤ j < length pre + length ws + n)%nat →
    cofix_ctys L pre ws n t !! j = Some (uninit value_ly).
  Proof.
    move=> ?. rw /cofix_ctys lookup_app_l; last by rw length_blk_tys; lia.
    exact: blk_tys_lookup_uninit.
  Qed.

  Lemma length_cofix_ctys L pre ws n t : length (cofix_ctys L pre ws n t) = (length pre + length ws + n + 1)%nat.
  Proof. by rw /cofix_ctys length_app length_blk_tys /=. Qed.

  (** The last field of the closure, written after the accumulators. *)
  Lemma cofix_ctys_entry L pre ws ws' m n w w' j :
    ws = ws' → m = S n → w' = w → j = (length pre + length ws + n)%nat →
    <[j := (w' @ vmword L)%I]> (blk_tys L pre ws m) = cofix_ctys L pre ws' n (w @ vmword L).
  Proof.
    move=> <- -> -> ->. rw /cofix_ctys /blk_tys replicate_S_end !app_assoc.
    rw insert_app_r_alt; last by rw !length_app length_fmap length_replicate; lia.
    rw !length_app length_fmap length_replicate.
    by have -> : (length pre + length ws + n - (length pre + length ws + n) = 0)%nat by lia.
  Qed.

  Lemma cofix_ctys_step L pre ws1 ws2 k1 k2 m1 m2 w t j :
    ws2 !! k1 = Some w → k2 = (k1 + 1)%nat → m1 = S m2 → j = (length pre + length ws1 + k1)%nat →
    <[j := (w @ vmword L)%I]> (cofix_ctys L pre (ws1 ++ take k1 ws2) m1 t) =
      cofix_ctys L pre (ws1 ++ take k2 ws2) m2 t.
  Proof.
    move=> Hw -> -> ->. have Hk : (k1 < length ws2)%nat by apply: lookup_lt_Some.
    rw /cofix_ctys insert_app_l; last first.
    { rw length_blk_tys !length_app length_take. lia. }
    rw blk_tys_insert; last by rw length_app length_take; lia.
    by rw -app_assoc Nat.add_1_r (take_S_r _ _ w).
  Qed.

  Lemma cofix_ctys_exit L pre ws1 ws2 k n m (w : word) :
    k = n → m = 0%nat →
    cofix_ctys L pre (ws1 ++ take k ws2) m (w @ vmword L) = blk_tys L pre (ws1 ++ take n ws2 ++ [w]) 0.
  Proof. move=> -> ->. by rw /cofix_ctys /blk_tys /= !app_nil_r !fmap_app -!app_assoc. Qed.
End blk.

Section subsume.
  Context `{!typeG Σ}.

  (** Subsuming a block array into a [cofix_ctys] (loop invariants), as
      [RulesSlice.subsume_array_blk_tys]. *)
  Lemma subsume_array_cofix_ctys A M l tys1 (L : A → vmlay) pre ws n t T :
    (∃ x, ⌜tys_le tys1 (cofix_ctys (L x) (pre x) (ws x) (n x) (t x))⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array value_ly tys1) M
        (λ x, l ◁ₗ array value_ly (cofix_ctys (L x) (pre x) (ws x) (n x) (t x))) T.
  Proof.
    iIntros "(%x & %Hle & HT)". rw !/(ty_own (array _ _))/=. iIntros "(%Hly & #Hb & Hl) !>".
    iExists x. iFrame "HT". rw !/(ty_own (array _ _))/=.
    move: Hle. move: (cofix_ctys (L x) (pre x) (ws x) (n x) (t x)) => l2 [Hlen Hle].
    rw -Hlen. iSplit; [done|]. iSplit; [done|].
    iApply (big_sepL_impl2 with "Hl"); [done|]. iIntros "!>" (k t1 t2 H1 H2) "Ht".
    by iApply (Hle k t1 t2 H1 H2).
  Qed.
  Definition subsume_array_cofix_ctys_inst := [instance subsume_array_cofix_ctys].
  Global Existing Instance subsume_array_cofix_ctys_inst | 0.

  (** [RulesSlice.subsume_array_insert_place] for a [cofix_ctys]. *)
  Lemma subsume_array_insert_place_cofix A M l (i : nat) l' tys (L2 : A → vmlay) pre ws n t T :
    find_in_context (FindLoc l') (λ '(β, ty), ⌜β = Own⌝ ∗
      subsume (l ◁ₗ array value_ly (<[i := ty]> tys)) M
        (λ x, l ◁ₗ array value_ly (cofix_ctys (L2 x) (pre x) (ws x) (n x) (t x))) T)
    ⊢ subsume (l ◁ₗ array value_ly (<[i := place l']> tys)) M
        (λ x, l ◁ₗ array value_ly (cofix_ctys (L2 x) (pre x) (ws x) (n x) (t x))) T.
  Proof.
    iDestruct 1 as ([β ty]) "[Hl [-> HT]]". iIntros "Harr". iApply "HT".
    rw !/(ty_own (array _ _))/= !length_insert. iDestruct "Harr" as "(%Hly & #Hb & Hall)".
    iSplit; [done|]. iSplit; [done|].
    destruct (decide (i < length tys)%nat) as [Hi|Hi].
    - iDestruct (big_sepL_insert_acc _ _ i (place l') with "Hall") as "[Hp Hc]".
      { by rw list_lookup_insert_eq. }
      rw /ty_own /=. iDestruct "Hp" as %->.
      iDestruct ("Hc" $! ty with "Hl") as "Hall". by rw list_insert_insert_eq.
    - rw !list_insert_ge; [done|lia|lia].
  Qed.
  Definition subsume_array_insert_place_cofix_inst := [instance subsume_array_insert_place_cofix].
  Global Existing Instance subsume_array_insert_place_cofix_inst | 0.
End subsume.

Create Rewrite HintDb vmh_cofix_ctys.
#[export] Hint Rewrite @cofix_ctys_lookup_uninit using vm_blk_solve : vmh_cofix_ctys.
#[export] Hint Rewrite @length_cofix_ctys : vmh_cofix_ctys.
(* The normalisation of RcFast.v, with the hints of [cofix_ctys]: only the
   proofs of vm_cofix.c import this file. *)
Ltac lithium.hooks.normalize_hook ::=
  repeat (progress (vmn_step; try (autorewrite with vmh_cofix_ctys))); exact eq_refl.

Lemma lookup_mid (ws1 ws2 : list word) w w' j :
  (ws1 ++ w :: ws2) !! j = Some w' → j = length ws1 → w' = w.
Proof. move=> H Ej. subst j. rw lookup_app_r // Nat.sub_diag in H. by case: H. Qed.

Lemma lookup_rest (ws1 ws2 : list word) w w' j k :
  (ws1 ++ w :: ws2) !! j = Some w' → j = (length ws1 + 1 + k)%nat → ws2 !! k = Some w'.
Proof.
  move=> H Ej. subst j. rw lookup_app_r in H; last lia.
  have E : (length ws1 + 1 + k - length ws1 = S k)%nat by lia.
  by rw E in H.
Qed.

Lemma lookup_rest_cons (w : word) ws2 w' j k :
  (w :: ws2) !! j = Some w' → j = S k → ws2 !! k = Some w'.
Proof. move=> H Ej. by subst j. Qed.

(** The copy loops of the closure of CLOSURECOFIX: the last field, then
    the free variables, then the full block. *)
Ltac cofix_take_eq := rw ?take_0 ?app_nil_r; solve [reflexivity | apply: take_ge; lia].
Ltac cofix_len := simpl; rw ?length_take; lia.

Ltac cofix_mid w :=
  match goal with H : (_ ++ _ :: _) !! _ = Some w |- _ => apply: (lookup_mid _ _ _ _ _ H); lia end.
Ltac cofix_same w := first [reflexivity | cofix_mid w].
Ltac cofix_rest w :=
  match goal with
  | H : (_ ++ _ :: _) !! _ = Some w |- _ => apply: (lookup_rest _ _ _ _ _ _ H)
  | H : (_ :: _) !! _ = Some w |- _ => apply: (lookup_rest_cons _ _ _ _ _ H)
  end.

Ltac cofix_blk :=
  vm_compare_to_inequalities; apply: tys_le_eq;
  lazymatch goal with
  | |- <[_ := (?w @ vmword _)%I]> (blk_tys _ _ _ _) = cofix_ctys _ _ _ _ _ =>
      apply: cofix_ctys_entry; [cofix_take_eq|lia|cofix_same w|cofix_len]
  | |- <[_ := (?w @ vmword _)%I]> (cofix_ctys _ _ _ _ _) = cofix_ctys _ _ _ _ _ =>
      apply: cofix_ctys_step; [cofix_rest w|..]; simpl; lia
  | |- cofix_ctys _ _ _ _ _ = blk_tys _ _ _ _ =>
      apply: cofix_ctys_exit; lia
  end.

(** The closure of a cofixpoint, once its first two fields are written. *)
Ltac cofix_close :=
  vm_compare_to_inequalities; rw /blk_tys /= ?app_nil_r;
  repeat (apply: tys_le_cons; [first [ apply: ty_le_refl | move=> ?; apply: int_vmword_le; vm_bounds_lia | vm_code_le ] |]);
  rw ?fmap_app; apply: tys_le_refl.

(** The code pointer [pc + pc[i]] of the closure of the cofixpoint [i]. *)
Ltac cofix_lbl :=
  vm_compare_to_inequalities;
  first [ vm_lbl_bound
        | (match goal with
           | H : ∀ j : nat, (j < _)%nat → 0 ≤ lbl_at ?prog ?p j ≤ _ |- context [lbl_at ?prog ?p ?k] =>
               have := H k ltac:(lia); lia
           end)
        | (f_equal; symmetry; eapply lbl_at_val; [eassumption|lia|lia]) ].

(** The word [sp[i]] of rocq_closurecofix_fun and rocq_closurecofix_rest:
    the accumulator [bas !!! i]. *)
Ltac cofix_refine_sp :=
  match goal with
  | H : ((WPtr <$> ?bas) ++ _) !! ?j = Some ?w |- _ =>
      is_var w;
      let E := fresh "E" in
      have E := cofix_sp_word _ _ _ _ H ltac:(rw ?length_fmap; lia); subst w
  end.
Global Hint Extern 4 (LiEntails _ _ (li_tactic vm_refine _)) =>
  cofix_refine_sp; eapply vm_refine_tac; shelve : li_entails.

(** [WPtr ba ∈ roots], [ba] one of the accumulators [bas]. *)
Ltac cofix_in_go Hm :=
  first [ exact Hm | (apply: list_elem_of_further; cofix_in_go Hm) | (apply elem_of_app; left; cofix_in_go Hm) ].
Ltac cofix_in :=
  match goal with
  | Hb : ?bas !! _ = Some ?ba |- WPtr ?ba ∈ _ =>
      let Hm := fresh "Hm" in
      assert (Hm : WPtr ba ∈ WPtr <$> bas)
        by (apply: list_elem_of_fmap_2; exact: list_elem_of_lookup_2 Hb);
      cofix_in_go Hm
  end.

(** The block of the accumulator [ba] after the allocations of
    rocq_closurecofix_fun. *)
Ltac cofix_find :=
  lazymatch goal with |- ?h3 !! ?ba = _ =>
    match goal with
    | Hc2 : collect _ (<[?bf := _]> ?h2) h3, Hc1 : collect _ ?h ?h2, Hbf : ?h2 !! ?bf = None,
      Hinv : funs_inv _ _ _ _ ?bas _ _ _ ?h, Hb : ?bas !! _ = Some ba |- _ =>
        apply: (cofix_fun_lookup _ _ _ _ _ _ _ _ _ Hc1 _ (funs_inv_accu_at _ _ _ _ _ _ _ _ _ _ Hinv Hb) Hbf Hc2 _);
        cofix_in
    end
  end.
Global Hint Extern 9 (LiEntails _ _ (li_tactic (vm_find_block _ _) _)) =>
  eapply vm_find_block_tac; [cofix_find|shelve] : li_entails.

Ltac cofix_ba :=
  first [ reflexivity
        | match goal with Hb : ?bas !! _ = Some ?ba |- ?ba = ?bas !!! _ => by rw (lookup_total_of _ _ _ Hb) end ].

(** The postcondition of rocq_closurecofix_fun: [funs_inv_step]. *)
Ltac cofix_fun_post :=
  let h0 := fresh "h0" in let Hi := fresh "Hi" in
  try apply: funs_imp_setfield_fold;
  rw /funs_imp; move=> h0 Hi; cofix_gdp;
  apply: (funs_inv_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi);
  (* the first collection fixes the roots, the second the code *)
  try (lazymatch goal with |- collect (?g :: _) _ _ => is_evar g; eassumption end);
  try (lazymatch goal with |- collect _ _ _ => eassumption end);
  first [ lia | eassumption | cofix_ba
        | (move=> ? ?; exact: list_elem_of_fmap_2)
        | set_solver
        | (rw lbls_at_lookup_total //; lia) ].

(** The second loop of CLOSURECOFIX (rocq_closurecofix_funs). *)
Ltac cofix_funs_side :=
  cofix_gdp;
  first [
    match goal with
    | Hpre : funs_inv _ _ _ _ _ _ ?h0 _ _, Himp : funs_imp _ _ _ _ _ _ _ _ _ _
      |- ∃ _, funs_inv _ _ _ _ _ _ _ _ _ =>
        exists h0; apply: (funs_imp_apply _ _ _ _ _ _ _ _ _ _ _ _ Himp Hpre); lia
    end
  | match goal with
    | Hf : funs_imp _ _ _ _ _ _ _ ?H _ ?H', Himp : funs_imp _ _ _ _ _ _ _ _ _ ?H
      |- funs_imp _ _ _ _ _ _ _ _ _ ?H' =>
        apply: (funs_imp_trans _ _ _ _ _ _ _ _ _ _ _ _ _ Himp Hf); lia
    end
  | match goal with |- funs_imp _ _ _ _ _ _ _ ?H _ ?H => apply: funs_imp_refl; lia end
  | match goal with
    | Himp : funs_imp _ _ _ _ _ _ _ _ _ ?H |- funs_imp _ _ _ _ _ _ _ _ _ ?H =>
        apply: (funs_imp_eq _ _ _ _ _ _ _ _ _ _ _ Himp); lia
    end ].

Ltac cofix_nonempty :=
  match goal with |- ?l ≠ [] => let E := fresh "E" in move=> E; subst l; simpl in *; lia end.

(** rocq_closurecofix_rest: the second loop starts from the accumulators
    ([funs_start]) and ends with the heap of [funs_inv] at [nf]. *)
Ltac cofix_start Hacc := apply: funs_start; [exact Hacc|cofix_nonempty].

Ltac cofix_rest_side :=
  cofix_gdp;
  first [
    match goal with
    | Hacc : accus_inv _ _ _ _ _ |- ∃ _, funs_inv _ _ _ _ _ _ _ _ _ =>
        eexists; cofix_start Hacc
    end
  | match goal with
    | Hacc : accus_inv _ _ _ _ _, Hf : funs_imp _ _ _ _ _ _ _ _ _ _ |- funs_inv _ _ _ _ _ _ _ _ _ =>
        apply: (funs_imp_apply _ _ _ _ _ _ _ _ _ _ _ _ Hf); [cofix_start Hacc|lia]
    end ].

(** Side conditions on the projections of the layouts. *)
Ltac cofix_proj :=
  cofix_gdp; first [ done | lia | cofix_lbl | closurerec_label_bounds_lia ].

(** The stack after [sp = sp + nfunc + 1 + nvars] (rocq_closurecofix_rest). *)
Global Instance simpl_and_cofix_drop (c n1 n2 : nat) (bas : list blk) (stk ws : list word) :
  SimplAndUnsafe ((c - length ws)%nat = (c - (length bas + S (length stk)) + n1 + 1 + n2)%nat)
    (ws = drop n2 stk ∧ n1 = length bas ∧ (n2 ≤ length stk)%nat ∧ (length bas + S (length stk) ≤ c)%nat).
Proof. split => -[-> [? [? ?]]]. rw length_drop. lia. Qed.

(** The postcondition of step_CLOSURECOFIX: [closurecofix_step']. *)
Ltac cofix_step_side :=
  cofix_gdp; vm_refine_context; repeat case_bool_decide; try (exfalso; lia);
  lazymatch goal with
  | |- ∃ _ _, _ ∧ handler_z _ _ _ CLOSURECOFIX _ _ ∧ _ =>
      eapply closurecofix_step';
      try (match goal with |- drop _ _ = drop _ _ => reflexivity end);
      try (match goal with |- collect _ _ _ => eassumption end);
      try (match goal with |- funs_inv _ _ _ _ _ _ _ _ _ => eassumption end);
      first [ reflexivity | eassumption | lia | cofix_ba
            | (apply: operand_lookup; [lia | first [eassumption | vm_lookup_arith_fix]])
            | (case_bool_decide; first [reflexivity | (exfalso; lia)])
            | (f_equal; lia) | (repeat f_equal; lia) | (subst; reflexivity) ]
  end.

(** The postcondition of rocq_closurecofix_rest. *)
Ltac cofix_rest_post :=
  cofix_gdp;
  match goal with
  | Hacc : accus_inv _ _ (<[?bt := _]> ?h2) ?bas _ |- ∃ _ _ _, _ =>
      exists bt, bas, h2; split_and!; [eassumption|eassumption|eassumption|eassumption|cofix_rest_side]
  end.

(** The stack after the pops of rocq_closurecofix_rest. *)
Ltac cofix_stack_le :=
  match goal with
  | |- stack_le _ (stack_tys ?L ((WPtr <$> ?bas) ++ ?w :: ?stk)) (stack_tys ?L (drop ?n ?stk)) =>
      rw (cofix_drop_eq bas w stk n); apply: stack_tys_drop_le;
      rw ?length_app ?length_fmap /=; lia
  end.
