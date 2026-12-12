(** * Lithium rules for CLOSURE and SWITCH (c/src/vm_slice.c) *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model Types Rules ModelSlice RulesSlice.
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
Ltac vm_closure_side :=
  vm_compares; vm_refine_all; vm_lookups;
  repeat match goal with H : ?S = (if _ then _ else _) |- _ => subst S end;
  rw ?length_take ?length_drop ?length_cons; repeat case_bool_decide; simpl in *; vm_arith.

(** CLOSURE: the collection happens after the optional push. *)
Ltac vm_gc_closure2 :=
  apply: rtc_once; split; [rw /st_roots /=|reflexivity];
  match goal with H : collect _ _ _ |- _ =>
    apply: (collect_roots_sub _ _ _ _ H); move=> w;
    match goal with |- context [if ?c then _ else _] => destruct c end; set_solver end.

Ltac vm_closure_handler2 :=
  vm_compares; apply: handler_closure';
  [ lia | eassumption
  | rw Z2Nat.inj_add; [|lia|lia]; rw (_ : Z.to_nat 1 = 1%nat) //; eassumption
  | lia | eassumption | eassumption ].

(** Leaving the copy loop: every field is written. *)
Ltac vm_closure_exit :=
  vm_compares;
  match goal with
  | |- blk_tys _ _ (take ?k ?S) (?n - ?k) = _ =>
      let E := fresh "E" in
      assert (E : k = n) by lia; rw E Nat.sub_diag /blk_tys app_nil_r; reflexivity
  end.

(** A total lookup in a concrete list at an index equal, up to arithmetic,
    to a small constant (e.g. the slot of a stack word after [sp] moved). *)
Ltac vm_total_idx :=
  match goal with
  | |- context [?l !!! ?i] =>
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
      let E := fresh "E" in
      assert (E : i = j) by (unfold stack_free in *; simpl in *; lia); rw -E; exact H
  end.
Ltac unsolved_sidecond_hook ::=
  try (solve [ vm_total_idx | apply: hx_pushacc_n; [vm_in|vm_lookup_arith] ]).
