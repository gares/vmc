(** * Automation for [step_GRABREC] (c/src/vm_fix.c)

    Imported by vm_fix.c only: it extends [vm_refine] (Rules.v), the
    refinement of the context that Lithium runs on a word of unknown shape,
    so that it unfolds [grabrec_pre] (ModelFix.v) and identifies two lookups
    of the same index (the recursive argument read by the C, and the one of
    [grabrec_pre]); the implications of [grabrec_pre] are then specialised
    by the facts of the branch taken. *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelFix Types Rules RulesClosure RulesFix.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

Ltac vm_refine_step ::=
  match goal with
  | H : grabrec_pre _ _ _ _ _ |- _ => rw /grabrec_pre in H
  | H1 : ?l !! ?i = Some ?a, H2 : ?l !! ?i = Some ?b |- _ =>
      tryif constr_eq a b then fail else (rw H1 in H2; injection H2 as H2; subst)
  | H1 : blk_fields ?bl !! ?i = Some ?a, H2 : blk_fields ?bl !! ?j = Some ?b |- _ =>
      tryif constr_eq a b then fail else
      (let E := fresh "E" in assert (E : i = j) by lia; rw E in H1; rw H1 in H2; injection H2 as H2; subst)
  | H : ?P → _ |- _ =>
      lazymatch type of P with Prop => idtac end;
      let HP := fresh "HP" in
      assert P as HP by (first [assumption | unfold stack_free in *; lia]);
      specialize (H HP); clear HP
  | H : ?l !! ?j = Some ?w, Hd : drop ?m ?l = _ |- _ =>
      is_var w;
      let E := fresh "E" in
      first [ assert (E : j = (m + 0)%nat) by (unfold stack_free in *; lia)
            | assert (E : j = (m + 1)%nat) by (unfold stack_free in *; lia)
            | assert (E : j = (m + 2)%nat) by (unfold stack_free in *; lia)
            | assert (E : j = (m + 3)%nat) by (unfold stack_free in *; lia) ];
      first [rw E -lookup_drop Hd /= in H | rw -lookup_drop Hd /= in H]; clear E; injection H as <-
  | H : ir_gdata (vl_gdp ?L) = WPtr ?b |- context [ir_gdata (vl_gdp ?L)] =>
      rw H
  | H : ir_atoms (vl_gdp ?L) = WPtr ?b |- context [ir_atoms (vl_gdp ?L)] =>
      rw H
  | H : ptr_word ?b ?k = ptr_word ?b' ?k' |- _ =>
      apply ptr_word_inj in H; destruct H
  end.

(** The postcondition of [step_GRABREC]: the collection of the first
    allocation (or none), then the case of [handler_y]. *)
Ltac vm_lookup_arith' :=
  match goal with H : ?l !! ?i = Some _ |- ?l !! ?j = Some _ =>
    let E := fresh "E" in assert (E : j = i) by lia; rw E; exact H end.
Ltac vm_grabrec_prem :=
  first [ eassumption | reflexivity
        | (apply: operand_lookup; [lia|first [eassumption | vm_lookup_arith']]) | lia
        | (match goal with H : ?l !! ?i = Some _ |- ?l !! ?j = Some _ =>
             let E := fresh "E" in assert (E : j = i) by lia; rw E; exact H end)
        | (match goal with Hc : collect ?ws ?h0 ?h1 |- is_accu_word ?h1 ?w = _ =>
             rw (is_accu_word_collect ws h0 h1 w Hc); [eassumption|];
             apply elem_of_cons; right; apply elem_of_cons; right; apply elem_of_app; left;
             apply: list_elem_of_lookup_2; eassumption end)
        | (match goal with
           | Hd : drop ?n ?s = WRet _ :: _ :: WInt _ :: _ |- drop ?k ?s = WRet _ :: _ :: WInt _ :: _ =>
               let E := fresh "E" in assert (E : k = n) by lia; rw E Hd; repeat f_equal; lia
           end)
        | (rw ?drop_drop; first [reflexivity | repeat f_equal; lia]) ].
Ltac vm_grabrec_post :=
  vm_refine_context;
  eexists; split;
  [ first [ (apply: rtc_once; split; [simpl; eassumption | reflexivity]) | apply: rtc_refl ]
  | first [ (eapply handler_grabrec'; vm_grabrec_prem)
          | (eapply handler_grabrec_partial'; vm_grabrec_prem)
          | (eapply handler_grabrec_accu'; vm_grabrec_prem) ] ].

(** The preconditions of the helpers and the bounds of the reads. *)
Ltac grabrec_precondition :=
  vm_refine_context; vm_lookup_lens;
  first [ assumption
        | (match goal with H : ?l !! ?i = Some _ |- ?l !! ?j = Some _ =>
             let E := fresh "E" in assert (E : j = i) by lia; rw E; exact H end)
        | (eexists; split; eassumption)
        | (do 4 eexists; split_and!; first [reflexivity | eassumption | lia | vm_lookup_arith'])
        | (do 2 eexists; apply: drop_S; eassumption)
        | (do 4 eexists;
           match goal with Hd : drop ?n ?s = WRet _ :: _ |- drop ?m ?s = _ =>
             let E := fresh "E" in assert (E : m = n) by lia; rw E; exact Hd end)
        | (vm_drop_lengths; unfold stack_free in *; lia) ].

(** A postcondition of a helper stated at [pc0 + 1 - 1]. *)
Ltac vm_grabrec_lift :=
  vm_refine_context;
  match goal with
  | H : handler_y _ _ _ GRABREC (St ?p _ _ _ _ _) _ |- ∃ _, rtc _ (St ?q _ _ _ _ _) _ ∧ _ =>
      let E := fresh "E" in assert (E : p = q) by lia; rw E in H;
      match goal with H' : rtc _ _ _ |- _ => rw E in H' end;
      eexists; split; eassumption
  end.

Ltac grabrec_side := first [ vm_grabrec_lift | vm_grabrec_post | grabrec_precondition ].

(** The postcondition of [rocq_grabrec_env]. *)
Ltac grabrec_env_postcondition :=
  vm_refine_context;
  do 4 eexists; split_and!;
  first [ reflexivity | eassumption | lia
        | (match goal with H : ?l !! ?i = Some _ |- ?l !! ?j = Some _ =>
             let E := fresh "E" in assert (E : j = i) by lia; rw E; exact H end)
        | (f_equal; lia) ].
