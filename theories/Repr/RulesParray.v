(** * Automation for the handlers of primitive arrays (c/src/vm_parray.c)

    Imported by vm_parray.c only.

    - [type_read_hdr_byte_any]: the first byte of a header is the tag
      modulo 256, for any tag: [Is_accu] on a block of the pseudo-tag
      [parray_tag] reads 0 (RulesClosure.type_read_hdr_byte needs a tag
      below 256).
    - [vm_case_simpl_hyps] also unfolds [arr_tested].
    - [arr_is_accu_side]: the result of [rocq_arr_is_accu].
    - [RulesParraySpec.ccall_refine] (in the tactics of the handlers): the
      parts of the preconditions that the tests reached hold.
    - [ccall_side]: the preconditions of the calls and the postconditions
      ([ccall_call], [ccall_step]) of the handlers. *)
From refinedc.typing Require Import typing.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import Model ModelSlice ModelClosure ModelFix Types Rules RulesSlice RulesClosure RulesFix
  ModelParray RulesParraySpec.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

Lemma header_low_byte_any n t col : header_val n t col `mod` 256 = t `mod` 256.
Proof.
  rw /header_val.
  have -> : n * 1024 + col `mod` 4 * 256 + t `mod` 256 = t `mod` 256 + (n * 4 + col `mod` 4) * 256 by lia.
  rw Z_mod_plus_full Z.mod_mod //.
Qed.

Section hdr.
  Context `{!typeG Σ}.

  Lemma type_read_hdr_byte_any a E l l0 n t mc T :
    (∀ v, T v (hdr_ty l0 n t) ((t `mod` 256) @ int u8))
    ⊢ typed_read_end a E l Own (hdr_ty l0 n t) (IntOp u8) mc T.
  Proof.
    iIntros "HT". rw /typed_read_end. iIntros "Hh". rw {1}/ty_own/=. iDestruct "Hh" as "[%Hl [%col Hh]]".
    iApply fupd_mask_intro; [destruct a; solve_ndisj|]. iIntros "Hclose".
    rw /ty_own/=. iDestruct "Hh" as (w Hw Hly) "Hm".
    have Hlen := val_to_Z_length _ _ _ Hw. destruct w as [|b w']; [done|].
    rw /heap_mapsto_own_state. iDestruct (heap_mapsto_cons with "Hm") as "[Hb Hrest]".
    iExists 1%Qp, [b], ((t `mod` 256) @ int u8)%I. iFrame "Hb". iSplit.
    { iPureIntro. rw /has_layout_loc /aligned_to. case: caesium_config.enforce_alignment => //. by apply Z.divide_1_l. }
    iSplit; [done|].
    have Hb : val_to_Z [b] u8 = Some (t `mod` 256).
    { rw (val_to_Z_low_byte b w' _ Hw) header_low_byte_any //. }
    iSplitR. { iNext. unfold int; simpl_type. done. }
    iIntros "!>" (st) "Hb _". iMod "Hclose". iModIntro.
    iExists (hdr_ty l0 n t), ((t `mod` 256) @ int u8)%I.
    have -> : (if mc then mem_cast [b] (IntOp u8) st else [b]) = [b].
    { destruct mc => //. by apply: mem_cast_id_int. }
    iSplitR. { unfold int; simpl_type. done. }
    iSplitR "HT"; [|iApply "HT"].
    rw /ty_own/=. iSplit; [done|]. iExists col, (b :: w'). iFrame "%".
    rw /heap_mapsto_own_state. iApply heap_mapsto_cons. iFrame.
  Qed.
  Definition type_read_hdr_byte_any_inst := [instance type_read_hdr_byte_any].
  Global Existing Instance type_read_hdr_byte_any_inst | 0.

End hdr.

Ltac vm_case_simpl_hyps ::=
  repeat match goal with H : switch_pre _ _ _ _ _ |- _ => rw /switch_pre /switch_idx in H end;
  repeat match goal with H : grabrec_arg _ _ |- _ => rw /grabrec_arg in H end;
  repeat match goal with H : arr_tested _ (_ _) |- _ => rw /arr_tested in H end;
  repeat match goal with
  | H : is_Some _ |- _ => destruct H
  | H : ∃ _ : block, _ |- _ => destruct H as [? [? ?]]
  end;
  repeat match goal with H : False |- _ => destruct H end;
  vm_refine_destruct.

(** The result of [rocq_arr_is_accu]. *)
Ltac arr_is_accu_side :=
  vm_compare_to_inequalities; vm_refine_context;
  repeat match goal with H : arr_tested _ (_ _) |- _ => rw /arr_tested in H end;
  repeat match goal with
  | H : is_Some _ |- _ => destruct H
  | H : ∃ _ : block, _ |- _ => destruct H as [? [? ?]]
  end;
  repeat match goal with H : pseudo_hdr _ _ |- _ => destruct H as [ [? ?] | [? ?] ] end;
  unfold ordinary_block, parray_tag, camlprim_tag, Closure_tag in *;
  try lia;
  try (eexists; split; [eassumption|]);
  try unfold is_accu_word; simpl;
  repeat match goal with H : ?h !! ?b = Some _ |- context [?h !! ?b] => rw H; simpl end;
  repeat case_bool_decide; simplify_eq; try done; try lia;
  Z.div_mod_to_equations; lia.

(** ** The postconditions *)

Lemma arr_not_accu h w : arr_tested h w → is_accu_word h w ≠ Some true → is_accu_word h w = Some false.
Proof.
  case: w => //= [b [bl [-> _]]] /=. by case: bool_decide.
Qed.

Lemma ccall_jump prog gdp k nt pc stk a e x h w ofs :
  is_accu_word h w = Some true → w ∈ take nt (a :: stk) → operand prog pc = Some ofs →
  ccall_step prog gdp k nt (St pc stk a e x h) (St (pc + ofs) stk a e x h).
Proof. move=> ???. exact: cc_accu. Qed.

Lemma ccall_call_2 prog gdp k pc stk a e x h n bg gbl wf op h1 w h2 pc' stk' :
  arr_call_result op h1 (take k (a :: stk)) w h2 → ocaml_prim_word h wf op → arr_nargs op = k →
  collect (a :: e :: stk ++ ir_list gdp) h h1 →
  operand prog (pc + 1) = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg → h !! bg = Some gbl → ordinary_block gbl →
  gbl.(blk_fields) !! Z.to_nat n = Some wf →
  (k - 1 ≤ length stk)%nat → pc' = pc + 2 → stk' = drop (k - 1) stk →
  ccall_call prog gdp k (St pc stk a e x h) (St pc' stk' w e x h2).
Proof. move=> ??????????? -> ->. exact: ccall_call_intro. Qed.

Lemma ccall_operand_succ prog i n :
  0 ≤ i → prog !! (Z.to_nat i + 1)%nat = Some n → operand prog (i + 1) = Some n.
Proof. move=> ? H. apply: operand_lookup; first lia. by rw Z2Nat.inj_add // Nat.add_comm. Qed.

(** Replace the total lookups of the context by their values. *)
Ltac vm_lookups_hyps :=
  repeat match goal with
  | H : ?l !! ?i = Some ?v, H2 : context [?l !!! ?i] |- _ => rw (list_lookup_total_correct _ _ _ H) in H2
  end.

(** A premise of the lemmas: from the context, up to [operand]. *)
Ltac ccall_premise :=
  first [ eassumption | (simpl; eassumption) | reflexivity | (simpl; lia)
        | (apply: operand_lookup; [lia | eassumption])
        | (apply: ccall_operand_succ; [lia | eassumption]) | vm_normalize_lia ].

(** The arguments tested, none an accumulator. *)
Ltac ccall_tests :=
  simpl; repeat constructor;
  apply: arr_not_accu; eassumption.

Ltac ccall_post :=
  vm_norm; vm_lookups_hyps;
  first
    [ (* the jump *)
      eapply ccall_jump; [eassumption | simpl; set_solver | ccall_premise]
    | (* the call, in a handler *)
      apply: cc_call; [ccall_tests | first [eassumption | (eapply ccall_call_2; ccall_premise)]]
    | (* the call path *)
      eapply ccall_call_2; ccall_premise ].

(** The preconditions of [rocq_arr_is_accu], of the wrappers and of the call
    paths. *)
Ltac ccall_pre :=
  vm_norm; vm_lookups_hyps;
  first
    [ assumption
    | (eexists; split_and!; ccall_premise)
    | (do 4 eexists; split_and!; [ccall_premise..|eexists; split_and!; ccall_premise]) ].

Ltac ccall_side := first [ccall_post | ccall_pre].
