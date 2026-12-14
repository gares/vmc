(** * Faster versions of RefinedC's normalisation and side-condition
    preparation

    Tactics only: nothing here changes what is proved, only how fast the
    generated proofs of c/src/ find their proofs (PLAN.md, "speed up the
    RefinedC proofs"). Imported by [Rules.v], hence by every generated
    proof. *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Types.
From Ltac2 Require Ltac2.

(** [clear_unused_vars] (RefinedC, [typing/automation/proof_state.v]) is
    [repeat match goal with H : _ |- _ => … clear H end]: after each clear it
    scans the context again from the bottom, re-trying every variable it
    could not clear before, so it is quadratic in the size of the context
    (up to 8 s for one side condition of MAKESWITCHBLOCK). Here: one pass
    from the bottom of the context to the top. A variable can only occur
    below its declaration, so by the time a variable is tried every
    variable that could mention it has already been tried: one pass clears
    exactly the variables that the original's fixpoint clears. *)
Ltac rcf_try_clear_unused H :=
  let T := type of H in
  lazymatch T with
  | CURRENT_LOCATION _ _ => idtac
  | CASE_DISTINCTION_INFO _ _ => idtac
  | _ =>
      let ty := type of T in
      match ty with
      | Type => try clear H
      | Set => try clear H
      | _ => idtac
      end
  end.

Ltac2 rcf_clear_unused_vars () :=
  Ltac2.Control.enter (fun () =>
    Ltac2.List.iter
      (fun (h, _, t) =>
         (* hypotheses in [Prop] are never cleared: skip them without
            calling Ltac1 *)
         if Ltac2.Constr.equal (Ltac2.Constr.type t) 'Prop then ()
         else ltac1:(H |- rcf_try_clear_unused H) (Ltac2.Ltac1.of_ident h))
      (Ltac2.List.rev (Ltac2.Control.hyps ()))).

Ltac clear_unused_vars ::= ltac2:(rcf_clear_unused_vars ()).

(** A check: [A] is used only by [x], declared below it; both go, [n]
    (used by a hypothesis in [Prop]) stays. *)
Goal ∀ (A : Type) (x : A) (n : nat) (Hn : n = n) (P : Prop), P → P.
Proof. intros A x n Hn P HP. all: clear_unused_vars. Fail clear A. Fail clear x. clear Hn n. exact HP. Qed.

(** ** Normalisation by head symbol

    Lithium normalises pure goals with [autorewrite with lithium_rewrite]
    ([normalize_hook]): each of its ~95 hints is tried, by a full [rewrite]
    attempt (fresh evars over the whole context, a traversal of the goal),
    at every call (some 2000 calls per generated proof), which was 15-20% of
    the time of the slowest proofs. Here every hint is also put in a rewrite
    database of its own ([vmh_*]), and [normalize_hook] runs them in the
    order of [autorewrite], skipping the ones whose head symbol does not
    occur in the goal (a syntactic [context] match). *)

(** One rewrite database per hint ([vmh_*]), created here for all of them,
    filled here for Lithium's and RefinedC's hints and next to each
    [Hint Rewrite ... : lithium_rewrite] of [Repr/] for ours. *)
Create Rewrite HintDb vmh_blk_tys_lookup_uninit_drop.
Create Rewrite HintDb vmh_lookup_cons_fmap_fold.
Create Rewrite HintDb vmh_lookup_cons2_fmap_fold.
Create Rewrite HintDb vmh_lookup_cons3_fmap_fold.
Create Rewrite HintDb vmh_nat_add_sub3_sub.
Create Rewrite HintDb vmh_nat_add_sub2_sub.
Create Rewrite HintDb vmh_nat_add_sub1_sub.
Create Rewrite HintDb vmh_list_insert_id.
Create Rewrite HintDb vmh_lookup_total_idx2.
Create Rewrite HintDb vmh_lookup_total_idx1.
Create Rewrite HintDb vmh_lookup_total_idx0.
Create Rewrite HintDb vmh_lookup_total_at_type.
Create Rewrite HintDb vmh_nat_pidx7p.
Create Rewrite HintDb vmh_lookup_total_fmap_lt.
Create Rewrite HintDb vmh_lookup_total_cons_pos.
Create Rewrite HintDb vmh_nat_pidx_sym1.
Create Rewrite HintDb vmh_nat_pidx_sym.
Create Rewrite HintDb vmh_nat_pidx7.
Create Rewrite HintDb vmh_nat_pidx6.
Create Rewrite HintDb vmh_nat_pidx5.
Create Rewrite HintDb vmh_nat_pidx4.
Create Rewrite HintDb vmh_nat_pidx3.
Create Rewrite HintDb vmh_nat_pidx2.
Create Rewrite HintDb vmh_nat_pidx1.
Create Rewrite HintDb vmh_length_lbls_at.
Create Rewrite HintDb vmh_crec_tys_lookup_fv_uninit.
Create Rewrite HintDb vmh_crec_tys_lookup_fun_uninit.
Create Rewrite HintDb vmh_Z_land_odd.
Create Rewrite HintDb vmh_header_val_wosize.
Create Rewrite HintDb vmh_blk_tys_lookup_pre.
Create Rewrite HintDb vmh_blk_tys_lookup_uninit.
Create Rewrite HintDb vmh_length_blk_tys.
Create Rewrite HintDb vmh_long_val_neg.
Create Rewrite HintDb vmh_long_val_pos.
Create Rewrite HintDb vmh_Z2Nat_4.
Create Rewrite HintDb vmh_Z2Nat_3.
Create Rewrite HintDb vmh_Z2Nat_2.
Create Rewrite HintDb vmh_Z2Nat_1.
Create Rewrite HintDb vmh_stack_free_eq.
Create Rewrite HintDb vmh_Z2Nat_inj_add.
Create Rewrite HintDb vmh_nat_add_sub_cancel_l.
Create Rewrite HintDb vmh_Z_add_0_r.
Create Rewrite HintDb vmh_ly_size_ly_with_align.
Create Rewrite HintDb vmh_ly_size_ly_set_size.
Create Rewrite HintDb vmh_ly_align_ly_set_size.
Create Rewrite HintDb vmh_ly_align_ly_offset.
Create Rewrite HintDb vmh_ly_align_ly_with_align.
Create Rewrite HintDb vmh_lookup_insert_gmap.
Create Rewrite HintDb vmh_keep_factor2_twice.
Create Rewrite HintDb vmh_keep_factor2_min_1.
Create Rewrite HintDb vmh_keep_factor2_min_eq.
Create Rewrite HintDb vmh_keep_factor2_is_power_of_two.
Create Rewrite HintDb vmh_bool_to_Z_eq_0_bool_decide.
Create Rewrite HintDb vmh_bool_to_Z_neq_0_bool_decide.
Create Rewrite HintDb vmh_bool_decide_false.
Create Rewrite HintDb vmh_bool_decide_true.
Create Rewrite HintDb vmh_if_bool_decide_eq_branches.
Create Rewrite HintDb vmh_bool_decide_eq_x_x_true.
Create Rewrite HintDb vmh_Z_mul_sub_distr_r_r.
Create Rewrite HintDb vmh_Z_mul_add_distr_r_r.
Create Rewrite HintDb vmh_Nat_mul_sub_distr_r_r.
Create Rewrite HintDb vmh_Z_quot_mul.
Create Rewrite HintDb vmh_Nat_min_id.
Create Rewrite HintDb vmh_Nat_add_assoc.
Create Rewrite HintDb vmh_Nat_succ_pred_pos.
Create Rewrite HintDb vmh_Z2Nat_id.
Create Rewrite HintDb vmh_Z2Nat_inj_sub.
Create Rewrite HintDb vmh_Z2Nat_inj_mul.
Create Rewrite HintDb vmh_Nat2Z_id.
Create Rewrite HintDb vmh_Nat_sub_diag.
Create Rewrite HintDb vmh_Nat_add_0_r.
Create Rewrite HintDb vmh_Nat_sub_0_r.
Create Rewrite HintDb vmh_list_fmap_insert_r.
Create Rewrite HintDb vmh_rev_involutive.
Create Rewrite HintDb vmh_app_nil_r.
Create Rewrite HintDb vmh_cons_middle_r.
Create Rewrite HintDb vmh_app_assoc_r.
Create Rewrite HintDb vmh_drop_replicate.
Create Rewrite HintDb vmh_take_replicate.
Create Rewrite HintDb vmh_tail_replicate.
Create Rewrite HintDb vmh_drop_drop.
Create Rewrite HintDb vmh_list_insert_insert_eq.
Create Rewrite HintDb vmh_list_insert_fold.
Create Rewrite HintDb vmh_fmap_drop_r.
Create Rewrite HintDb vmh_fmap_take_r.
Create Rewrite HintDb vmh_length_take.
Create Rewrite HintDb vmh_length_drop.
Create Rewrite HintDb vmh_length_replicate.
Create Rewrite HintDb vmh_length_rotate.
Create Rewrite HintDb vmh_length_fmap.
Create Rewrite HintDb vmh_length_app.
Create Rewrite HintDb vmh_length_insert.
Create Rewrite HintDb vmh_drop_app_ge.
Create Rewrite HintDb vmh_take_app_le.
Create Rewrite HintDb vmh_take_ge.
Create Rewrite HintDb vmh_drop_0.


(** The hints of [lithium_rewrite] declared by Lithium
    ([lithium/normalize.v]) and RefinedC ([typing/automation/normalize.v]),
    with the same side-condition tactics. *)
#[export] Hint Rewrite @drop_0 using can_solve : vmh_drop_0.
#[export] Hint Rewrite @take_ge using can_solve : vmh_take_ge.
#[export] Hint Rewrite @take_app_le using can_solve : vmh_take_app_le.
#[export] Hint Rewrite @drop_app_ge using can_solve : vmh_drop_app_ge.
#[export] Hint Rewrite @length_insert : vmh_length_insert.
#[export] Hint Rewrite @length_app : vmh_length_app.
#[export] Hint Rewrite @length_fmap : vmh_length_fmap.
#[export] Hint Rewrite @length_rotate : vmh_length_rotate.
#[export] Hint Rewrite @length_replicate : vmh_length_replicate.
#[export] Hint Rewrite @length_drop : vmh_length_drop.
#[export] Hint Rewrite @length_take : vmh_length_take.
#[export] Hint Rewrite <- @fmap_take : vmh_fmap_take_r.
#[export] Hint Rewrite <- @fmap_drop : vmh_fmap_drop_r.
#[export] Hint Rewrite @list_insert_fold : vmh_list_insert_fold.
#[export] Hint Rewrite @list_insert_insert_eq : vmh_list_insert_insert_eq.
#[export] Hint Rewrite @drop_drop : vmh_drop_drop.
#[export] Hint Rewrite @tail_replicate : vmh_tail_replicate.
#[export] Hint Rewrite @take_replicate : vmh_take_replicate.
#[export] Hint Rewrite @drop_replicate : vmh_drop_replicate.
#[export] Hint Rewrite <- @app_assoc : vmh_app_assoc_r.
#[export] Hint Rewrite <- @cons_middle : vmh_cons_middle_r.
#[export] Hint Rewrite @app_nil_r : vmh_app_nil_r.
#[export] Hint Rewrite @rev_involutive : vmh_rev_involutive.
#[export] Hint Rewrite <- @list_fmap_insert : vmh_list_fmap_insert_r.
#[export] Hint Rewrite Nat.sub_0_r : vmh_Nat_sub_0_r.
#[export] Hint Rewrite Nat.add_0_r : vmh_Nat_add_0_r.
#[export] Hint Rewrite Nat.sub_diag : vmh_Nat_sub_diag.
#[export] Hint Rewrite Nat2Z.id : vmh_Nat2Z_id.
#[export] Hint Rewrite Z2Nat.inj_mul using can_solve : vmh_Z2Nat_inj_mul.
#[export] Hint Rewrite Z2Nat.inj_sub using can_solve : vmh_Z2Nat_inj_sub.
#[export] Hint Rewrite Z2Nat.id using can_solve : vmh_Z2Nat_id.
#[export] Hint Rewrite Nat.succ_pred_pos using can_solve : vmh_Nat_succ_pred_pos.
#[export] Hint Rewrite Nat.add_assoc : vmh_Nat_add_assoc.
#[export] Hint Rewrite Nat.min_id : vmh_Nat_min_id.
#[export] Hint Rewrite Z.quot_mul using can_solve : vmh_Z_quot_mul.
#[export] Hint Rewrite <- Nat.mul_sub_distr_r : vmh_Nat_mul_sub_distr_r_r.
#[export] Hint Rewrite <- Z.mul_add_distr_r : vmh_Z_mul_add_distr_r_r.
#[export] Hint Rewrite <- Z.mul_sub_distr_r : vmh_Z_mul_sub_distr_r_r.
#[export] Hint Rewrite @bool_decide_eq_x_x_true : vmh_bool_decide_eq_x_x_true.
#[export] Hint Rewrite @if_bool_decide_eq_branches : vmh_if_bool_decide_eq_branches.
#[export] Hint Rewrite @bool_decide_eq_true_2 using fast_done : vmh_bool_decide_true.
#[export] Hint Rewrite @bool_decide_eq_false_2 using fast_done : vmh_bool_decide_false.
#[export] Hint Rewrite bool_to_Z_neq_0_bool_decide : vmh_bool_to_Z_neq_0_bool_decide.
#[export] Hint Rewrite bool_to_Z_eq_0_bool_decide : vmh_bool_to_Z_eq_0_bool_decide.
#[export] Hint Rewrite keep_factor2_is_power_of_two using can_solve : vmh_keep_factor2_is_power_of_two.
#[export] Hint Rewrite keep_factor2_min_eq using can_solve : vmh_keep_factor2_min_eq.
#[export] Hint Rewrite keep_factor2_min_1 : vmh_keep_factor2_min_1.
#[export] Hint Rewrite keep_factor2_twice : vmh_keep_factor2_twice.
#[export] Hint Rewrite lithium.normalize.lookup_insert_gmap : vmh_lookup_insert_gmap.
#[export] Hint Rewrite ly_align_ly_with_align : vmh_ly_align_ly_with_align.
#[export] Hint Rewrite ly_align_ly_offset : vmh_ly_align_ly_offset.
#[export] Hint Rewrite ly_align_ly_set_size : vmh_ly_align_ly_set_size.
#[export] Hint Rewrite ly_size_ly_set_size : vmh_ly_size_ly_set_size.
#[export] Hint Rewrite ly_size_ly_with_align : vmh_ly_size_ly_with_align.

(** One pass of [autorewrite with lithium_rewrite]: every hint in the
    order in which [autorewrite] applies them (the last declared first; the
    order of the imports of c/src/vm_ext.c's proofs), each one repeated
    while it rewrites; a run of consecutive hints with the same head symbol
    is skipped when that symbol does not occur in the goal. A hint whose
    head symbol does not occur cannot rewrite, so a pass does the same
    rewrites as one of [autorewrite]'s. *)
Ltac vmn_step :=
  try (lazymatch goal with |- context [_ !! _] =>
      autorewrite with vmh_blk_tys_lookup_uninit_drop; autorewrite with vmh_lookup_cons_fmap_fold; autorewrite with vmh_lookup_cons2_fmap_fold; autorewrite with vmh_lookup_cons3_fmap_fold end);
  try (lazymatch goal with |- context [(_ - _)%nat] =>
      autorewrite with vmh_nat_add_sub3_sub; autorewrite with vmh_nat_add_sub2_sub; autorewrite with vmh_nat_add_sub1_sub end);
  try (lazymatch goal with |- context [<[_:=_]> _] =>
      autorewrite with vmh_list_insert_id end);
  try (lazymatch goal with |- context [_ !!! _] =>
      autorewrite with vmh_lookup_total_idx2; autorewrite with vmh_lookup_total_idx1; autorewrite with vmh_lookup_total_idx0; autorewrite with vmh_lookup_total_at_type end);
  try (lazymatch goal with |- context [(_ - _)%nat] =>
      autorewrite with vmh_nat_pidx7p end);
  try (lazymatch goal with |- context [_ !!! _] =>
      autorewrite with vmh_lookup_total_fmap_lt; autorewrite with vmh_lookup_total_cons_pos end);
  try (lazymatch goal with |- context [(_ - _)%nat] =>
      autorewrite with vmh_nat_pidx_sym1; autorewrite with vmh_nat_pidx_sym; autorewrite with vmh_nat_pidx7; autorewrite with vmh_nat_pidx6; autorewrite with vmh_nat_pidx5; autorewrite with vmh_nat_pidx4; autorewrite with vmh_nat_pidx3; autorewrite with vmh_nat_pidx2; autorewrite with vmh_nat_pidx1 end);
  try (lazymatch goal with |- context [length _] =>
      autorewrite with vmh_length_lbls_at end);
  try (lazymatch goal with |- context [_ !! _] =>
      autorewrite with vmh_crec_tys_lookup_fv_uninit; autorewrite with vmh_crec_tys_lookup_fun_uninit end);
  try (lazymatch goal with |- context [Z.land _ _] =>
      autorewrite with vmh_Z_land_odd end);
  try (lazymatch goal with |- context [Z.shiftr _ _] =>
      autorewrite with vmh_header_val_wosize end);
  try (lazymatch goal with |- context [_ !! _] =>
      autorewrite with vmh_blk_tys_lookup_pre; autorewrite with vmh_blk_tys_lookup_uninit end);
  try (lazymatch goal with |- context [length _] =>
      autorewrite with vmh_length_blk_tys end);
  try (lazymatch goal with |- context [Z.lnot _] =>
      autorewrite with vmh_long_val_neg end);
  try (lazymatch goal with |- context [Z.shiftr _ _] =>
      autorewrite with vmh_long_val_pos end);
  try (lazymatch goal with |- context [Z.to_nat _] =>
      autorewrite with vmh_Z2Nat_4; autorewrite with vmh_Z2Nat_3; autorewrite with vmh_Z2Nat_2; autorewrite with vmh_Z2Nat_1 end);
  try (lazymatch goal with |- context [stack_free _ _] =>
      autorewrite with vmh_stack_free_eq end);
  try (lazymatch goal with |- context [Z.to_nat _] =>
      autorewrite with vmh_Z2Nat_inj_add end);
  try (lazymatch goal with |- context [(_ - _)%nat] =>
      autorewrite with vmh_nat_add_sub_cancel_l end);
  try (lazymatch goal with |- context [(_ + _)%Z] =>
      autorewrite with vmh_Z_add_0_r end);
  try (lazymatch goal with |- context [ly_size _] =>
      autorewrite with vmh_ly_size_ly_with_align; autorewrite with vmh_ly_size_ly_set_size end);
  try (lazymatch goal with |- context [ly_align _] =>
      autorewrite with vmh_ly_align_ly_set_size; autorewrite with vmh_ly_align_ly_offset; autorewrite with vmh_ly_align_ly_with_align end);
  try (lazymatch goal with |- context [_ !! _] =>
      autorewrite with vmh_lookup_insert_gmap end);
  try (lazymatch goal with |- context [keep_factor2 _ _] =>
      autorewrite with vmh_keep_factor2_twice end);
  try (lazymatch goal with |- context [Nat.min _ _] =>
      autorewrite with vmh_keep_factor2_min_1; autorewrite with vmh_keep_factor2_min_eq end);
  try (lazymatch goal with |- context [keep_factor2 _ _] =>
      autorewrite with vmh_keep_factor2_is_power_of_two end);
  try (lazymatch goal with |- context [bool_decide _] =>
      autorewrite with vmh_bool_to_Z_eq_0_bool_decide; autorewrite with vmh_bool_to_Z_neq_0_bool_decide; autorewrite with vmh_bool_decide_false; autorewrite with vmh_bool_decide_true; autorewrite with vmh_if_bool_decide_eq_branches; autorewrite with vmh_bool_decide_eq_x_x_true end);
  try (lazymatch goal with |- context [(_ - _)%Z] =>
      autorewrite with vmh_Z_mul_sub_distr_r_r end);
  try (lazymatch goal with |- context [(_ + _)%Z] =>
      autorewrite with vmh_Z_mul_add_distr_r_r end);
  try (lazymatch goal with |- context [(_ - _)%nat] =>
      autorewrite with vmh_Nat_mul_sub_distr_r_r end);
  try (lazymatch goal with |- context [Z.quot _ _] =>
      autorewrite with vmh_Z_quot_mul end);
  try (lazymatch goal with |- context [Nat.min _ _] =>
      autorewrite with vmh_Nat_min_id end);
  try (lazymatch goal with |- context [(_ + _)%nat] =>
      autorewrite with vmh_Nat_add_assoc end);
  try (lazymatch goal with |- context [S (Nat.pred _)] =>
      autorewrite with vmh_Nat_succ_pred_pos end);
  try (lazymatch goal with |- context [Z.of_nat (Z.to_nat _)] =>
      autorewrite with vmh_Z2Nat_id end);
  try (lazymatch goal with |- context [Z.to_nat _] =>
      autorewrite with vmh_Z2Nat_inj_sub; autorewrite with vmh_Z2Nat_inj_mul; autorewrite with vmh_Nat2Z_id end);
  try (lazymatch goal with |- context [(_ - _)%nat] =>
      autorewrite with vmh_Nat_sub_diag end);
  try (lazymatch goal with |- context [(_ + _)%nat] =>
      autorewrite with vmh_Nat_add_0_r end);
  try (lazymatch goal with |- context [(_ - _)%nat] =>
      autorewrite with vmh_Nat_sub_0_r end);
  try (lazymatch goal with |- context [<[_:=_]> _] =>
      autorewrite with vmh_list_fmap_insert_r end);
  try (lazymatch goal with |- context [rev _] =>
      autorewrite with vmh_rev_involutive end);
  try (lazymatch goal with |- context [_ ++ _] =>
      autorewrite with vmh_app_nil_r; autorewrite with vmh_cons_middle_r; autorewrite with vmh_app_assoc_r end);
  try (lazymatch goal with |- context [drop _ _] =>
      autorewrite with vmh_drop_replicate end);
  try (lazymatch goal with |- context [take _ _] =>
      autorewrite with vmh_take_replicate end);
  try (lazymatch goal with |- context [tail _] =>
      autorewrite with vmh_tail_replicate end);
  try (lazymatch goal with |- context [drop _ _] =>
      autorewrite with vmh_drop_drop end);
  try (lazymatch goal with |- context [<[_:=_]> _] =>
      autorewrite with vmh_list_insert_insert_eq end);
  try (lazymatch goal with |- context [list_insert _ _ _] =>
      autorewrite with vmh_list_insert_fold end);
  try (lazymatch goal with |- context [drop _ _] =>
      autorewrite with vmh_fmap_drop_r end);
  try (lazymatch goal with |- context [take _ _] =>
      autorewrite with vmh_fmap_take_r end);
  try (lazymatch goal with |- context [length _] =>
      autorewrite with vmh_length_take; autorewrite with vmh_length_drop; autorewrite with vmh_length_replicate; autorewrite with vmh_length_rotate; autorewrite with vmh_length_fmap; autorewrite with vmh_length_app; autorewrite with vmh_length_insert end);
  try (lazymatch goal with |- context [drop _ _] =>
      autorewrite with vmh_drop_app_ge end);
  try (lazymatch goal with |- context [take _ _] =>
      autorewrite with vmh_take_app_le; autorewrite with vmh_take_ge end);
  try (lazymatch goal with |- context [drop _ _] =>
      autorewrite with vmh_drop_0 end).

Ltac lithium.hooks.normalize_hook ::= repeat (progress vmn_step); exact eq_refl.
