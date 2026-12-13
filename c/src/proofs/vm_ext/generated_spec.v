From refinedc.typing Require Import typing.
From vmc.c.src.vm_ext Require Import generated_code.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
From VMC.Repr Require Import ModelSlice.
From VMC.Repr Require Import StatePtr.
From VMC.Repr Require Import ModelClosure.
From VMC.Repr Require Import ModelExt.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_ext.c]. *)
Section spec.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Definition of type [vm_state]. *)
  Definition vm_state_rec : (vmlay * Z * (list word) * word * word * Z → type) → (vmlay * Z * (list word) * word * word * Z → type) := (λ self patt__,
    let L := patt__.1.1.1.1.1 in
    let pc0 := patt__.1.1.1.1.2 in
    let stk := patt__.1.1.1.2 in
    let a := patt__.1.1.2 in
    let e := patt__.1.2 in
    let x := patt__.2 in
    constrained (struct struct_vm_state [@{type}
      (a @ (vmword (L))) ;
      (e @ (vmword (L))) ;
      (x @ (int (i64))) ;
      (&own (array_ptr (code_ly) (vl_code L) (pc0) (length (vl_prog L)))) ;
      (&own (stkptr (L) (stk)))
    ]) (
      ⌜code_wf L⌝
    )
  )%I.
  Global Typeclasses Opaque vm_state_rec.

  Global Instance vm_state_rec_le : TypeMono vm_state_rec.
  Proof. solve_type_proper. Qed.

  Definition vm_state : rtype (vmlay * Z * (list word) * word * word * Z) := {|
    rty r__ := vm_state_rec (type_fixpoint vm_state_rec) r__
  |}.

  Lemma vm_state_unfold (patt__ : vmlay * Z * (list word) * word * word * Z):
    (patt__ @ vm_state)%I ≡@{type} (
      let L := patt__.1.1.1.1.1 in
      let pc0 := patt__.1.1.1.1.2 in
      let stk := patt__.1.1.1.2 in
      let a := patt__.1.1.2 in
      let e := patt__.1.2 in
      let x := patt__.2 in
      constrained (struct struct_vm_state [@{type}
        (a @ (vmword (L))) ;
        (e @ (vmword (L))) ;
        (x @ (int (i64))) ;
        (&own (array_ptr (code_ly) (vl_code L) (pc0) (length (vl_prog L)))) ;
        (&own (stkptr (L) (stk)))
      ]) (
        ⌜code_wf L⌝
      )
    )%I.
  Proof. apply: (type_fixpoint_unfold2 vm_state_rec). Qed.

  Definition vm_state_simplify_hyp_place_inst_generated patt__ :=
    [instance simplify_hyp_place_eq _ _ (vm_state_unfold patt__) with 100%N].
  Global Existing Instance vm_state_simplify_hyp_place_inst_generated.
  Definition vm_state_simplify_goal_place_inst_generated patt__ :=
    [instance simplify_goal_place_eq _ _ (vm_state_unfold patt__) with 100%N].
  Global Existing Instance vm_state_simplify_goal_place_inst_generated.

  Definition vm_state_simplify_hyp_val_inst_generated patt__ :=
    [instance simplify_hyp_val_eq _ _ (vm_state_unfold patt__) with 100%N].
  Global Existing Instance vm_state_simplify_hyp_val_inst_generated.
  Definition vm_state_simplify_goal_val_inst_generated patt__ :=
    [instance simplify_goal_val_eq _ _ (vm_state_unfold patt__) with 100%N].
  Global Existing Instance vm_state_simplify_goal_val_inst_generated.

  (* Specifications for function [__builtin_ffsll]. *)
  Definition type_of___builtin_ffsll  :=
    fn(∀ x : Z; (x @ (int (u64))); True)
      → ∃ () : (), (((Z_least_significant_one x + 1)%Z) @ (int (i32))); True.

  (* Specifications for function [rocq_alloc_small]. *)
  Definition type_of_rocq_alloc_small  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n, t) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (n @ (int (u64))), (t @ (int (u32))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 < n ≤ Max_young_wosize⌝ ∗ ⌜0 ≤ t < 256⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), ((WPtr b) @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))).

  (* Specifications for function [caml_alloc_shr]. *)
  Definition type_of_caml_alloc_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n, t) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (n @ (int (u64))), (t @ (int (u32))); (vm_state_ptr p) ∗ (p ◁ₗ (((L, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 < n⌝ ∗ ⌜0 ≤ t < 256⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), ((WPtr b) @ (vmword (vmlay_set_addr L A))); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))).

  (* Specifications for function [caml_initialize]. *)
  Definition type_of_caml_initialize  :=
    fn(∀ (L, l, w) : vmlay * loc * word; (l @ (&own (uninit (value_ly)))), (w @ (vmword (L))); True)
      → ∃ () : (), (void); (l ◁ₗ (w @ (vmword (L)))).

  (* Specifications for function [rocq_check_stack]. *)
  Definition type_of_rocq_check_stack  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ (L2, h2) : vmlay * (gmap blk block), (void); (p ◁ₗ (((L2, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk) h h2⌝ ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝.

  (* Specifications for function [step_CONST0]. *)
  Definition type_of_step_CONST0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, WInt 0, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk (WInt 0) e x h)) ∗ ⌜handler_x (vl_prog L) CONST0 (St pc0 stk a e x h) (St pc0 stk (WInt 0) e x h)⌝.

  (* Specifications for function [step_CONST1]. *)
  Definition type_of_step_CONST1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, WInt 1, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk (WInt 1) e x h)) ∗ ⌜handler_x (vl_prog L) CONST1 (St pc0 stk a e x h) (St pc0 stk (WInt 1) e x h)⌝.

  (* Specifications for function [step_CONST2]. *)
  Definition type_of_step_CONST2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, WInt 2, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk (WInt 2) e x h)) ∗ ⌜handler_x (vl_prog L) CONST2 (St pc0 stk a e x h) (St pc0 stk (WInt 2) e x h)⌝.

  (* Specifications for function [step_CONST3]. *)
  Definition type_of_step_CONST3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, WInt 3, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk (WInt 3) e x h)) ∗ ⌜handler_x (vl_prog L) CONST3 (St pc0 stk a e x h) (St pc0 stk (WInt 3) e x h)⌝.

  (* Specifications for function [step_PUSHCONST0]. *)
  Definition type_of_step_PUSHCONST0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, a :: stk, WInt 0, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) (WInt 0) e x h)) ∗ ⌜handler_x (vl_prog L) PUSHCONST0 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 0) e x h)⌝.

  (* Specifications for function [step_PUSHCONST1]. *)
  Definition type_of_step_PUSHCONST1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, a :: stk, WInt 1, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) (WInt 1) e x h)) ∗ ⌜handler_x (vl_prog L) PUSHCONST1 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 1) e x h)⌝.

  (* Specifications for function [step_PUSHCONST2]. *)
  Definition type_of_step_PUSHCONST2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, a :: stk, WInt 2, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) (WInt 2) e x h)) ∗ ⌜handler_x (vl_prog L) PUSHCONST2 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 2) e x h)⌝.

  (* Specifications for function [step_PUSHCONST3]. *)
  Definition type_of_step_PUSHCONST3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, a :: stk, WInt 3, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) (WInt 3) e x h)) ∗ ⌜handler_x (vl_prog L) PUSHCONST3 (St pc0 stk a e x h) (St pc0 (a :: stk) (WInt 3) e x h)⌝.

  (* Specifications for function [step_CONSTINT]. *)
  Definition type_of_step_CONSTINT  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n⌝)
      → ∃ n : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, stk, WInt n, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (stk) (WInt n) e x h)) ∗ ⌜handler_x (vl_prog L) CONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (stk) (WInt n) e x h)⌝.

  (* Specifications for function [step_PUSHCONSTINT]. *)
  Definition type_of_step_PUSHCONSTINT  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ n : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, a :: stk, WInt n, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) (WInt n) e x h)) ∗ ⌜handler_x (vl_prog L) PUSHCONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) (WInt n) e x h)⌝.

  (* Specifications for function [step_ENVACC0]. *)
  Definition type_of_step_ENVACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (2 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜handler_x (vl_prog L) ENVACC0 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC0]. *)
  Definition type_of_step_PUSHENVACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (2 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHENVACC0 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC1]. *)
  Definition type_of_step_ENVACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜handler_x (vl_prog L) ENVACC1 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC1]. *)
  Definition type_of_step_PUSHENVACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHENVACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC2]. *)
  Definition type_of_step_ENVACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (4 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜handler_x (vl_prog L) ENVACC2 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC2]. *)
  Definition type_of_step_PUSHENVACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (4 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHENVACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC3]. *)
  Definition type_of_step_ENVACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (5 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜handler_x (vl_prog L) ENVACC3 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC3]. *)
  Definition type_of_step_PUSHENVACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (5 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHENVACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC]. *)
  Definition type_of_step_ENVACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  e = WPtr be ∧ h !! be = Some bl ∧ (Z.to_nat (2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (stk) w e x h)) ∗ ⌜handler_x (vl_prog L) ENVACC (St pc0 stk a e x h) (St (pc0 + 1) (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC]. *)
  Definition type_of_step_PUSHENVACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  e = WPtr be ∧ h !! be = Some bl ∧ (Z.to_nat (2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHENVACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_GETFIELD0]. *)
  Definition type_of_step_GETFIELD0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ (0 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler_x (vl_prog L) GETFIELD0 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_GETFIELD1]. *)
  Definition type_of_step_GETFIELD1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ (1 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler_x (vl_prog L) GETFIELD1 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_GETFIELD]. *)
  Definition type_of_step_GETFIELD  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜handler_x (vl_prog L) GETFIELD (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_POP]. *)
  Definition type_of_step_POP  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat⌝)
      → ∃ n : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, drop (Z.to_nat n) stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (drop (Z.to_nat n) stk) a e x h)) ∗ ⌜handler_x (vl_prog L) POP (St pc0 stk a e x h) (St (pc0 + 1) (drop (Z.to_nat n) stk) a e x h)⌝.

  (* Specifications for function [step_PUSHACC1]. *)
  Definition type_of_step_PUSHACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC2]. *)
  Definition type_of_step_PUSHACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(2 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC3]. *)
  Definition type_of_step_PUSHACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC4]. *)
  Definition type_of_step_PUSHACC4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(4 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC4 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC5]. *)
  Definition type_of_step_PUSHACC5  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(5 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC5 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC6]. *)
  Definition type_of_step_PUSHACC6  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(6 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC6 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC7]. *)
  Definition type_of_step_PUSHACC7  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(7 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC7 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC]. *)
  Definition type_of_step_PUSHACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 1 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSH_RETADDR]. *)
  Definition type_of_step_PUSH_RETADDR  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ ofs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some ofs ∧                  0 ≤ pc0 + ofs ≤ length (vl_prog L) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ ofs : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some ofs⌝ ∗ (p ◁ₗ (((L, pc0 + 1, WRet (pc0 + ofs) :: e :: WInt x :: stk, a, e, 0)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)) ∗ ⌜handler_x (vl_prog L) PUSH_RETADDR (St pc0 stk a e x h) (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)⌝.

  (* Specifications for function [step_APPTERM1]. *)
  Definition type_of_step_APPTERM1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 rest b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧                  stk = w1 :: rest ∧ (1 ≤ Z.to_nat slot ≤ length stk)%nat ∧                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 1 stk ++ drop (Z.to_nat slot) stk, a, a, x + 0)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 1 stk ++ drop (Z.to_nat slot) stk) a a (x + 0) h)) ∗ ⌜handler_x (vl_prog L) APPTERM1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ drop (Z.to_nat slot) stk) a a (x + 0) h)⌝.

  (* Specifications for function [step_APPTERM2]. *)
  Definition type_of_step_APPTERM2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 w2 rest b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧                  stk = w1 :: w2 :: rest ∧ (2 ≤ Z.to_nat slot ≤ length stk)%nat ∧                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 2 stk ++ drop (Z.to_nat slot) stk, a, a, x + 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 2 stk ++ drop (Z.to_nat slot) stk) a a (x + 1) h)) ∗ ⌜handler_x (vl_prog L) APPTERM2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ drop (Z.to_nat slot) stk) a a (x + 1) h)⌝.

  (* Specifications for function [step_APPTERM3]. *)
  Definition type_of_step_APPTERM3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 w2 w3 rest b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧                  stk = w1 :: w2 :: w3 :: rest ∧ (3 ≤ Z.to_nat slot ≤ length stk)%nat ∧                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 3 stk ++ drop (Z.to_nat slot) stk, a, a, x + 2)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 3 stk ++ drop (Z.to_nat slot) stk) a a (x + 2) h)) ∗ ⌜handler_x (vl_prog L) APPTERM3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ drop (Z.to_nat slot) stk) a a (x + 2) h)⌝.

  (* Specifications for function [step_PUSHACCMANY]. *)
  Definition type_of_step_PUSHACCMANY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ first size, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some first ∧                  vl_prog L !! Z.to_nat (pc0 + 1) = Some size ∧ 1 ≤ size ≤ first + 1 ∧                  (Z.to_nat first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31⌝ ∗ ⌜(length (take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 2, take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 2) (take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk) w e x h)) ∗ ⌜handler_x (vl_prog L) PUSHACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (take (Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) - 1) (drop (Z.to_nat (vl_prog L !!! Z.to_nat pc0 + 1 - vl_prog L !!! Z.to_nat (pc0 + 1))) stk) ++ a :: stk) w e x h)⌝.

  (* Specifications for function [step_APPTERM]. *)
  Definition type_of_step_APPTERM  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ nargs slot b tg c fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nargs ∧                  vl_prog L !! Z.to_nat (pc0 + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (Z.to_nat slot ≤ length stk)%nat ∧                  a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (nargs, slot, pc2) : Z * Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some nargs⌝ ∗ ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk, a, a, x + nargs - 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) a a (x + nargs - 1) h)) ∗ ⌜handler_x (vl_prog L) APPTERM (St pc0 stk a e x h) (St pc2 (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) a a (x + nargs - 1) h)⌝.

  (* Specifications for function [step_RESTART]. *)
  Definition type_of_step_RESTART  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(length (drop 3 (env_fields h e) ++ stk) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ (e2, x2) : word * Z, (void); (p ◁ₗ (((L, pc0, drop 3 (env_fields h e) ++ stk, a, e2, x2)) @ (vm_state))) ∗ (vm_mem L (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)) ∗ ⌜handler_x (vl_prog L) RESTART (St pc0 stk a e x h) (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)⌝.

  (* Specifications for function [step_PUSHFIELDS]. *)
  Definition type_of_step_PUSHFIELDS  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n ≤ length bl.(blk_fields))%nat⌝ ∗ ⌜(length (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0 + 1, take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) a e x h)) ∗ ⌜handler_x (vl_prog L) PUSHFIELDS (St pc0 stk a e x h) (St (pc0 + 1) (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) a e x h)⌝.
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
