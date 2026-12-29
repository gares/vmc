From refinedc.typing Require Import typing.
From vmc.c.src.vm_cofix Require Import generated_code.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
From VMC.Repr Require Import ModelSlice.
From VMC.Repr Require Import StatePtr.
From VMC.Repr Require Import ModelClosure.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelInst.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import ModelParray.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_cofix.c]. *)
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
      ((ir_gdata (vl_gdp L)) @ (vmword (L))) ;
      ((ir_atoms (vl_gdp L)) @ (vmword (L))) ;
      (x @ (int (i64))) ;
      (&own (array_ptr (code_ly) (vl_code L) (pc0) (length (vl_prog L)))) ;
      (&own (stkptr (L) (stk)))
    ]) (
      ⌜code_wf L⌝ ∗
      ⌜vm_aligned L⌝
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
        ((ir_gdata (vl_gdp L)) @ (vmword (L))) ;
        ((ir_atoms (vl_gdp L)) @ (vmword (L))) ;
        (x @ (int (i64))) ;
        (&own (array_ptr (code_ly) (vl_code L) (pc0) (length (vl_prog L)))) ;
        (&own (stkptr (L) (stk)))
      ]) (
        ⌜code_wf L⌝ ∗
        ⌜vm_aligned L⌝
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
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), ((WPtr b) @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (truncn n))).

  (* Specifications for function [rocq_subst_instance_vm]. *)
  Definition type_of_rocq_subst_instance_vm  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, wu) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (wu @ (vmword (L))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ qi li qu lu lr, inst_words h a = Some (qi, li) ∧ inst_words h wu = Some (qu, lu) ∧                  wsubst_levels h li lu = Some lr⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, h1, w, h2) : (gmap blk loc) * (gmap blk block) * word * (gmap blk block), (w @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜subst_result h h1 a wu w h2⌝.

  (* Specifications for function [rocq_caml_call1_vm]. *)
  Definition type_of_rocq_caml_call1_vm  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, wf) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (wf @ (vmword (L))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 1%nat ∧ arr_words_ok h op [a]⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, h1, w, h2) : (gmap blk loc) * (gmap blk block) * word * (gmap blk block), (w @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 1%nat ∧ arr_call_result op h1 [a] w h2⌝.

  (* Specifications for function [rocq_caml_call2_vm]. *)
  Definition type_of_rocq_caml_call2_vm  :=
    fn(∀ (L, pc0, y, rest, a, e, x, h, p, wf) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, y :: rest, a, e, x)) @ (vm_state)))), (wf @ (vmword (L))), (y @ (vmword (L))); (vm_mem L (St pc0 (y :: rest) a e x h)) ∗ ⌜∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y]⌝ ∗ ⌜(1 ≤ stack_free L (y :: rest))%nat⌝)
      → ∃ (A, h1, w, h2) : (gmap blk loc) * (gmap blk block) * word * (gmap blk block), (w @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, y :: rest, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (y :: rest) a e x h2)) ∗ ⌜collect (a :: e :: (y :: rest) ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_call_result op h1 [a; y] w h2⌝.

  (* Specifications for function [rocq_caml_call3_vm]. *)
  Definition type_of_rocq_caml_call3_vm  :=
    fn(∀ (L, pc0, y, z, rest, a, e, x, h, p, wf) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, y :: z :: rest, a, e, x)) @ (vm_state)))), (wf @ (vmword (L))), (y @ (vmword (L))), (z @ (vmword (L))); (vm_mem L (St pc0 (y :: z :: rest) a e x h)) ∗ ⌜∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_words_ok h op [a; y; z]⌝ ∗ ⌜(1 ≤ stack_free L (y :: z :: rest))%nat⌝)
      → ∃ (A, h1, w, h2) : (gmap blk loc) * (gmap blk block) * word * (gmap blk block), (w @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, y :: z :: rest, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (y :: z :: rest) a e x h2)) ∗ ⌜collect (a :: e :: (y :: z :: rest) ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_call_result op h1 [a; y; z] w h2⌝.

  (* Specifications for function [caml_alloc_shr]. *)
  Definition type_of_caml_alloc_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n, t) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (n @ (int (u64))), (t @ (int (u32))); (vm_state_ptr p) ∗ (p ◁ₗ (((L, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 < n⌝ ∗ ⌜0 ≤ t < 256⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), ((WPtr b) @ (vmword (vmlay_set_addr L A))); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (truncn n))).

  (* Specifications for function [caml_initialize]. *)
  Definition type_of_caml_initialize  :=
    fn(∀ (L, l, w) : vmlay * loc * word; (l @ (&own (uninit (value_ly)))), (w @ (vmword (L))); True)
      → ∃ () : (), (void); (l ◁ₗ (w @ (vmword (L)))).

  (* Specifications for function [caml_modify]. *)
  Definition type_of_caml_modify  :=
    fn(∀ (L, l, w) : vmlay * loc * word; (l @ (&own (uninit (value_ly)))), (w @ (vmword (L))); True)
      → ∃ () : (), (void); (l ◁ₗ (w @ (vmword (L)))).

  (* Specifications for function [rocq_check_stack]. *)
  Definition type_of_rocq_check_stack  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ (L2, h2) : vmlay * (gmap blk block), (void); (p ◁ₗ (((L2, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk + 256 ≤ vl_cap L2)%nat⌝.

  (* Specifications for function [rocq_ensure_stack]. *)
  Definition type_of_rocq_ensure_stack  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 ≤ n⌝)
      → ∃ L2 : vmlay, (void); (p ◁ₗ (((L2, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 stk a e x h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk + truncn n + 256 ≤ vl_cap L2)%nat⌝.

  (* Specifications for function [rocq_is_accu]. *)
  Definition type_of_rocq_is_accu  :=
    fn(∀ (L, h, w) : vmlay * (gmap blk block) * word; (w @ (vmword (L))); (heap_own L h) ∗ ⌜grabrec_arg h w⌝)
      → ∃ () : (), ((bool_decide (is_accu_word h w = Some true)) @ (boolean (i32))); (heap_own L h).

  (* Specifications for function [rocq_pop_frame]. *)
  Definition type_of_rocq_pop_frame  :=
    fn(∀ (L, pc0, stk, a, e, x, p) : vmlay * Z * (list word) * word * word * Z * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)) ∗ (vl_stk L ◁ₗ array value_ly (stack_tys L stk)) ∗ ⌜(length stk ≤ vl_cap L)%nat⌝ ∗ ⌜∃ c e' x' rest, stk = WRet c :: e' :: WInt x' :: rest⌝)
      → ∃ (pc2, e2, x2) : Z * word * Z, (void); (p ◁ₗ (((L, pc2, drop 3 stk, a, e2, x2)) @ (vm_state))) ∗ (vl_code L ◁ₗ array code_ly (vl_prog L `at_type` int i32)) ∗ (vl_stk L ◁ₗ array value_ly (stack_tys L (drop 3 stk))) ∗ ⌜stk = WRet pc2 :: e2 :: WInt x2 :: drop 3 stk⌝.

  (* Specifications for function [step_OFFSETCLOSURE0]. *)
  Definition type_of_step_OFFSETCLOSURE0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, e, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk e e x h)) ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE0 (St pc0 stk a e x h) (St pc0 stk e e x h)⌝.

  (* Specifications for function [step_PUSHOFFSETCLOSURE0]. *)
  Definition type_of_step_PUSHOFFSETCLOSURE0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, a :: stk, e, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) e e x h)) ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE0 (St pc0 stk a e x h) (St pc0 (a :: stk) e e x h)⌝.

  (* Specifications for function [step_OFFSETCLOSURE1]. *)
  Definition type_of_step_OFFSETCLOSURE1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k - 3 ∧ k < Z.of_nat (length bl.(blk_fields))⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE1 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_PUSHOFFSETCLOSURE1]. *)
  Definition type_of_step_PUSHOFFSETCLOSURE1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k - 3 ∧ k < Z.of_nat (length bl.(blk_fields))⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_OFFSETCLOSURE]. *)
  Definition type_of_step_OFFSETCLOSURE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, vl_operand L pc0 = Some n ∧ - 2 ^ 31 < 3 * n < 2 ^ 31 ∧                  e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k < Z.of_nat (length bl.(blk_fields)) ∧                  0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields))⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3 * n)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_PUSHOFFSETCLOSURE]. *)
  Definition type_of_step_PUSHOFFSETCLOSURE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, vl_operand L pc0 = Some n ∧ - 2 ^ 31 < 3 * n < 2 ^ 31 ∧                  e = ptr_word be k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ 0 ≤ k < Z.of_nat (length bl.(blk_fields)) ∧                  0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields))⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3 * n)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [rocq_grabrec_partial]. *)
  Definition type_of_rocq_grabrec_partial  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ x ≤ tagged_max⌝ ∗ ⌜3 ≤ pc0 ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ c e' x' rest, drop (truncn (1 + x)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2, pc2, e2, x2) : (gmap blk loc) * blk * (gmap blk block) * Z * word * Z, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (truncn (1 + x) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (1 + x) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (WCode (pc0 - 3) :: WInt 2 :: e :: take (truncn (1 + x)) stk)]> h2))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜drop (truncn (1 + x)) stk = WRet pc2 :: e2 :: WInt x2 :: drop (truncn (1 + x) + 3) stk⌝.

  (* Specifications for function [rocq_grabrec_closure]. *)
  Definition type_of_rocq_grabrec_closure  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((Z.of_nat n) @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜Z.of_nat n + 3 < 2 ^ 31⌝ ∗ ⌜(n ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop n stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop n stk) (WPtr b) e x                  (<[b := Block Closure_tag (WCode pc0 :: WInt 2 :: e :: take n stk)]> h2))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_grabrec_atom]. *)
  Definition type_of_rocq_grabrec_atom  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ w1 stk', stk = w1 :: stk'⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop 1 stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop 1 stk) (WPtr b) e x                  (<[b := Block Atom_fix_tag (take 1 stk ++ [a])]> h2))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_grabrec_accu]. *)
  Definition type_of_rocq_grabrec_accu  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, sz, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜3 ≤ sz⌝ ∗ ⌜(truncn (sz - 3) ≤ length stk)%nat⌝ ∗ ⌜∃ c e' x' rest, drop (truncn (sz - 3)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (A, b, h2, pc2, e2, x2) : (gmap blk loc) * blk * (gmap blk block) * Z * word * Z, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (truncn (sz - 3) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (sz - 3) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (WCode acc :: WInt 2 :: a :: take (truncn (sz - 3)) stk)]> h2))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜drop (truncn (sz - 3)) stk = WRet pc2 :: e2 :: WInt x2 :: drop (truncn (sz - 3) + 3) stk⌝.

  (* Specifications for function [rocq_grabrec_env]. *)
  Definition type_of_rocq_grabrec_env  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜pc0 + 1 ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ be k bl info, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧                  bl.(blk_fields) !! truncn (k + 1) = Some (WInt info) ∧ - 2 ^ 31 + 2 ≤ info < 2 ^ 31 ∧                  0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields))⌝)
      → ∃ e2 : word, (void); (p ◁ₗ (((L, pc0 + 1, stk, a, e2, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk a e2 x h)) ∗ ⌜∃ be k bl info, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧                  bl.(blk_fields) !! truncn (k + 1) = Some (WInt info) ∧ - 2 ^ 31 + 2 ≤ info < 2 ^ 31 ∧                  0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields)) ∧ e2 = ptr_word be (k + info - 2)⌝.

  (* Specifications for function [rocq_grabrec_accumulator]. *)
  Definition type_of_rocq_grabrec_accumulator  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, rp, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (rp @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜1 ≤ pc0⌝ ∗ ⌜vl_operand L (pc0 - 1) = Some rp⌝ ∗ ⌜0 ≤ rp ≤ x⌝ ∗ ⌜rp + 3 < 2 ^ 31⌝ ∗ ⌜0 ≤ x ≤ tagged_max⌝ ∗ ⌜∃ w, stk !! truncn rp = Some w ∧ is_accu_word h w = Some true⌝ ∗ ⌜∃ c e' x' stk3, drop (truncn (x + 1)) stk = WRet c :: e' :: WInt x' :: stk3⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1, rtc (gc_step_full (vl_gdp L)) (St (pc0 - 1) stk a e x h) (St (pc0 - 1) stk a e x h1) ∧                  handler_y (vl_prog L) acc (vl_gdp L) GRABREC (St (pc0 - 1) stk a e x h1) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_GRABREC]. *)
  Definition type_of_step_GRABREC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ rp, 2 ≤ pc0 ∧ pc0 + 2 ≤ Z.of_nat (length (vl_prog L)) ∧ vl_operand L pc0 = Some rp ∧                  rp + 3 < 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max ∧ grabrec_pre h stk e x rp⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧                  handler_y (vl_prog L) acc (vl_gdp L) GRABREC (St pc0 stk a e x h1) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [rocq_closurerec_types]. *)
  Definition type_of_rocq_closurerec_types  :=
    fn(∀ (L, pc0, stk, a, e, x, h, ps, nf) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (ps @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr ps) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, bt, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr ps) ∗ (ps ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr bt, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bt) e x                  (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (truncn nf))]> h2))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! bt = None⌝.

  (* Specifications for function [rocq_closurerec_alloc]. *)
  Definition type_of_rocq_closurerec_alloc  :=
    fn(∀ (L, pc0, w, stk, a, e, x, h, ps, nf, nv) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (ps @ (&own (((L, pc0, w :: stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))); (vm_mem L (St pc0 (w :: stk) a e x h)) ∗ (vm_state_ptr ps) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(2 ≤ stack_free L (w :: stk))%nat⌝)
      → ∃ (A, bc, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr ps) ∗ (ps ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ ⌜collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! bc = None⌝ ∗ ⌜bc ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly                  (crec_tys (vmlay_set_addr L A) (lbls_at (vl_prog L) pc0 (truncn nf)) 0 stk 0 (truncn nv) w)).

  (* Specifications for function [rocq_closurerec_funs]. *)
  Definition type_of_rocq_closurerec_funs  :=
    fn(∀ (L, A, bc, h2, pc0, w, stk, e, x, ps, nf, nv, o) : vmlay * (gmap blk loc) * blk * (gmap blk block) * Z * word * (list word) * word * Z * loc * Z * Z * Z; (ps @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ o) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (o) (truncn (nf * 3 + nv))))); (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                   (lbls_at (vl_prog L) pc0 (truncn nf)) 0 stk 0 (truncn nv) w)) ∗ ⌜o = 0⌝ ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag))
      → ∃ () : (), ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * nf - 1)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * nf - 1) (truncn (nf * 3 + nv))))); (ps ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                  (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk 0 (truncn nv) w)).

  (* Specifications for function [rocq_closurerec_fvs]. *)
  Definition type_of_rocq_closurerec_fvs  :=
    fn(∀ (L, A, bc, h2, pc0, w, stk, e, x, ps, o, n, nf, nv) : vmlay * (gmap blk loc) * blk * (gmap blk block) * Z * word * (list word) * word * Z * loc * Z * nat * Z * Z; (ps @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state)))), ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ o) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (o) (n)))), (nf @ (int (i32))), (nv @ (int (i32))); ⌜o = 3 * nf - 1⌝ ∗ ⌜n = truncn (nf * 3 + nv)⌝ ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(truncn nv ≤ length stk)%nat⌝ ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                   (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk 0 (truncn nv) w)))
      → ∃ () : (), (void); (ps ◁ₗ (((vmlay_set_addr L A, pc0, drop (truncn nv) stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn nv) stk) (WPtr bc) e x h2)) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                  (lbls_at (vl_prog L) pc0 (truncn nf)) (3 * truncn nf - 1) stk (truncn nv) (truncn nv) w)).

  (* Specifications for function [rocq_closurerec_block]. *)
  Definition type_of_rocq_closurerec_block  :=
    fn(∀ (L, pc0, w, stk, a, e, x, h, ps, nf, nv, st) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (ps @ (&own (((L, pc0, w :: stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (st @ (int (i32))); (vm_mem L (St pc0 (w :: stk) a e x h)) ∗ (vm_state_ptr ps) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜0 ≤ st < nf⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(truncn nv ≤ length stk)%nat⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(2 ≤ stack_free L (w :: stk))%nat⌝)
      → ∃ (A, bc, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr ps) ∗ (ps ◁ₗ (((vmlay_set_addr L A, pc0 + nf, drop (truncn nv) stk, ptr_word bc (st * 3), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + nf) (drop (truncn nv) stk) (ptr_word bc (st * 3)) e x                  (<[bc := Block Closure_tag (rec_funs (lbls_at (vl_prog L) pc0 (truncn nf)) ++                     take (truncn nv) stk ++ [w])]> h2))) ∗ ⌜collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! bc = None⌝.

  (* Specifications for function [rocq_closurerec_rest]. *)
  Definition type_of_rocq_closurerec_rest  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nf, nv, st) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (st @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜0 ≤ st < nf⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(truncn (pc0 + 2 * nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜(truncn nv ≤ length stk)%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat →                   0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L)) ∧                   0 ≤ lbl_at (vl_prog L) (pc0 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, bt, A2, bc, h3, H) : (gmap blk loc) * blk * (gmap blk loc) * blk * (gmap blk block) * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr (vmlay_set_addr L A) A2, pc0 + nf + nf, drop (truncn nv) stk, ptr_word bc (st * 3), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr (vmlay_set_addr L A) A2) (St (pc0 + nf + nf) (drop (truncn nv) stk) (ptr_word bc (st * 3)) e x H)) ∗ ⌜H = <[bc := Block Closure_tag (rec_funs (lbls_at (vl_prog L) (pc0 + nf) (truncn nf)) ++                     take (truncn nv) stk ++ [WPtr bt])]> h3⌝ ∗ ⌜∃ h2, collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧                  collect (WPtr bt :: e :: (WPtr bt :: stk) ++ ir_list (vl_gdp L))                    (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (truncn nf))]> h2) h3⌝ ∗ ⌜h3 !! bc = None⌝.

  (* Specifications for function [step_CLOSUREREC]. *)
  Definition type_of_step_CLOSUREREC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ nf nv st, vl_operand L pc0 = Some nf ∧ vl_operand L (pc0 + 1) = Some nv ∧                  vl_operand L (pc0 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf * 3 + nv < 2 ^ 31 ∧                  (truncn (pc0 + 3 + 2 * nf) ≤ length (vl_prog L))%nat ∧                  (truncn nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧                  ∀ j, (j < truncn nf)%nat →                    0 ≤ lbl_at (vl_prog L) (pc0 + 3) j ≤ Z.of_nat (length (vl_prog L)) ∧                    0 ≤ lbl_at (vl_prog L) (pc0 + 3 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧                  ∀ acc, handler_y (vl_prog L) acc (vl_gdp L) CLOSUREREC (St pc0 stk a e x h1) (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [step_SETFIELD]. *)
  Definition type_of_step_SETFIELD  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl w rest, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat ∧ stk = w :: rest⌝)
      → ∃ n : Z, (void); ⌜vl_operand L pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, drop 1 stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))) ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) SETFIELD (St pc0 stk a e x h)                  (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))⌝.

  (* Specifications for function [rocq_closurecofix_accu]. *)
  Definition type_of_rocq_closurecofix_accu  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜(3 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, WPtr b :: stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (WPtr b :: stk) (WPtr b) e x (<[b := cofix_accu0 acc]> h2))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_closurecofix_accus]. *)
  Definition type_of_rocq_closurecofix_accus  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nf, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ nf⌝ ∗ ⌜(truncn nf + 2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, bas, aw, H) : vmlay * (list blk) * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, (WPtr <$> bas) ++ stk, aw, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 ((WPtr <$> bas) ++ stk) aw e x H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_stk L2 = vl_stk L⌝ ∗ ⌜length bas = truncn nf⌝ ∗ ⌜accus_inv acc (e :: stk ++ ir_list (vl_gdp L)) h bas H⌝.

  (* Specifications for function [rocq_closurecofix_small]. *)
  Definition type_of_rocq_closurecofix_small  :=
    fn(∀ (L, pc0, ws1, w, ws2, a, e, x, h, p, nf, nv, sz) : vmlay * Z * (list word) * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (p @ (&own (((L, pc0, ws1 ++ w :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))); (vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ ⌜nf = Z.of_nat (length ws1)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(truncn nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜sz ≤ Max_young_wosize⌝ ∗ ⌜(2 ≤ stack_free L (ws1 ++ w :: ws2))%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (truncn nv) ws2 ++ [w]) 0)).

  (* Specifications for function [rocq_closurecofix_shr]. *)
  Definition type_of_rocq_closurecofix_shr  :=
    fn(∀ (L, pc0, ws1, w, ws2, a, e, x, h, p, nf, nv, sz) : vmlay * Z * (list word) * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (p @ (&own (((L, pc0, ws1 ++ w :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))); (vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ ⌜nf = Z.of_nat (length ws1)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(truncn nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜Max_young_wosize < sz⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (truncn nv) ws2 ++ [w]) 0)).

  (* Specifications for function [rocq_closurecofix_clos]. *)
  Definition type_of_rocq_closurecofix_clos  :=
    fn(∀ (L, pc0, ws1, w, ws2, a, e, x, h, p, nf, nv, sz, i) : vmlay * Z * (list word) * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z; (p @ (&own (((L, pc0, ws1 ++ w :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))), (i @ (int (i32))); (vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ ⌜nf = Z.of_nat (length ws1)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(truncn nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜(2 ≤ stack_free L (ws1 ++ w :: ws2))%nat⌝ ∗ ⌜0 ≤ i < nf⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x                  (<[b := Block Closure_tag (WCode (lbl_at (vl_prog L) pc0 (truncn i)) :: WInt 2 ::                     ws1 ++ take (truncn nv) ws2 ++ [w])]> h2))) ∗ ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_closurecofix_fun]. *)
  Definition type_of_rocq_closurecofix_fun  :=
    fn(∀ (L, pc0, bas, bt, ws2, a, e, x, h, p, nf, nv, sz, i, acc, c0, n0) : vmlay * Z * (list blk) * blk * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z * Z * loc * nat; (p @ (&own (((L, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))), (i @ (int (i32))); (vm_mem L (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝ ∗ ⌜nf = Z.of_nat (length bas)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(truncn nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜(2 ≤ stack_free L ((WPtr <$> bas) ++ WPtr bt :: ws2))%nat⌝ ∗ ⌜0 ≤ i < nf⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ h0, funs_inv acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) h0 (truncn i) h⌝)
      → ∃ (L2, bf, bx, h3, ba) : vmlay * blk * blk * (gmap blk block) * blk, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, WPtr bf, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) (WPtr bf) e x                  (setfield_heap (<[bx := Block Atom_cofix_tag [WPtr bf]]> h3) (WPtr ba) 2 (WPtr bx)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_stk L2 = vl_stk L⌝ ∗ ⌜bas !! truncn i = Some ba⌝ ∗ ⌜funs_imp acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) (truncn i) h (S (truncn i))                    (setfield_heap (<[bx := Block Atom_cofix_tag [WPtr bf]]> h3) (WPtr ba) 2 (WPtr bx))⌝.

  (* Specifications for function [rocq_closurecofix_funs]. *)
  Definition type_of_rocq_closurecofix_funs  :=
    fn(∀ (L, pc0, bas, bt, ws2, a, e, x, h, p, nf, nv, sz, acc, c0, n0) : vmlay * Z * (list blk) * blk * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z * loc * nat; (p @ (&own (((L, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))); (vm_mem L (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝ ∗ ⌜nf = Z.of_nat (length bas)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(truncn nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜(2 ≤ stack_free L ((WPtr <$> bas) ++ WPtr bt :: ws2))%nat⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(truncn (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ h0, funs_inv acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) h0 0 h⌝)
      → ∃ (L2, aw, H) : vmlay * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, aw, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) aw e x H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_stk L2 = vl_stk L⌝ ∗ ⌜funs_imp acc (lbls_at (vl_prog L) pc0 (truncn nf)) (take (truncn nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) 0 h (truncn nf) H⌝.

  (* Specifications for function [rocq_closurecofix_rest]. *)
  Definition type_of_rocq_closurecofix_rest  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nf, nv, st, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (st @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜0 ≤ st < nf⌝ ∗ ⌜nf + nv + 3 < 2 ^ 31⌝ ∗ ⌜(truncn (pc0 + 2 * nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜(truncn nv ≤ length stk)%nat⌝ ∗ ⌜∀ j, (j < truncn nf)%nat →                   0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L)) ∧                   0 ≤ lbl_at (vl_prog L) (pc0 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(truncn nf + 7 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, stk2, H, ba) : vmlay * (list word) * (gmap blk block) * blk, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0 + nf + nf, stk2, WPtr ba, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + nf + nf) stk2 (WPtr ba) e x H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜stk2 = drop (truncn nv) stk⌝ ∗ ⌜∃ bt bas h2, collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧                  length bas = truncn nf ∧ bas !! truncn st = Some ba ∧                  funs_inv acc (lbls_at (vl_prog L) (pc0 + nf) (truncn nf)) (take (truncn nv) stk) bt bas                    (e :: (WPtr bt :: stk) ++ ir_list (vl_gdp L))                    (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (truncn nf))]> h2) (truncn nf) H⌝.

  (* Specifications for function [step_CLOSURECOFIX]. *)
  Definition type_of_step_CLOSURECOFIX  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ nf nv st, vl_operand L pc0 = Some nf ∧ vl_operand L (pc0 + 1) = Some nv ∧                  vl_operand L (pc0 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf + nv + 3 < 2 ^ 31 ∧                  (truncn (pc0 + 3 + 2 * nf) ≤ length (vl_prog L))%nat ∧                  (truncn nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧                  (truncn nf + 8 ≤ stack_free L stk)%nat ∧                  ∀ j, (j < truncn nf)%nat →                    0 ≤ lbl_at (vl_prog L) (pc0 + 3) j ≤ Z.of_nat (length (vl_prog L)) ∧                    0 ≤ lbl_at (vl_prog L) (pc0 + 3 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1 σ', rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧                  handler_z (vl_prog L) acc (vl_gdp L) CLOSURECOFIX (St pc0 stk a e x h1) σ' ∧                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e x h2)⌝.
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
