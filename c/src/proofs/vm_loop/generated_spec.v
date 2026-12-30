From refinedc.typing Require Import typing.
From vmc.c.src.vm_loop Require Import generated_code.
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
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import ModelCofix.
From VMC.Spec Require Import PrimOps.
From VMC.Repr Require Import ModelInt63.
From VMC.Repr Require Import RulesInt63Spec.
From VMC.Repr Require Import RulesInt63GSpec.
From VMC.Repr Require Import RulesParraySpec.
From VMC.Repr Require Import LoopCofix.
From VMC.Repr Require Import LoopInt63.
From VMC.Repr Require Import ModelParrayStep.
From VMC.Repr Require Import LoopParray.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_loop.c]. *)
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

  (* Specifications for function [step_ACC0]. *)
  Definition type_of_step_ACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(0 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 0%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC0 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC1]. *)
  Definition type_of_step_ACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 1%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC1 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC2]. *)
  Definition type_of_step_ACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(2 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 2%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC2 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC3]. *)
  Definition type_of_step_ACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 3%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC3 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC4]. *)
  Definition type_of_step_ACC4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(4 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 4%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC4 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC5]. *)
  Definition type_of_step_ACC5  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(5 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 5%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC5 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC6]. *)
  Definition type_of_step_ACC6  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(6 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 6%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC6 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC7]. *)
  Definition type_of_step_ACC7  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(7 < length stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜stk !! 7%nat = Some w⌝ ∗ ⌜handler (vl_prog L) ACC7 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC]. *)
  Definition type_of_step_ACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ (truncn n < length stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜stk !! truncn n = Some w⌝ ∗ ⌜handler (vl_prog L) ACC (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_PUSH]. *)
  Definition type_of_step_PUSH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, (a :: stk), a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) a e x h)) ∗ ⌜handler (vl_prog L) PUSH (St pc0 stk a e x h) (St pc0 (a :: stk) a e x h)⌝.

  (* Specifications for function [step_MAKEBLOCK1]. *)
  Definition type_of_step_MAKEBLOCK1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag, vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_operand L pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK1 (St pc0 stk a e x h2) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK2]. *)
  Definition type_of_step_MAKEBLOCK2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag w1 stk', vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: stk'⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), drop 1 stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_operand L pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK2 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK3]. *)
  Definition type_of_step_MAKEBLOCK3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag w1 w2 stk', vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: stk'⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), drop 2 stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_operand L pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK3 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK4]. *)
  Definition type_of_step_MAKEBLOCK4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag w1 w2 w3 stk', vl_operand L pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: w3 :: stk'⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), drop 3 stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_operand L pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK4 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK]. *)
  Definition type_of_step_MAKEBLOCK  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ ws tag, vl_operand L pc0 = Some ws ∧ vl_operand L (pc0 + 1) = Some tag ∧                  0 ≤ ws ∧ 0 ≤ tag < 256 ∧ (truncn ws - 1 ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝)
      → ∃ (ws, tag, A, b, h2, L2, a2) : Z * Z * (gmap blk loc) * blk * (gmap blk block) * vmlay * word, (void); (vm_state_ptr p) ∗ ⌜vl_operand L pc0 = Some ws⌝ ∗ ⌜vl_operand L (pc0 + 1) = Some tag⌝ ∗ ⌜a2 = (if bool_decide (ws = 0) then WAtom tag else WPtr b)⌝ ∗ ⌜L2 = (if bool_decide (ws = 0) then L else vmlay_set_addr L A)⌝ ∗ (p ◁ₗ (((L2, pc0 + 2, drop (truncn ws - 1) stk, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + 2) (drop (truncn ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (truncn ws - 1) stk)]> h2))) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2))⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2)) (St (pc0 + 2) (drop (truncn ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (truncn ws - 1) stk)]> h2))⌝.

  (* Specifications for function [step_APPLY]. *)
  Definition type_of_step_APPLY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b k bl c, vl_operand L pc0 = Some n ∧ 0 < n ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c)⌝)
      → ∃ (n, pc2, x2) : Z * Z * Z, (void); (p ◁ₗ (((L, pc2, stk, a, a, x2)) @ (vm_state))) ∗ (vm_mem L (St pc2 stk a a x2 h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜x2 = n - 1⌝ ∗ ⌜handler (vl_prog L) APPLY (St pc0 stk a e x h) (St pc2 stk a a x2 h)⌝.

  (* Specifications for function [step_APPLY1]. *)
  Definition type_of_step_APPLY1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 stk' b k bl c, stk = w1 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk, a, a, 0)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)⌝.

  (* Specifications for function [step_APPLY2]. *)
  Definition type_of_step_APPLY2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 w2 stk' b k bl c, stk = w1 :: w2 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk, a, a, 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)⌝.

  (* Specifications for function [step_APPLY3]. *)
  Definition type_of_step_APPLY3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 w2 w3 stk' b k bl c, stk = w1 :: w2 :: w3 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk, a, a, 2)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)⌝.

  (* Specifications for function [step_APPLY4]. *)
  Definition type_of_step_APPLY4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 w2 w3 w4 stk' b k bl c, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk, a, a, 3)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY4 (St pc0 stk a e x h) (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)⌝.

  (* Specifications for function [step_RETURN]. *)
  Definition type_of_step_RETURN  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ (truncn n ≤ length stk)%nat ∧                  (0 < x → ∃ b k bl c, a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c)) ∧                  (x ≤ 0 → ∃ c e' x' rest, drop (truncn n) stk = WRet c :: e' :: WInt x' :: rest)⌝)
      → ∃ (n, pc2, e2, x2) : Z * Z * word * Z, (void); ⌜vl_operand L pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc2, drop (truncn n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk, a, e2, x2)) @ (vm_state))) ∗ (vm_mem L (St pc2 (drop (truncn n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)) ∗ ⌜0 < x → closure_code (St pc0 stk a e x h) a = Some pc2 ∧ e2 = a ∧ x2 = x - 1⌝ ∗ ⌜x ≤ 0 → ∃ rest, drop (truncn n) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler (vl_prog L) RETURN (St pc0 stk a e x h) (St pc2 (drop (truncn n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)⌝.

  (* Specifications for function [rocq_grab_closure]. *)
  Definition type_of_rocq_grab_closure  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((1 + x) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ x ≤ tagged_max⌝ ∗ ⌜(truncn (1 + x) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;                     e @ vmword (vmlay_set_addr L A)] (take (truncn (1 + x)) stk) 0)).

  (* Specifications for function [step_GRAB]. *)
  Definition type_of_step_GRAB  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ req, 2 ≤ pc0 ∧ vl_operand L pc0 = Some req ∧ 0 ≤ x ≤ tagged_max ∧                  (x < req → 0 ≤ x ∧                     ∃ c e' x' rest, drop (truncn (1 + x)) stk = WRet c :: e' :: WInt x' :: rest)⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (req, L2, pc2, e2, x2, b, h1) : Z * vmlay * Z * word * Z * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ ⌜vl_operand L pc0 = Some req⌝ ∗ (p ◁ₗ (((L2, pc2, if bool_decide (x < req) then drop (truncn (1 + x) + 3) stk else stk, if bool_decide (x < req) then WPtr b else a, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 (if bool_decide (x < req) then drop (truncn (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2                  (if bool_decide (x < req) then                     <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (truncn (1 + x)) stk)]> h1 else h1))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)⌝ ∗ ⌜req ≤ x → pc2 = (pc0 + 1)%Z ∧ e2 = e ∧ x2 = x - req⌝ ∗ ⌜x < req → ∃ rest, drop (truncn (1 + x)) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler (vl_prog L) GRAB (St pc0 stk a e x h1)                  (St pc2 (if bool_decide (x < req) then drop (truncn (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2                     (if bool_decide (x < req) then                        <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (truncn (1 + x)) stk)]> h1 else h1))⌝.

  (* Specifications for function [rocq_closure_alloc]. *)
  Definition type_of_rocq_closure_alloc  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nv) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nv @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ nv⌝ ∗ ⌜2 + nv < 2 ^ 31⌝ ∗ ⌜(truncn nv ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take (truncn nv) stk) 0)).

  (* Specifications for function [step_CLOSURE]. *)
  Definition type_of_step_CLOSURE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ nv ofs, vl_operand L pc0 = Some nv ∧                  vl_operand L (pc0 + 1) = Some ofs ∧ 0 ≤ nv ∧ 2 + nv < 2 ^ 31 ∧                  0 ≤ pc0 + 1 + ofs ≤ Z.of_nat (length (vl_prog L)) ∧                  (truncn nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (nv, ofs, A, b, h1) : Z * Z * (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ ⌜vl_operand L pc0 = Some nv⌝ ∗ ⌜vl_operand L (pc0 + 1) = Some ofs⌝ ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0 + 2, drop (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk), WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))) ∗ ⌜vl_prog (vmlay_set_addr L A) = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)⌝ ∗ ⌜handler (vl_prog L) CLOSURE (St pc0 stk a e x h1) (St (pc0 + 2) (drop (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (truncn nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))⌝.

  (* Specifications for function [step_SWITCH]. *)
  Definition type_of_step_SWITCH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ sizes, vl_operand L pc0 = Some sizes ∧ 0 ≤ sizes ∧                  switch_pre (vl_prog L) pc0 sizes a h⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc2 stk a e x h)) ∗ ⌜vl_prog L = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L)%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h)⌝ ∗ ⌜handler (vl_prog L) SWITCH (St pc0 stk a e x h) (St pc2 stk a e x h)⌝.

  (* Specifications for function [rocq_accumulate_small]. *)
  Definition type_of_rocq_accumulate_small  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((Z.of_nat n) @ (int (u64))), ((Z.of_nat n + x + 1) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜n = length (env_fields h e)⌝ ∗ ⌜∃ be benv, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(truncn (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ ⌜Z.of_nat (length (env_fields h e)) + x + 1 ≤ Max_young_wosize⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (truncn (x + 1)) stk) 0)).

  (* Specifications for function [rocq_accumulate_shr]. *)
  Definition type_of_rocq_accumulate_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((Z.of_nat n) @ (int (u64))), ((Z.of_nat n + x + 1) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜n = length (env_fields h e)⌝ ∗ ⌜∃ be benv, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(truncn (x + 1) ≤ length stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (truncn (x + 1)) stk) 0)).

  (* Specifications for function [rocq_accumulate_fill]. *)
  Definition type_of_rocq_accumulate_fill  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((Z.of_nat n) @ (int (u64))), ((Z.of_nat n + x + 1) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜n = length (env_fields h e)⌝ ∗ ⌜∃ be benv, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(truncn (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (truncn (x + 1)) stk) 0)).

  (* Specifications for function [step_ACCUMULATE]. *)
  Definition type_of_step_ACCUMULATE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ be benv c e' x' rest, e = WPtr be ∧ h !! be = Some benv ∧ ordinary_block benv ∧ 0 ≤ x ∧                  drop (truncn (x + 1)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, pc2, e2, x2, h2) : (gmap blk loc) * blk * Z * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (truncn (x + 1) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (env_fields h e ++ take (truncn (x + 1)) stk)]> h2))) ∗ ⌜vl_prog (vmlay_set_addr L A) = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜∃ rest, drop (truncn (x + 1)) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler (vl_prog L) ACCUMULATE (St pc0 stk a e x h2)                  (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2                     (<[b := Block Closure_tag (env_fields h e ++ take (truncn (x + 1)) stk)]> h2))⌝.

  (* Specifications for function [step_STOP]. *)
  Definition type_of_step_STOP  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (global_with_type "rocq_sp" Own (uninit (void*))))
      → ∃ lsp : loc, (a @ (vmword (L))); (p ◁ₗ (((L, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk a e x h)) ∗ (global_with_type "rocq_sp" Own (&own (place (lsp)))).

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
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n⌝)
      → ∃ n : Z, (void); ⌜vl_operand L pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, stk, WInt n, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (stk) (WInt n) e x h)) ∗ ⌜handler_x (vl_prog L) CONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (stk) (WInt n) e x h)⌝.

  (* Specifications for function [step_PUSHCONSTINT]. *)
  Definition type_of_step_PUSHCONSTINT  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ n : Z, (void); ⌜vl_operand L pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, a :: stk, WInt n, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) (WInt n) e x h)) ∗ ⌜handler_x (vl_prog L) PUSHCONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) (WInt n) e x h)⌝.

  (* Specifications for function [step_ENVACC0]. *)
  Definition type_of_step_ENVACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 2 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 2%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC0 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC0]. *)
  Definition type_of_step_PUSHENVACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 2 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 2%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC0 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC1]. *)
  Definition type_of_step_ENVACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 3 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 3%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC1 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC1]. *)
  Definition type_of_step_PUSHENVACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 3 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 3%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC2]. *)
  Definition type_of_step_ENVACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 4 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 4%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC2 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC2]. *)
  Definition type_of_step_PUSHENVACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 4 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 4%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC3]. *)
  Definition type_of_step_ENVACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 5 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 5%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC3 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC3]. *)
  Definition type_of_step_PUSHENVACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn k + 5 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 5%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC]. *)
  Definition type_of_step_ENVACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (stk) w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h e !! truncn (2 + n) = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC (St pc0 stk a e x h) (St (pc0 + 1) (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC]. *)
  Definition type_of_step_PUSHENVACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h e !! truncn (2 + n) = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_GETFIELD0]. *)
  Definition type_of_step_GETFIELD0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (0 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜env_fields h a !! 0%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) GETFIELD0 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_GETFIELD1]. *)
  Definition type_of_step_GETFIELD1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (1 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜env_fields h a !! 1%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) GETFIELD1 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_GETFIELD]. *)
  Definition type_of_step_GETFIELD  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h a !! truncn n = Some w⌝ ∗ ⌜handler_x (vl_prog L) GETFIELD (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_POP]. *)
  Definition type_of_step_POP  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ (truncn n ≤ length stk)%nat⌝)
      → ∃ n : Z, (void); ⌜vl_operand L pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, drop (truncn n) stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (drop (truncn n) stk) a e x h)) ∗ ⌜handler_x (vl_prog L) POP (St pc0 stk a e x h) (St (pc0 + 1) (drop (truncn n) stk) a e x h)⌝.

  (* Specifications for function [step_PUSHACC1]. *)
  Definition type_of_step_PUSHACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜stk !! 0%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC2]. *)
  Definition type_of_step_PUSHACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(2 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜stk !! 1%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC3]. *)
  Definition type_of_step_PUSHACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜stk !! 2%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC4]. *)
  Definition type_of_step_PUSHACC4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(4 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜stk !! 3%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC4 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC5]. *)
  Definition type_of_step_PUSHACC5  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(5 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜stk !! 4%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC5 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC6]. *)
  Definition type_of_step_PUSHACC6  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(6 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜stk !! 5%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC6 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC7]. *)
  Definition type_of_step_PUSHACC7  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(7 ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜stk !! 6%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC7 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSHACC]. *)
  Definition type_of_step_PUSHACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, vl_operand L pc0 = Some n ∧ 1 ≤ n ∧ (truncn n ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜(a :: stk) !! truncn n = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSH_RETADDR]. *)
  Definition type_of_step_PUSH_RETADDR  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ ofs, vl_operand L pc0 = Some ofs ∧                  0 ≤ pc0 + ofs ≤ length (vl_prog L) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ ofs : Z, (void); ⌜vl_operand L pc0 = Some ofs⌝ ∗ (p ◁ₗ (((L, pc0 + 1, WRet (pc0 + ofs) :: e :: WInt x :: stk, a, e, 0)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)) ∗ ⌜handler_x (vl_prog L) PUSH_RETADDR (St pc0 stk a e x h) (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)⌝.

  (* Specifications for function [step_APPTERM1]. *)
  Definition type_of_step_APPTERM1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 rest b k bl c, vl_operand L pc0 = Some slot ∧                  stk = w1 :: rest ∧ (1 ≤ truncn slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_operand L pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 1 stk ++ drop (truncn slot) stk, a, a, x + 0)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 1 stk ++ drop (truncn slot) stk) a a (x + 0) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ drop (truncn slot) stk) a a (x + 0) h)⌝.

  (* Specifications for function [step_APPTERM2]. *)
  Definition type_of_step_APPTERM2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 w2 rest b k bl c, vl_operand L pc0 = Some slot ∧                  stk = w1 :: w2 :: rest ∧ (2 ≤ truncn slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_operand L pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 2 stk ++ drop (truncn slot) stk, a, a, x + 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 2 stk ++ drop (truncn slot) stk) a a (x + 1) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ drop (truncn slot) stk) a a (x + 1) h)⌝.

  (* Specifications for function [step_APPTERM3]. *)
  Definition type_of_step_APPTERM3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 w2 w3 rest b k bl c, vl_operand L pc0 = Some slot ∧                  stk = w1 :: w2 :: w3 :: rest ∧ (3 ≤ truncn slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_operand L pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 3 stk ++ drop (truncn slot) stk, a, a, x + 2)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 3 stk ++ drop (truncn slot) stk) a a (x + 2) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ drop (truncn slot) stk) a a (x + 2) h)⌝.

  (* Specifications for function [step_PUSHACCMANY]. *)
  Definition type_of_step_PUSHACCMANY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ first size, vl_operand L pc0 = Some first ∧                  vl_operand L (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧                  (truncn first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31⌝ ∗ ⌜(length (pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 2, pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk) w e x h)) ∗ ⌜pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk !! truncn (vl_prog L !!! truncn pc0) = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) a stk) w e x h)⌝.

  (* Specifications for function [step_APPTERM]. *)
  Definition type_of_step_APPTERM  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ nargs slot b k bl c, vl_operand L pc0 = Some nargs ∧                  vl_operand L (pc0 + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (truncn slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (nargs, slot, pc2) : Z * Z * Z, (void); ⌜vl_operand L pc0 = Some nargs⌝ ∗ ⌜vl_operand L (pc0 + 1) = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take (truncn nargs) stk ++ drop (truncn slot) stk, a, a, x + nargs - 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take (truncn nargs) stk ++ drop (truncn slot) stk) a a (x + nargs - 1) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM (St pc0 stk a e x h) (St pc2 (take (truncn nargs) stk ++ drop (truncn slot) stk) a a (x + nargs - 1) h)⌝.

  (* Specifications for function [step_RESTART]. *)
  Definition type_of_step_RESTART  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (L2, e2, x2) : vmlay * word * Z, (void); (p ◁ₗ (((L2, pc0, drop 3 (env_fields h e) ++ stk, a, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (drop 3 (env_fields h e) ++ stk) + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜env_fields h e !! 2%nat = Some e2⌝ ∗ ⌜x2 = (x + (Z.of_nat (length (env_fields h e)) - 3))%Z⌝ ∗ ⌜handler_x (vl_prog L) RESTART (St pc0 stk a e x h) (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)⌝.

  (* Specifications for function [step_PUSHFIELDS]. *)
  Definition type_of_step_PUSHFIELDS  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n ≤ length bl.(blk_fields))%nat⌝ ∗ ⌜(length (take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0 + 1, take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk) a e x h)) ∗ ⌜handler_x (vl_prog L) PUSHFIELDS (St pc0 stk a e x h) (St (pc0 + 1) (take (truncn (vl_prog L !!! truncn pc0)) (env_fields h a) ++ stk) a e x h)⌝.

  (* Specifications for function [step_GETGLOBAL]. *)
  Definition type_of_step_GETGLOBAL  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h (ir_gdata (vl_gdp L)) !! truncn n = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) GETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_SUBSTINSTANCE]. *)
  Definition type_of_step_SUBSTINSTANCE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl wu, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wu ∧                  ∃ qi li qu lu lr, inst_words h a = Some (qi, li) ∧ inst_words h wu = Some (qu, lu) ∧                    wsubst_levels h li lu = Some lr⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, w, h2) : (gmap blk loc) * word * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk w e x h2)) ∗ ⌜∃ h1, gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧                 handler_u (vl_prog L) (vl_gdp L) SUBSTINSTANCE (St pc0 stk a e x h1) (St (pc0 + 1) stk w e x h2)⌝.

  (* Specifications for function [step_PUSHGETGLOBAL]. *)
  Definition type_of_step_PUSHGETGLOBAL  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ (truncn n < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h (ir_gdata (vl_gdp L)) !! truncn n = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHGETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_BRANCH]. *)
  Definition type_of_step_BRANCH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))⌝)
      → ∃ ofs : Z, (void); ⌜vl_operand L pc0 = Some ofs⌝ ∗ (p ◁ₗ (((L, pc0 + ofs, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + ofs) stk a e x h)) ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) BRANCH (St pc0 stk a e x h) (St (pc0 + ofs) stk a e x h)⌝.

  (* Specifications for function [step_ENSURESTACKCAPACITY]. *)
  Definition type_of_step_ENSURESTACKCAPACITY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, vl_operand L pc0 = Some n ∧ 0 ≤ n⌝)
      → ∃ (L2, sz) : vmlay * Z, (void); (p ◁ₗ (((L2, pc0 + 1, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + 1) stk a e x h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_operand L pc0 = Some sz⌝ ∗ ⌜(length stk + truncn sz + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENSURESTACKCAPACITY (St pc0 stk a e x h) (St (pc0 + 1) stk a e x h)⌝.

  (* Specifications for function [step_PUSHENVACCMANY]. *)
  Definition type_of_step_PUSHENVACCMANY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ first size be k bl, vl_operand L pc0 = Some first ∧                  vl_operand L (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧ first + size + 2 ≤ 2 ^ 31 ∧                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ ordinary_block bl ∧ (truncn (k + first + 2 + size) ≤ length bl.(blk_fields))%nat⌝ ∗ ⌜(length stk + truncn (vl_prog L !!! truncn (pc0 + 1)) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 2, penv_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) (env_fields h e) a stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 2) (penv_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) (env_fields h e) a stk) w e x h)) ∗ ⌜env_fields h e !! truncn (2 + vl_prog L !!! truncn pc0) = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (penv_stk (vl_prog L !!! truncn pc0) (vl_prog L !!! truncn (pc0 + 1)) (env_fields h e) a stk) w e x h)⌝.

  (* Specifications for function [rocq_makeswitchblock_save_small]. *)
  Definition type_of_rocq_makeswitchblock_save_small  :=
    fn(∀ (L, pc0, an, w, rest, c, e, x, h, p, sz) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, an :: w :: rest, c, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 (an :: w :: rest) c e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 < sz ≤ Max_young_wosize⌝ ∗ ⌜sz + 5 ≤ 2 ^ 31⌝ ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + truncn sz ≤ length rest)%nat⌝ ∗ ⌜(2 ≤ stack_free L (an :: w :: rest))%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))))
      → ∃ (A, bs, h1, saved) : (gmap blk loc) * blk * (gmap blk block) * (list word), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr bs, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr bs) e x h1)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜h1 !! bs = None⌝ ∗ ⌜bs ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bs) sz Default_tag) ∗ (addr_of (vmlay_set_addr L A) bs ◁ₗ array value_ly (saved `at_type` vmword (vmlay_set_addr L A))) ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + truncn sz ≤ length rest)%nat ∧ saved = take (truncn sz) (drop (saved_ofs f1) rest)⌝.

  (* Specifications for function [rocq_makeswitchblock_save_shr]. *)
  Definition type_of_rocq_makeswitchblock_save_shr  :=
    fn(∀ (L, pc0, an, w, rest, c, e, x, h, p, sz) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, an :: w :: rest, c, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 (an :: w :: rest) c e x h)) ∗ (vm_state_ptr p) ∗ ⌜Max_young_wosize < sz⌝ ∗ ⌜sz + 5 ≤ 2 ^ 31⌝ ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + truncn sz ≤ length rest)%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))))
      → ∃ (A, bs, h1, saved) : (gmap blk loc) * blk * (gmap blk block) * (list word), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr bs, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr bs) e x h1)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜h1 !! bs = None⌝ ∗ ⌜bs ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bs) sz Default_tag) ∗ (addr_of (vmlay_set_addr L A) bs ◁ₗ array value_ly (saved `at_type` vmword (vmlay_set_addr L A))) ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + truncn sz ≤ length rest)%nat ∧ saved = take (truncn sz) (drop (saved_ofs f1) rest)⌝.

  (* Specifications for function [rocq_makeswitchblock_save]. *)
  Definition type_of_rocq_makeswitchblock_save  :=
    fn(∀ (L, pc0, an, w, rest, c, e, x, h, p, sz) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, an :: w :: rest, c, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 (an :: w :: rest) c e x h)) ∗ (vm_state_ptr p) ∗ ⌜sz + 5 ≤ 2 ^ 31⌝ ∗ ⌜0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + truncn sz ≤ length rest)%nat⌝ ∗ ⌜(2 ≤ stack_free L (an :: w :: rest))%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝)
      → ∃ (L2, sv, H1, saved, A, bs, h1) : vmlay * word * (gmap blk block) * (list word) * (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ ⌜sv = if bool_decide (sz = 0) then WAtom 0 else WPtr bs⌝ ∗ ⌜L2 = if bool_decide (sz = 0) then L else vmlay_set_addr L A⌝ ∗ ⌜H1 = if bool_decide (sz = 0) then h else <[bs := Block Default_tag saved]> h1⌝ ∗ (p ◁ₗ (((L2, pc0, an :: w :: rest, sv, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 (an :: w :: rest) sv e x H1)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜sz = 0 → sv = WAtom 0 ∧ H1 = h⌝ ∗ ⌜0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + truncn sz ≤ length rest)%nat ∧ saved = take (truncn sz) (drop (saved_ofs f1) rest) ∧                  ∃ bs h1, sv = WPtr bs ∧ collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1 ∧ h1 !! bs = None ∧                    H1 = <[bs := Block Default_tag saved]> h1⌝.

  (* Specifications for function [rocq_makeswitchblock_wrappers]. *)
  Definition type_of_rocq_makeswitchblock_wrappers  :=
    fn(∀ (L, pc0, stk, sv, e, x, h, p, ct, cs) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (p @ (&own (((L, pc0, stk, sv, e, x)) @ (vm_state)))), (&own (array_ptr (code_ly) (vl_code L) (ct) (length (vl_prog L)))), (&own (array_ptr (code_ly) (vl_code L) (cs) (length (vl_prog L)))); (vm_mem L (St pc0 stk sv e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ ct ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜0 ≤ cs ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, bt, bw, h3) : vmlay * blk * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, WPtr bt :: sv :: stk, WPtr bw, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 (WPtr bt :: sv :: stk) (WPtr bw) e x (<[bw := Block Abstract_tag [WCode cs]]> h3))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜∃ h2, collect (sv :: e :: sv :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧                  collect (WPtr bt :: e :: WPtr bt :: sv :: stk ++ ir_list (vl_gdp L)) (<[bt := Block Abstract_tag [WCode ct]]> h2) h3⌝ ∗ ⌜h3 !! bw = None⌝.

  (* Specifications for function [rocq_makeswitchblock_accu]. *)
  Definition type_of_rocq_makeswitchblock_accu  :=
    fn(∀ (L, pc0, t, sv, an, w, stk, aw, e, x, h, p, acc, c0, n0) : vmlay * Z * word * word * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, t :: sv :: an :: w :: stk, aw, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (t :: sv :: an :: w :: stk) aw e x h)) ∗ (vm_state_ptr p) ∗ ⌜(2 ≤ stack_free L (t :: sv :: an :: w :: stk))%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, ba, bc, h6) : vmlay * blk * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 stk (WPtr bc) e x (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]> h6))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜∃ h4 bz h5, collect (aw :: e :: t :: sv :: an :: w :: stk ++ ir_list (vl_gdp L)) h h4 ∧ h4 !! bz = None ∧                  collect (WPtr bz :: e :: w :: stk ++ ir_list (vl_gdp L)) (<[bz := Block Default_tag [t; aw; an; sv; e]]> h4) h5 ∧                  h5 !! ba = None ∧                  collect (WPtr ba :: e :: stk ++ ir_list (vl_gdp L)) (<[ba := Block Atom_switch_tag [w; WPtr bz]]> h5) h6⌝ ∗ ⌜h6 !! bc = None⌝.

  (* Specifications for function [rocq_makeaccu_small]. *)
  Definition type_of_rocq_makeaccu_small  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((x + 4) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(truncn (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ ⌜x + 4 ≤ Max_young_wosize⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]                  (take (truncn (x + 1)) stk) 0)).

  (* Specifications for function [rocq_makeaccu_shr]. *)
  Definition type_of_rocq_makeaccu_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((x + 4) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(truncn (x + 1) ≤ length stk)%nat⌝ ∗ ⌜Max_young_wosize < x + 4⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]                  (take (truncn (x + 1)) stk) 0)).

  (* Specifications for function [rocq_makeaccu_fill]. *)
  Definition type_of_rocq_makeaccu_fill  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((x + 4) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(truncn (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (truncn (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (truncn (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]                  (take (truncn (x + 1)) stk) 0)).

  (* Specifications for function [step_MAKEACCU]. *)
  Definition type_of_step_MAKEACCU  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl c e' x' rest, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ (truncn n < length abl.(blk_fields))%nat ∧                  0 ≤ x ≤ tagged_max ∧ drop (truncn (x + 1)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (A, b, pc2, e2, x2, h2) : (gmap blk loc) * blk * Z * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (truncn (x + 1) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (truncn (x + 1)) stk)]> h2))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog (vmlay_set_addr L A) = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜∃ rest, drop (truncn (x + 1)) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler_y (vl_prog L) acc (vl_gdp L) MAKEACCU (St pc0 stk a e x h2)                  (St pc2 (drop (truncn (x + 1) + 3) stk) (WPtr b) e2 x2                     (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (truncn (x + 1)) stk)]> h2))⌝.

  (* Specifications for function [rocq_proj_default]. *)
  Definition type_of_rocq_proj_default  :=
    fn(∀ (L, pc0, w, stk, aw, e, x, h, p, n, acc, c0, n0) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, w :: stk, aw, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (w :: stk) aw e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜vl_operand L pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜(2 ≤ stack_free L (w :: stk))%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, ba, bc, h2) : vmlay * blk * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0 + 1, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + 1) stk (WPtr bc) e x (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]> h2))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜∃ h1, collect (aw :: e :: w :: stk ++ ir_list (vl_gdp L)) h h1 ∧ h1 !! ba = None ∧                  collect (WPtr ba :: e :: stk ++ ir_list (vl_gdp L)) (<[ba := Block Atom_proj_tag [WInt n; w]]> h1) h2⌝ ∗ ⌜h2 !! bc = None⌝.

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

  (* Specifications for function [rocq_cofix_push_args]. *)
  Definition type_of_rocq_cofix_push_args  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (n @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ bm bl, a = WPtr bm ∧ h !! bm = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ n = Z.of_nat (length bl.(blk_fields)) - 3⌝)
      → ∃ L2 : vmlay, (void); (p ◁ₗ (((L2, pc0, cofix_args h a stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 (cofix_args h a stk) a e x h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (cofix_args h a stk) + 1 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜truncn n = (length (env_fields h a) - 3)%nat⌝.

  (* Specifications for function [rocq_makeswitchblock_frame]. *)
  Definition type_of_rocq_makeswitchblock_frame  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ sofs ba fa f, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ a = WPtr ba ∧                  h !! ba = Some (Block Atom_cofix_tag fa) ∧ fa !! 0%nat = Some f ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ (sofs, f) : Z * word, (void); ⌜vl_operand L (pc0 + 1) = Some sofs⌝ ∗ ⌜f = cofix_body h a⌝ ∗ (p ◁ₗ (((L, pc0 + 1, WRet (pc0 + 1 + sofs) :: e :: WInt x :: stk, am, f, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (WRet (pc0 + 1 + sofs) :: e :: WInt x :: stk) am f x h)).

  (* Specifications for function [rocq_proj_frame]. *)
  Definition type_of_rocq_proj_frame  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ ba fa f, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧ a = WPtr ba ∧                  h !! ba = Some (Block Atom_cofix_tag fa) ∧ fa !! 0%nat = Some f ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ f : word, (void); ⌜f = cofix_body h a⌝ ∗ (p ◁ₗ (((L, pc0, WRet (pc0 - 1) :: e :: WInt x :: stk, am, f, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (WRet (pc0 - 1) :: e :: WInt x :: stk) am f x h)).

  (* Specifications for function [rocq_makeswitchblock_enter]. *)
  Definition type_of_rocq_makeswitchblock_enter  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ bm bl bf k bc c, a = WPtr bm ∧ h !! bm = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ e = ptr_word bf k ∧ 0 ≤ k ∧                  h !! bf = Some bc ∧ ordinary_block bc ∧ bc.(blk_fields) !! truncn k = Some (WCode c)⌝)
      → ∃ (L2, pc2, H) : vmlay * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, a :: cofix_args h a stk, a, e, Z.of_nat (length (env_fields h a)) - 3)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 (a :: cofix_args h a stk) a e (Z.of_nat (length (env_fields h a)) - 3) H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (a :: cofix_args h a stk) + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜closure_code (St pc0 stk a e x h) e = Some pc2⌝ ∗ ⌜collect (a :: e :: (a :: cofix_args h a stk) ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_proj_enter]. *)
  Definition type_of_rocq_proj_enter  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ bm bl bf k bc c, a = WPtr bm ∧ h !! bm = Some bl ∧ ordinary_block bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ e = ptr_word bf k ∧ 0 ≤ k ∧                  h !! bf = Some bc ∧ ordinary_block bc ∧ bc.(blk_fields) !! truncn k = Some (WCode c)⌝)
      → ∃ (L2, pc2, H) : vmlay * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, a :: cofix_args h a stk, a, e, Z.of_nat (length (env_fields h a)) - 3)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 (a :: cofix_args h a stk) a e (Z.of_nat (length (env_fields h a)) - 3) H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (a :: cofix_args h a stk) + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜closure_code (St pc0 stk a e x h) e = Some pc2⌝ ∗ ⌜collect (a :: e :: (a :: cofix_args h a stk) ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_makeswitchblock_force]. *)
  Definition type_of_rocq_makeswitchblock_force  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ sofs bm fm ba fa f bf k bl c, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ bm ≠ ba ∧ h !! ba = Some (Block Atom_cofix_tag fa) ∧                  fa !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧                  bl.(blk_fields) !! truncn k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧                  0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ (L2, pc2, stk2, e2, x2, H) : vmlay * Z * (list word) * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, am, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 am e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h) (St pc2 stk2 am e2 x2 h)⌝ ∗ ⌜collect (am :: e2 :: stk2 ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_makeswitchblock_cofixeval]. *)
  Definition type_of_rocq_makeswitchblock_cofixeval  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ sofs bm tm fm ba fa r, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ am = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ tm < parray_tag ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ h !! ba = Some (Block Atom_cofixevaluated_tag fa) ∧                  fa !! 1%nat = Some r⌝)
      → ∃ (pc2, r) : Z * word, (void); (p ◁ₗ (((L, pc2, stk, r, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc2 stk r e x h)) ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h) (St pc2 stk r e x h)⌝.

  (* Specifications for function [rocq_proj_force]. *)
  Definition type_of_rocq_proj_force  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ bm fm ba fa f bf k bl c, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧                  am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ bm ≠ ba ∧ h !! ba = Some (Block Atom_cofix_tag fa) ∧                  fa !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧                  bl.(blk_fields) !! truncn k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧                  0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ (L2, pc2, stk2, e2, x2, H) : vmlay * Z * (list word) * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, am, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 am e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk am e x h) (St pc2 stk2 am e2 x2 h)⌝ ∗ ⌜collect (am :: e2 :: stk2 ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_proj_cofixeval]. *)
  Definition type_of_rocq_proj_cofixeval  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ bm fm ba fa r, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧                  am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ h !! ba = Some (Block Atom_cofixevaluated_tag fa) ∧                  fa !! 1%nat = Some r⌝)
      → ∃ r : word, (void); (p ◁ₗ (((L, pc0 - 1, stk, r, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 - 1) stk r e x h)) ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk am e x h) (St (pc0 - 1) stk r e x h)⌝.

  (* Specifications for function [rocq_makeswitchblock_default]. *)
  Definition type_of_rocq_makeswitchblock_default  :=
    fn(∀ (L, pc0, am, stk, aw, e, x, h, p, acc, c0, n0) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, am :: stk, aw, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) aw e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ tofs sofs annot sz bm tm fm bat t afs bg gbl an,                  vl_operand L pc0 = Some tofs ∧ vl_operand L (pc0 + 1) = Some sofs ∧                  vl_operand L (pc0 + 2) = Some annot ∧ vl_operand L (pc0 + 3) = Some sz ∧                  0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧                  0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧                  am = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ tm < parray_tag ∧ fm !! 2%nat = Some (WPtr bat) ∧ aw = WPtr bat ∧                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag ∧                  ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧ gbl.(blk_fields) !! truncn annot = Some an ∧                  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                     (saved_ofs f1 + truncn sz ≤ length stk)%nat)⌝ ∗ ⌜(5 ≤ stack_free L (am :: stk))%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, bc, H) : vmlay * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0 + 4, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + 4) stk (WPtr bc) e x H)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜∃ h0, rtc (gc_step_full (vl_gdp L)) (St pc0 stk am e x h) (St pc0 stk am e x h0) ∧                  handler_y (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h0) (St (pc0 + 4) stk (WPtr bc) e x H)⌝.

  (* Specifications for function [step_MAKESWITCHBLOCK]. *)
  Definition type_of_step_MAKESWITCHBLOCK  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ bm tm fm bat t afs, a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ tm < parray_tag ∧ fm !! 2%nat = Some (WPtr bat) ∧                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧                  (t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →                     ∃ tofs sofs annot sz bg gbl an,                     vl_operand L pc0 = Some tofs ∧ vl_operand L (pc0 + 1) = Some sofs ∧                     vl_operand L (pc0 + 2) = Some annot ∧ vl_operand L (pc0 + 3) = Some sz ∧                     0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧                     0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧                     ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ ordinary_block gbl ∧ gbl.(blk_fields) !! truncn annot = Some an ∧                     (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ ordinary_block abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                        (saved_ofs f1 + truncn sz ≤ length stk)%nat)) ∧                  (t = Atom_cofix_tag →                     ∃ sofs f bf k bl c, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧                     0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ tm = Closure_tag ∧ bm ≠ bat ∧                     afs !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧                     bl.(blk_fields) !! truncn k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧                     0 ≤ x ≤ tagged_max) ∧                  (t = Atom_cofixevaluated_tag →                     ∃ sofs r, 0 ≤ pc0 ∧ vl_operand L (pc0 + 1) = Some sofs ∧                     0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ afs !! 1%nat = Some r)⌝ ∗ ⌜(6 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜co_run (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_proj_accu]. *)
  Definition type_of_rocq_proj_accu  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n bm fm, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧ proj_pre_co h bm Closure_tag fm n pc0 x⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜co_run (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_PROJ]. *)
  Definition type_of_step_PROJ  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n b tg fs, vl_operand L pc0 = Some n ∧ 0 ≤ n ∧ a = WPtr b ∧                  h !! b = Some (Block tg fs) ∧ 0 ≤ tg < 256 ∧ proj_pre_co h b tg fs n pc0 x⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜co_run (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_u64_of_value]. *)
  Definition type_of_rocq_u64_of_value  :=
    fn(∀ z : Z; (z @ (int (i64))); True)
      → ∃ () : (), ((w64 z) @ (int (u64))); ⌜min_int i64 ≤ z ≤ max_int i64⌝.

  (* Specifications for function [rocq_value_of_u64]. *)
  Definition type_of_rocq_value_of_u64  :=
    fn(∀ u : Z; (u @ (int (u64))); True)
      → ∃ () : (), ((s64 u) @ (int (i64))); True.

  (* Specifications for function [rocq_prim_apply2]. *)
  Definition type_of_rocq_prim_apply2  :=
    fn(∀ (L, pc0, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (y :: rest) a e x h)) ∗ ⌜apply2_pre (vl_prog L) (vl_gdp L) pc0 h x⌝ ∗ ⌜(4 ≤ stack_free L (y :: rest))%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜length stk2 = (length rest + 5)%nat⌝ ∗ ⌜∃ σ', prim_apply2 (vl_prog L) (vl_gdp L) (St pc0 (y :: rest) a e x h) σ' ∧                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_add]. *)
  Definition type_of_rocq_int63_add  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63add (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63add (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKADDINT63]. *)
  Definition type_of_step_CHECKADDINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKADDINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_sub]. *)
  Definition type_of_rocq_int63_sub  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63sub (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63sub (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKSUBINT63]. *)
  Definition type_of_step_CHECKSUBINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKSUBINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_mul]. *)
  Definition type_of_rocq_int63_mul  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63mul (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63mul (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKMULINT63]. *)
  Definition type_of_step_CHECKMULINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKMULINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_mod]. *)
  Definition type_of_rocq_int63_mod  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63mod (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63mod (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKMODINT63]. *)
  Definition type_of_step_CHECKMODINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKMODINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_mods]. *)
  Definition type_of_rocq_int63_mods  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63mods (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63mods (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKMODSINT63]. *)
  Definition type_of_step_CHECKMODSINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKMODSINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_lxor]. *)
  Definition type_of_rocq_int63_lxor  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63lxor (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63lxor (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLXORINT63]. *)
  Definition type_of_step_CHECKLXORINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLXORINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_lor]. *)
  Definition type_of_rocq_int63_lor  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63lor (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63lor (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLORINT63]. *)
  Definition type_of_step_CHECKLORINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLORINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_land]. *)
  Definition type_of_rocq_int63_land  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63land (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63land (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLANDINT63]. *)
  Definition type_of_step_CHECKLANDINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLANDINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_lsl]. *)
  Definition type_of_rocq_int63_lsl  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63lsl (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63lsl (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLSLINT63]. *)
  Definition type_of_step_CHECKLSLINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLSLINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_lsr]. *)
  Definition type_of_rocq_int63_lsr  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63lsr (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63lsr (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLSRINT63]. *)
  Definition type_of_step_CHECKLSRINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLSRINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_asr]. *)
  Definition type_of_rocq_int63_asr  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63asr (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63asr (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKASRINT63]. *)
  Definition type_of_step_CHECKASRINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKASRINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_lt]. *)
  Definition type_of_rocq_int63_lt  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63lt (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63lt (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLTINT63]. *)
  Definition type_of_step_CHECKLTINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLTINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_le]. *)
  Definition type_of_rocq_int63_le  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63le (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63le (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLEINT63]. *)
  Definition type_of_step_CHECKLEINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLEINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_lts]. *)
  Definition type_of_rocq_int63_lts  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63lts (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63lts (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLTSINT63]. *)
  Definition type_of_step_CHECKLTSINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLTSINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_les]. *)
  Definition type_of_rocq_int63_les  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63les (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63les (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKLESINT63]. *)
  Definition type_of_step_CHECKLESINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKLESINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_compares]. *)
  Definition type_of_rocq_int63_compares  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63compares (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63compares (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKCOMPARESINT63]. *)
  Definition type_of_step_CHECKCOMPARESINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKCOMPARESINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_eq]. *)
  Definition type_of_rocq_int63_eq  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63eq (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63eq (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKEQINT63]. *)
  Definition type_of_step_CHECKEQINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKEQINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_compare]. *)
  Definition type_of_rocq_int63_compare  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63compare (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63compare (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKCOMPAREINT63]. *)
  Definition type_of_step_CHECKCOMPAREINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKCOMPAREINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_div]. *)
  Definition type_of_rocq_int63_div  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63div (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63div (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKDIVINT63]. *)
  Definition type_of_step_CHECKDIVINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKDIVINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_int63_divs]. *)
  Definition type_of_rocq_int63_divs  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (int63_exec Int63divs (word_int a) (word_int y)), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (int63_exec Int63divs (word_int a) (word_int y))) e x h)).

  (* Specifications for function [step_CHECKDIVSINT63]. *)
  Definition type_of_step_CHECKDIVSINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run (vl_prog L) acc (vl_gdp L) CHECKDIVSINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [uint63_addmuldiv]. *)
  Definition type_of_uint63_addmuldiv  :=
    fn(∀ (np, nx, ny) : Z * Z * Z; ((2 * np + 1) @ (int (i64))), ((2 * nx + 1) @ (int (i64))), ((2 * ny + 1) @ (int (i64))); True)
      → ∃ () : (), ((2 * g_imm (int63_exec_g Int63addMulDiv [np; nx; ny]) + 1) @ (int (i64))); True.

  (* Specifications for function [rocq_head0_step]. *)
  Definition type_of_rocq_head0_step  :=
    fn(∀ (x, r, mask, k, lx) : Z * Z * Z * Z * loc; (lx @ (&own (x @ (int (u64))))), (r @ (int (i32))), (mask @ (int (u64))), (k @ (int (i32))); ⌜0 ≤ k ≤ 32⌝ ∗ ⌜0 ≤ r⌝ ∗ ⌜r + k ≤ 64⌝)
      → ∃ (x2, r2) : Z * Z, (r2 @ (int (i32))); (lx ◁ₗ (x2 @ (int (u64)))) ∗ ⌜head0_step mask k (x, r) = (x2, r2)⌝ ∗ ⌜r ≤ r2 ≤ r + k⌝.

  (* Specifications for function [rocq_tail0_step]. *)
  Definition type_of_rocq_tail0_step  :=
    fn(∀ (x, r, mask, k, lx) : Z * Z * Z * Z * loc; (lx @ (&own (x @ (int (i64))))), (r @ (int (i32))), (mask @ (int (i64))), (k @ (int (i32))); ⌜0 ≤ x⌝ ∗ ⌜0 ≤ k ≤ 32⌝ ∗ ⌜0 ≤ r⌝ ∗ ⌜r + k ≤ 64⌝)
      → ∃ (x2, r2) : Z * Z, (r2 @ (int (i32))); (lx ◁ₗ (x2 @ (int (i64)))) ∗ ⌜tail0_step mask k (x, r) = (x2, r2)⌝ ∗ ⌜0 ≤ x2⌝ ∗ ⌜r ≤ r2 ≤ r + k⌝.

  (* Specifications for function [uint63_head0]. *)
  Definition type_of_uint63_head0  :=
    fn(∀ n : Z; ((w64 (2 * n + 1)) @ (int (u64))); True)
      → ∃ () : (), ((2 * g_imm (int63_exec_g Int63head0 [n]) + 1) @ (int (i64))); True.

  (* Specifications for function [uint63_tail0]. *)
  Definition type_of_uint63_tail0  :=
    fn(∀ n : Z; ((2 * n + 1) @ (int (i64))); True)
      → ∃ () : (), ((2 * g_imm (int63_exec_g Int63tail0 [n]) + 1) @ (int (i64))); True.

  (* Specifications for function [rocq_mulc_carry]. *)
  Definition type_of_rocq_mulc_carry  :=
    fn(∀ (lr, hr, l, plr, phr) : Z * Z * Z * loc * loc; (plr @ (&own (lr @ (int (u64))))), (phr @ (&own (hr @ (int (u64))))), (l @ (int (u64))); True)
      → ∃ () : (), (void); (plr ◁ₗ ((mulc_carry_lr lr l) @ (int (u64)))) ∗ (phr ◁ₗ ((mulc_carry_hr lr hr l) @ (int (u64)))).

  (* Specifications for function [rocq_div21_step]. *)
  Definition type_of_rocq_div21_step  :=
    fn(∀ (nh, nl, q, y, pnh, pnl, pq) : Z * Z * Z * Z * loc * loc * loc; (pnh @ (&own (nh @ (int (u64))))), (pnl @ (&own (nl @ (int (u64))))), (pq @ (&own (q @ (int (u64))))), (y @ (int (u64))); True)
      → ∃ () : (), (void); (pnh ◁ₗ ((d21_nh y nh nl) @ (int (u64)))) ∗ (pnl ◁ₗ ((d21_nl nl) @ (int (u64)))) ∗ (pq ◁ₗ ((d21_q y nh nl q) @ (int (u64)))).

  (* Specifications for function [uint63_mulc]. *)
  Definition type_of_uint63_mulc  :=
    fn(∀ (nx, ny, lh) : Z * Z * loc; ((2 * nx + 1) @ (int (i64))), ((2 * ny + 1) @ (int (i64))), (lh @ (&own (uninit (value_ly)))); True)
      → ∃ () : (), ((2 * g_f1 (int63_exec_g Int63mulc [nx; ny]) + 1) @ (int (i64))); (lh ◁ₗ ((2 * g_f0 (int63_exec_g Int63mulc [nx; ny]) + 1) @ (int (i64)))).

  (* Specifications for function [uint63_div21_aux]. *)
  Definition type_of_uint63_div21_aux  :=
    fn(∀ (nxh, nxl, ny, lq) : Z * Z * Z * loc; ((2 * nxh + 1) @ (int (i64))), ((2 * nxl + 1) @ (int (i64))), ((2 * ny + 1) @ (int (i64))), (lq @ (&own (uninit (value_ly)))); ⌜w64 (2 * nxh + 1) < w64 (2 * ny + 1)⌝)
      → ∃ () : (), ((2 * g_f1 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1) @ (int (i64))); (lq ◁ₗ ((2 * g_f0 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1) @ (int (i64)))).

  (* Specifications for function [uint63_div21]. *)
  Definition type_of_uint63_div21  :=
    fn(∀ (nxh, nxl, ny, lq) : Z * Z * Z * loc; ((2 * nxh + 1) @ (int (i64))), ((2 * nxl + 1) @ (int (i64))), ((2 * ny + 1) @ (int (i64))), (lq @ (&own (uninit (value_ly)))); True)
      → ∃ () : (), ((2 * g_f1 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1) @ (int (i64))); (lq ◁ₗ ((2 * g_f0 (int63_exec_g Int63div21 [nxh; nxl; ny]) + 1) @ (int (i64)))).

  (* Specifications for function [rocq_prim_apply1]. *)
  Definition type_of_rocq_prim_apply1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜apply2_pre (vl_prog L) (vl_gdp L) pc0 h x⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜length stk2 = (length stk + 4)%nat⌝ ∗ ⌜∃ σ', prim_apply1 (vl_prog L) (vl_gdp L) (St pc0 stk a e x h) σ' ∧                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_prim_apply3]. *)
  Definition type_of_rocq_prim_apply3  :=
    fn(∀ (L, pc0, y1, y2, rest, a, e, x, h, p) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, y1 :: y2 :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (y1 :: y2 :: rest) a e x h)) ∗ ⌜apply2_pre (vl_prog L) (vl_gdp L) pc0 h x⌝ ∗ ⌜(4 ≤ stack_free L (y1 :: y2 :: rest))%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜length stk2 = (length rest + 6)%nat⌝ ∗ ⌜∃ σ', prim_apply3 (vl_prog L) (vl_gdp L) (St pc0 (y1 :: y2 :: rest) a e x h) σ' ∧                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_alloc_carry]. *)
  Definition type_of_rocq_alloc_carry  :=
    fn(∀ (L, pc1, w, rest, a, e, x, h, p, c) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1, w :: rest, a, e, x)) @ (vm_state)))), (c @ (int (i32))); (vm_mem L (St pc1 (w :: rest) a e x h)) ∗ ⌜(2 ≤ stack_free L (w :: rest))%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, pc1, rest, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc1 rest (WPtr b) e x (<[b := Block (if bool_decide (c ≠ 0) then 2 else 1) [w]]> h2))) ∗ ⌜collect (a :: e :: (w :: rest) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_alloc_pair_mulc]. *)
  Definition type_of_rocq_alloc_pair_mulc  :=
    fn(∀ (L, pc1, w1, w2, rest, a, e, x, h, p) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, w1 :: w2 :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (w1 :: w2 :: rest) a e x h)) ∗ ⌜(2 ≤ stack_free L (w1 :: w2 :: rest))%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, pc1, rest, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc1 rest (WPtr b) e x (<[b := Block 1 [w2; w1]]> h2))) ∗ ⌜collect (a :: e :: (w1 :: w2 :: rest) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_alloc_pair_sp]. *)
  Definition type_of_rocq_alloc_pair_sp  :=
    fn(∀ (L, pc1, w1, w2, rest, a, e, x, h, p) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, w1 :: w2 :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (w1 :: w2 :: rest) a e x h)) ∗ ⌜(2 ≤ stack_free L (w1 :: w2 :: rest))%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, pc1, rest, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc1 rest (WPtr b) e x (<[b := Block 1 [w2; w1]]> h2))) ∗ ⌜collect (a :: e :: (w1 :: w2 :: rest) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_int63_addc]. *)
  Definition type_of_rocq_int63_addc  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), ((bool_to_Z (g_tag (int63_exec_g Int63addc [word_int a; word_int y]) =? 2)) @ (int (i32))); (p ◁ₗ (((L, pc1, WInt (g_f0 (int63_exec_g Int63addc [word_int a; word_int y])) :: rest, y, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63addc [word_int a; word_int y])) :: rest) y e x h)).

  (* Specifications for function [rocq_int63_addcarryc]. *)
  Definition type_of_rocq_int63_addcarryc  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), ((bool_to_Z (g_tag (int63_exec_g Int63addCarryC [word_int a; word_int y]) =? 2)) @ (int (i32))); (p ◁ₗ (((L, pc1, WInt (g_f0 (int63_exec_g Int63addCarryC [word_int a; word_int y])) :: rest, y, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63addCarryC [word_int a; word_int y])) :: rest) y e x h)).

  (* Specifications for function [rocq_int63_subc]. *)
  Definition type_of_rocq_int63_subc  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), ((bool_to_Z (g_tag (int63_exec_g Int63subc [word_int a; word_int y]) =? 2)) @ (int (i32))); (p ◁ₗ (((L, pc1, WInt (g_f0 (int63_exec_g Int63subc [word_int a; word_int y])) :: rest, y, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63subc [word_int a; word_int y])) :: rest) y e x h)).

  (* Specifications for function [rocq_int63_subcarryc]. *)
  Definition type_of_rocq_int63_subcarryc  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), ((bool_to_Z (g_tag (int63_exec_g Int63subCarryC [word_int a; word_int y]) =? 2)) @ (int (i32))); (p ◁ₗ (((L, pc1, WInt (g_f0 (int63_exec_g Int63subCarryC [word_int a; word_int y])) :: rest, y, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f0 (int63_exec_g Int63subCarryC [word_int a; word_int y])) :: rest) y e x h)).

  (* Specifications for function [rocq_int63_mulc]. *)
  Definition type_of_rocq_int63_mulc  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝ ∗ ⌜(1 ≤ stack_free L (y :: rest))%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63mulc [word_int a; word_int y])) :: rest, WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y])), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63mulc [word_int a; word_int y])) :: rest) (WInt (g_f1 (int63_exec_g Int63mulc [word_int a; word_int y]))) e x h)).

  (* Specifications for function [rocq_uint63_div]. *)
  Definition type_of_rocq_uint63_div  :=
    fn(∀ (nx, ny) : Z * Z; ((2 * nx + 1) @ (int (i64))), ((2 * ny + 1) @ (int (i64))); ⌜w64 (2 * ny + 1) ≠ 1⌝)
      → ∃ () : (), ((2 * g_f0 (int63_exec_g Int63diveucl [nx; ny]) + 1) @ (int (i64))); True.

  (* Specifications for function [rocq_uint63_mod]. *)
  Definition type_of_rocq_uint63_mod  :=
    fn(∀ (nx, ny) : Z * Z; ((2 * nx + 1) @ (int (i64))), ((2 * ny + 1) @ (int (i64))); ⌜w64 (2 * ny + 1) ≠ 1⌝)
      → ∃ () : (), ((2 * g_f1 (int63_exec_g Int63diveucl [nx; ny]) + 1) @ (int (i64))); True.

  (* Specifications for function [rocq_int63_diveucl_c]. *)
  Definition type_of_rocq_int63_diveucl_c  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝ ∗ ⌜w64 (2 * word_int y + 1) ≠ 1⌝ ∗ ⌜(1 ≤ stack_free L (y :: rest))%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest, WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest) (WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y]))) e x h)).

  (* Specifications for function [rocq_int63_diveucl_test]. *)
  Definition type_of_rocq_int63_diveucl_test  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝)
      → ∃ () : (), ((bool_to_Z (bool_decide (w64 (2 * word_int y + 1) = 1))) @ (int (i32))); (p ◁ₗ (((L, pc1, y :: rest, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (y :: rest) a e x h)).

  (* Specifications for function [rocq_int63_diveucl_0]. *)
  Definition type_of_rocq_int63_diveucl_0  :=
    fn(∀ (L, pc1, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y :: rest) a e x h)) ∗ ⌜∃ na nb, a = WInt na ∧ y = WInt nb ∧                  min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * nb + 1 ≤ max_int i64⌝ ∗ ⌜w64 (2 * word_int y + 1) = 1⌝ ∗ ⌜(1 ≤ stack_free L (y :: rest))%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: WInt (g_f0 (int63_exec_g Int63diveucl [word_int a; word_int y])) :: rest) a e x h)).

  (* Specifications for function [rocq_int63_div21]. *)
  Definition type_of_rocq_int63_div21  :=
    fn(∀ (L, pc1, y1, y2, rest, a, e, x, h, p) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y1 :: y2 :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y1 :: y2 :: rest) a e x h)) ∗ ⌜∃ na n1 n2, a = WInt na ∧ y1 = WInt n1 ∧ y2 = WInt n2 ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧                  min_int i64 ≤ 2 * n1 + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * n2 + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, WInt (g_f1 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: WInt (g_f0 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: rest, y1, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 (WInt (g_f1 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: WInt (g_f0 (int63_exec_g Int63div21 [word_int a; word_int y1; word_int y2])) :: rest) y1 e x h)).

  (* Specifications for function [rocq_int63_addmuldiv]. *)
  Definition type_of_rocq_int63_addmuldiv  :=
    fn(∀ (L, pc1, y1, y2, rest, a, e, x, h, p) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, y1 :: y2 :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 (y1 :: y2 :: rest) a e x h)) ∗ ⌜∃ na n1 n2, a = WInt na ∧ y1 = WInt n1 ∧ y2 = WInt n2 ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64 ∧                  min_int i64 ≤ 2 * n1 + 1 ≤ max_int i64 ∧ min_int i64 ≤ 2 * n2 + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, rest, WInt (g_imm (int63_exec_g Int63addMulDiv [word_int a; word_int y1; word_int y2])), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 rest (WInt (g_imm (int63_exec_g Int63addMulDiv [word_int a; word_int y1; word_int y2]))) e x h)).

  (* Specifications for function [rocq_int63_head0]. *)
  Definition type_of_rocq_int63_head0  :=
    fn(∀ (L, pc1, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 stk a e x h)) ∗ ⌜∃ na, a = WInt na ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, stk, WInt (g_imm (int63_exec_g Int63head0 [word_int a])), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 stk (WInt (g_imm (int63_exec_g Int63head0 [word_int a]))) e x h)).

  (* Specifications for function [rocq_int63_tail0]. *)
  Definition type_of_rocq_int63_tail0  :=
    fn(∀ (L, pc1, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc1, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc1 stk a e x h)) ∗ ⌜∃ na, a = WInt na ∧ min_int i64 ≤ 2 * na + 1 ≤ max_int i64⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc1, stk, WInt (g_imm (int63_exec_g Int63tail0 [word_int a])), e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 stk (WInt (g_imm (int63_exec_g Int63tail0 [word_int a]))) e x h)).

  (* Specifications for function [step_CHECKADDCINT63]. *)
  Definition type_of_step_CHECKADDCINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKADDCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKADDCARRYCINT63]. *)
  Definition type_of_step_CHECKADDCARRYCINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKADDCARRYCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKSUBCINT63]. *)
  Definition type_of_step_CHECKSUBCINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKSUBCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKSUBCARRYCINT63]. *)
  Definition type_of_step_CHECKSUBCARRYCINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKSUBCARRYCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKMULCINT63]. *)
  Definition type_of_step_CHECKMULCINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKMULCINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKDIVEUCLINT63]. *)
  Definition type_of_step_CHECKDIVEUCLINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKDIVEUCLINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKDIV21INT63]. *)
  Definition type_of_step_CHECKDIV21INT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y1 y2 rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y1 :: y2 :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y1 ≠ WRet c) ∧ (∀ c, y2 ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y1 ∧ is_long y2) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKDIV21INT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKADDMULDIVINT63]. *)
  Definition type_of_step_CHECKADDMULDIVINT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n y1 y2 rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ stk = y1 :: y2 :: rest ∧                  (∀ c, a ≠ WRet c) ∧ (∀ c, y1 ≠ WRet c) ∧ (∀ c, y2 ≠ WRet c) ∧                  (¬ (is_long a ∧ is_long y1 ∧ is_long y2) → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKADDMULDIVINT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKHEAD0INT63]. *)
  Definition type_of_step_CHECKHEAD0INT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ (∀ c, a ≠ WRet c) ∧                  (¬ is_long a → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKHEAD0INT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_CHECKTAIL0INT63]. *)
  Definition type_of_step_CHECKTAIL0INT63  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ (∀ c, a ≠ WRet c) ∧                  (¬ is_long a → apply2_pre (vl_prog L) (vl_gdp L) pc0 h x)⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, i_run_g (vl_prog L) acc (vl_gdp L) CHECKTAIL0INT63 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_arr_is_accu]. *)
  Definition type_of_rocq_arr_is_accu  :=
    fn(∀ (L, h, w) : vmlay * (gmap blk block) * word; (w @ (vmword (L))); (heap_own L h) ∗ ⌜arr_tested h w⌝)
      → ∃ () : (), ((bool_decide (is_accu_word h w = Some true)) @ (boolean (i32))); (heap_own L h).

  (* Specifications for function [rocq_ccall2]. *)
  Definition type_of_rocq_ccall2  :=
    fn(∀ (L, pc0, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (y :: rest) a e x h)) ∗ ⌜∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y]⌝ ∗ ⌜(1 ≤ stack_free L (y :: rest))%nat⌝)
      → ∃ (A, w, h2) : (gmap blk loc) * word * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, pc0 + 2, rest, w, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 2) rest w e x h2)) ∗ ⌜ccall_call (vl_prog L) (vl_gdp L) 2 (St pc0 (y :: rest) a e x h) (St (pc0 + 2) rest w e x h2)⌝.

  (* Specifications for function [rocq_ccall3]. *)
  Definition type_of_rocq_ccall3  :=
    fn(∀ (L, pc0, y, z, rest, a, e, x, h, p) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, y :: z :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (y :: z :: rest) a e x h)) ∗ ⌜∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_words_ok h op [a; y; z]⌝ ∗ ⌜(1 ≤ stack_free L (y :: z :: rest))%nat⌝)
      → ∃ (A, w, h2) : (gmap blk loc) * word * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, pc0 + 2, rest, w, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 2) rest w e x h2)) ∗ ⌜ccall_call (vl_prog L) (vl_gdp L) 3 (St pc0 (y :: z :: rest) a e x h) (St (pc0 + 2) rest w e x h2)⌝.

  (* Specifications for function [rocq_ccall_jump2]. *)
  Definition type_of_rocq_ccall_jump2  :=
    fn(∀ (L, pc0, y, rest, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, y :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (y :: rest) a e x h)) ∗ ⌜∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))⌝)
      → ∃ ofs : Z, (void); ⌜vl_operand L pc0 = Some ofs⌝ ∗ (p ◁ₗ (((L, pc0 + ofs, y :: rest, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + ofs) (y :: rest) a e x h)).

  (* Specifications for function [rocq_ccall_jump3]. *)
  Definition type_of_rocq_ccall_jump3  :=
    fn(∀ (L, pc0, y, z, rest, a, e, x, h, p) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, y :: z :: rest, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (y :: z :: rest) a e x h)) ∗ ⌜∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))⌝)
      → ∃ ofs : Z, (void); ⌜vl_operand L pc0 = Some ofs⌝ ∗ (p ◁ₗ (((L, pc0 + ofs, y :: z :: rest, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + ofs) (y :: z :: rest) a e x h)).

  (* Specifications for function [step_CHECKCAMLCALL1]. *)
  Definition type_of_step_CHECKCAMLCALL1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜arr_tested h a⌝ ∗ ⌜is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜is_accu_word h a ≠ Some true → ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 1%nat ∧ arr_words_ok h op [a]⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜ccall_step (vl_prog L) (vl_gdp L) 1 1 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [step_CHECKCAMLCALL2]. *)
  Definition type_of_step_CHECKCAMLCALL2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜arr_tested h a⌝ ∗ ⌜∃ y rest, stk = y :: rest ∧ (is_accu_word h a ≠ Some true → arr_tested h y) ∧                  (is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧                  (is_accu_word h y = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧                  (is_accu_word h a ≠ Some true → is_accu_word h y ≠ Some true →                   ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y])⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜ccall_step (vl_prog L) (vl_gdp L) 2 2 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [step_CHECKCAMLCALL2_1]. *)
  Definition type_of_step_CHECKCAMLCALL2_1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜arr_tested h a⌝ ∗ ⌜∃ y rest, stk = y :: rest ∧                  (is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧                  (is_accu_word h a ≠ Some true →                   ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 2%nat ∧ arr_words_ok h op [a; y])⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜ccall_step (vl_prog L) (vl_gdp L) 2 1 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [step_CHECKCAMLCALL3_1]. *)
  Definition type_of_step_CHECKCAMLCALL3_1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜arr_tested h a⌝ ∗ ⌜∃ y z rest, stk = y :: z :: rest ∧ (is_accu_word h a ≠ Some true → arr_tested h y) ∧                  (is_accu_word h a = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧                  (is_accu_word h y = Some true → ∃ ofs, vl_operand L pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))) ∧                  (is_accu_word h a ≠ Some true → is_accu_word h y ≠ Some true →                   ∃ n b bl wf, vl_operand L (pc0 + 1) = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! truncn n = Some wf ∧                  ∃ op, ocaml_prim_word h wf op ∧ arr_nargs op = 3%nat ∧ arr_words_ok h op [a; y; z])⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜ccall_step (vl_prog L) (vl_gdp L) 3 2 (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [rocq_bad_opcode]. *)
  Definition type_of_rocq_bad_opcode  :=
    fn(∀ () : (); ⌜vm_unreachable⌝)
      → ∃ () : (), (void); ⌜False⌝.

  (* Specifications for function [dispatch_1]. *)
  Definition type_of_dispatch_1  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜n ≤ 7⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_2]. *)
  Definition type_of_dispatch_2  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜7 < n ∧ n ≤ 15⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_3]. *)
  Definition type_of_dispatch_3  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜15 < n ∧ n ≤ 23⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_4]. *)
  Definition type_of_dispatch_4  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜23 < n ∧ n ≤ 32⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_5]. *)
  Definition type_of_dispatch_5  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜32 < n ∧ n ≤ 40⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_6]. *)
  Definition type_of_dispatch_6  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜40 < n ∧ n ≤ 47⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_6b]. *)
  Definition type_of_dispatch_6b  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜47 < n ∧ n ≤ 59⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 (adopt_heap (adopt_pos prog0 lit0 pc1 n) a2 h2))) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 (adopt_heap (adopt_pos prog0 lit0 pc1 n) a2 h2)) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_7]. *)
  Definition type_of_dispatch_7  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜59 < n ∧ n ≤ 70⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_8]. *)
  Definition type_of_dispatch_8  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜70 < n ∧ n ≤ 78⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_9]. *)
  Definition type_of_dispatch_9  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜78 < n ∧ n ≤ 83⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))).

  (* Specifications for function [dispatch_a]. *)
  Definition type_of_dispatch_a  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜n ≤ 23⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))).

  (* Specifications for function [dispatch_b]. *)
  Definition type_of_dispatch_b  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜23 < n ∧ n ≤ 59⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_int63_1]. *)
  Definition type_of_dispatch_int63_1  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜83 < n ∧ n ≤ 89⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_2]. *)
  Definition type_of_dispatch_int63_2  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜89 < n ∧ n ≤ 95⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_3]. *)
  Definition type_of_dispatch_int63_3  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜95 < n ∧ n ≤ 100⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_4]. *)
  Definition type_of_dispatch_int63_4  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜100 < n ∧ n ≤ 104⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_5]. *)
  Definition type_of_dispatch_int63_5  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜104 < n ∧ n ≤ 111⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_6]. *)
  Definition type_of_dispatch_int63_6  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜111 < n ∧ n ≤ 113⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_parray]. *)
  Definition type_of_dispatch_parray  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜113 < n ∧ n ≠ Z.of_nat (opcode_number STOP)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_a]. *)
  Definition type_of_dispatch_int63_a  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜83 < n ∧ n ≤ 95⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_b]. *)
  Definition type_of_dispatch_int63_b  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜95 < n ∧ n ≤ 104⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63_c]. *)
  Definition type_of_dispatch_int63_c  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜104 < n ∧ n ≠ Z.of_nat (opcode_number STOP)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_int63]. *)
  Definition type_of_dispatch_int63  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜83 < n ∧ n ≠ Z.of_nat (opcode_number STOP)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_c]. *)
  Definition type_of_dispatch_c  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜59 < n ∧ n ≠ Z.of_nat (opcode_number STOP)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch]. *)
  Definition type_of_dispatch  :=
    fn(∀ (prog0, lit0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_pa prog0 lit0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜operand prog0 pc1 = Some n⌝ ∗ ⌜n ≠ Z.of_nat (opcode_number STOP)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run_pa prog0 lit0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach_pa prog0 lit0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [rocq_interprete_slice]. *)
  Definition type_of_rocq_interprete_slice  :=
    fn(∀ (L0, pc0, stk0, a0, e0, x0, h0, p, acc0, lit) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * (list Z); (p @ (&own (((L0, pc0, stk0, a0, e0, x0)) @ (vm_state)))); (vm_mem L0 (St pc0 stk0 a0 e0 x0 h0)) ∗ (vm_state_ptr p) ∗ (global_with_type "rocq_sp" Own (uninit (void*))) ∗ (vm_run_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L0) (0) (256)))) ∗ (alloc_global (vl_atoms L0)) ∗ ⌜0 ≤ (vl_atoms L0).2 ∧ (vl_atoms L0).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (vl_code L0) (acc0) (length (vl_prog L0))))) ∗ ⌜vm_safe_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)⌝)
      → ∃ (L, pc1, stk, a, e, x, h, lsp) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc, (a @ (vmword (L))); (p ◁ₗ (((L, pc1 + 1, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 stk a e x h)) ∗ (vm_state_ptr p) ∗ (vm_run_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)) ∗ (global_with_type "rocq_sp" Own (&own (place (lsp)))) ∗ ⌜vl_prog L = vl_prog L0⌝ ∗ ⌜rtc (vm_step_pa (vl_prog L0) lit acc0 (vl_gdp L0)) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h)⌝ ∗ ⌜reach_pa (vl_prog L0) lit acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜final (vl_prog L0) (St pc1 stk a e x h) a⌝.
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
