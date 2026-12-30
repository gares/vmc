From refinedc.typing Require Import typing.
From vmc.c.src.vm_force Require Import generated_code.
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
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelCofix.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_force.c]. *)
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
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
