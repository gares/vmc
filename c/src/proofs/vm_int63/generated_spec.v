From refinedc.typing Require Import typing.
From vmc.c.src.vm_int63 Require Import generated_code.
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
From VMC.Spec Require Import PrimOps.
From VMC.Repr Require Import ModelInt63.
From VMC.Repr Require Import RulesInt63Spec.
From VMC.Repr Require Import RulesInt63GSpec.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_int63.c]. *)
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
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
