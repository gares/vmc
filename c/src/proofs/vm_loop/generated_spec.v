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
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelExt.
From VMC.Repr Require Import ModelY.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import ModelFix.
From VMC.Repr Require Import RulesFix.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import CofixAlloc.
From VMC.Repr Require Import ModelCofix.
From VMC.Repr Require Import LoopCofix.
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
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), ((WPtr b) @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))).

  (* Specifications for function [caml_alloc_shr]. *)
  Definition type_of_caml_alloc_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n, t) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (n @ (int (u64))), (t @ (int (u32))); (vm_state_ptr p) ∗ (p ◁ₗ (((L, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 < n⌝ ∗ ⌜0 ≤ t < 256⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), ((WPtr b) @ (vmword (vmlay_set_addr L A))); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))).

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
      → ∃ L2 : vmlay, (void); (p ◁ₗ (((L2, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 stk a e x h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk + Z.to_nat n + 256 ≤ vl_cap L2)%nat⌝.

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
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n < length stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜stk !! Z.to_nat n = Some w⌝ ∗ ⌜handler (vl_prog L) ACC (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_PUSH]. *)
  Definition type_of_step_PUSH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, (a :: stk), a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) a e x h)) ∗ ⌜handler (vl_prog L) PUSH (St pc0 stk a e x h) (St pc0 (a :: stk) a e x h)⌝.

  (* Specifications for function [step_MAKEBLOCK1]. *)
  Definition type_of_step_MAKEBLOCK1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK1 (St pc0 stk a e x h2) (St (pc0 + 1) (stk) (WPtr b) e x (<[b := Block tag [a]]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK2]. *)
  Definition type_of_step_MAKEBLOCK2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag w1 stk', 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: stk'⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), drop 1 stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK2 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 1 stk) (WPtr b) e x (<[b := Block tag (a :: take 1 stk)]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK3]. *)
  Definition type_of_step_MAKEBLOCK3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag w1 w2 stk', 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: stk'⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), drop 2 stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK3 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 2 stk) (WPtr b) e x (<[b := Block tag (a :: take 2 stk)]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK4]. *)
  Definition type_of_step_MAKEBLOCK4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ tag w1 w2 w3 stk', 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: w3 :: stk'⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, tag, h2) : (gmap blk loc) * blk * Z * (gmap blk block), (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), drop 3 stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))) ∗ ⌜gc_step_full (vl_gdp L) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK4 (St pc0 stk a e x h2) (St (pc0 + 1) (drop 3 stk) (WPtr b) e x (<[b := Block tag (a :: take 3 stk)]> h2))⌝.

  (* Specifications for function [step_MAKEBLOCK]. *)
  Definition type_of_step_MAKEBLOCK  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ ws tag, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some ws ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some tag ∧                  0 ≤ ws ∧ 0 ≤ tag < 256 ∧ (Z.to_nat ws - 1 ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝)
      → ∃ (ws, tag, A, b, h2, L2, a2) : Z * Z * (gmap blk loc) * blk * (gmap blk block) * vmlay * word, (void); (vm_state_ptr p) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some ws⌝ ∗ ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some tag⌝ ∗ ⌜a2 = (if bool_decide (ws = 0) then WAtom tag else WPtr b)⌝ ∗ ⌜L2 = (if bool_decide (ws = 0) then L else vmlay_set_addr L A)⌝ ∗ (p ◁ₗ (((L2, pc0 + 2, drop (Z.to_nat ws - 1) stk, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + 2) (drop (Z.to_nat ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (Z.to_nat ws - 1) stk)]> h2))) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2))⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK (St pc0 stk a e x (if bool_decide (ws = 0) then h else h2)) (St (pc0 + 2) (drop (Z.to_nat ws - 1) stk) a2 e x (if bool_decide (ws = 0) then h else <[b := Block tag (a :: take (Z.to_nat ws - 1) stk)]> h2))⌝.

  (* Specifications for function [step_APPLY]. *)
  Definition type_of_step_APPLY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 < n ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c)⌝)
      → ∃ (n, pc2, x2) : Z * Z * Z, (void); (p ◁ₗ (((L, pc2, stk, a, a, x2)) @ (vm_state))) ∗ (vm_mem L (St pc2 stk a a x2 h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜x2 = n - 1⌝ ∗ ⌜handler (vl_prog L) APPLY (St pc0 stk a e x h) (St pc2 stk a a x2 h)⌝.

  (* Specifications for function [step_APPLY1]. *)
  Definition type_of_step_APPLY1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 stk' b k bl c, stk = w1 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk, a, a, 0)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ [WRet pc0; e; WInt x] ++ drop 1 stk) a a 0 h)⌝.

  (* Specifications for function [step_APPLY2]. *)
  Definition type_of_step_APPLY2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 w2 stk' b k bl c, stk = w1 :: w2 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk, a, a, 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ [WRet pc0; e; WInt x] ++ drop 2 stk) a a 1 h)⌝.

  (* Specifications for function [step_APPLY3]. *)
  Definition type_of_step_APPLY3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 w2 w3 stk' b k bl c, stk = w1 :: w2 :: w3 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk, a, a, 2)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ [WRet pc0; e; WInt x] ++ drop 3 stk) a a 2 h)⌝.

  (* Specifications for function [step_APPLY4]. *)
  Definition type_of_step_APPLY4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ w1 w2 w3 w4 stk' b k bl c, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = ptr_word b k ∧ 0 ≤ k ∧                  h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk, a, a, 3)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler (vl_prog L) APPLY4 (St pc0 stk a e x h) (St pc2 (take 4 stk ++ [WRet pc0; e; WInt x] ++ drop 4 stk) a a 3 h)⌝.

  (* Specifications for function [step_RETURN]. *)
  Definition type_of_step_RETURN  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat ∧                  (0 < x → ∃ b k bl c, a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c)) ∧                  (x ≤ 0 → ∃ c e' x' rest, drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest)⌝)
      → ∃ (n, pc2, e2, x2) : Z * Z * word * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc2, drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk, a, e2, x2)) @ (vm_state))) ∗ (vm_mem L (St pc2 (drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)) ∗ ⌜0 < x → closure_code (St pc0 stk a e x h) a = Some pc2 ∧ e2 = a ∧ x2 = x - 1⌝ ∗ ⌜x ≤ 0 → ∃ rest, drop (Z.to_nat n) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler (vl_prog L) RETURN (St pc0 stk a e x h) (St pc2 (drop (Z.to_nat n + if bool_decide (x > 0)%Z then 0%nat else 3%nat) stk) a e2 x2 h)⌝.

  (* Specifications for function [rocq_grab_closure]. *)
  Definition type_of_rocq_grab_closure  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((1 + x) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ x ≤ tagged_max⌝ ∗ ⌜(Z.to_nat (1 + x) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (1 + x + 3) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly;                     e @ vmword (vmlay_set_addr L A)] (take (Z.to_nat (1 + x)) stk) 0)).

  (* Specifications for function [step_GRAB]. *)
  Definition type_of_step_GRAB  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ req, 2 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some req ∧ 0 ≤ x ≤ tagged_max ∧                  (x < req → 0 ≤ x ∧                     ∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest)⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (req, L2, pc2, e2, x2, b, h1) : Z * vmlay * Z * word * Z * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some req⌝ ∗ (p ◁ₗ (((L2, pc2, if bool_decide (x < req) then drop (Z.to_nat (1 + x) + 3) stk else stk, if bool_decide (x < req) then WPtr b else a, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 (if bool_decide (x < req) then drop (Z.to_nat (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2                  (if bool_decide (x < req) then                     <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (Z.to_nat (1 + x)) stk)]> h1 else h1))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)⌝ ∗ ⌜req ≤ x → pc2 = (pc0 + 1)%Z ∧ e2 = e ∧ x2 = x - req⌝ ∗ ⌜x < req → ∃ rest, drop (Z.to_nat (1 + x)) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler (vl_prog L) GRAB (St pc0 stk a e x h1)                  (St pc2 (if bool_decide (x < req) then drop (Z.to_nat (1 + x) + 3) stk else stk) (if bool_decide (x < req) then WPtr b else a) e2 x2                     (if bool_decide (x < req) then                        <[b := Block Closure_tag (WCode (pc0 - 2) :: WInt 2 :: e :: take (Z.to_nat (1 + x)) stk)]> h1 else h1))⌝.

  (* Specifications for function [rocq_closure_alloc]. *)
  Definition type_of_rocq_closure_alloc  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nv) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nv @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ nv⌝ ∗ ⌜2 + nv < 2 ^ 31⌝ ∗ ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (2 + nv) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (take (Z.to_nat nv) stk) 0)).

  (* Specifications for function [step_CLOSURE]. *)
  Definition type_of_step_CLOSURE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ nv ofs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nv ∧                  vl_prog L !! Z.to_nat (pc0 + 1) = Some ofs ∧ 0 ≤ nv ∧ 2 + nv < 2 ^ 31 ∧                  0 ≤ pc0 + 1 + ofs ≤ Z.of_nat (length (vl_prog L)) ∧                  (Z.to_nat nv ≤ length (if bool_decide (nv > 0)%Z then a :: stk else stk))%nat⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (nv, ofs, A, b, h1) : Z * Z * (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some nv⌝ ∗ ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some ofs⌝ ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0 + 2, drop (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk), WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 2) (drop (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))) ∗ ⌜vl_prog (vmlay_set_addr L A) = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1)⌝ ∗ ⌜handler (vl_prog L) CLOSURE (St pc0 stk a e x h1) (St (pc0 + 2) (drop (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk)) (WPtr b) e x                  (<[b := Block Closure_tag (WCode (pc0 + 1 + ofs) :: WInt 2 :: take (Z.to_nat nv) (if bool_decide (nv > 0) then a :: stk else stk))]> h1))⌝.

  (* Specifications for function [step_SWITCH]. *)
  Definition type_of_step_SWITCH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ sizes, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some sizes ∧ 0 ≤ sizes ∧                  switch_pre (vl_prog L) pc0 sizes a h⌝)
      → ∃ pc2 : Z, (void); (p ◁ₗ (((L, pc2, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc2 stk a e x h)) ∗ ⌜vl_prog L = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L)%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h)⌝ ∗ ⌜handler (vl_prog L) SWITCH (St pc0 stk a e x h) (St pc2 stk a e x h)⌝.

  (* Specifications for function [rocq_accumulate_small]. *)
  Definition type_of_rocq_accumulate_small  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((Z.of_nat n) @ (int (u64))), ((Z.of_nat n + x + 1) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜n = length (env_fields h e)⌝ ∗ ⌜∃ be benv, e = WPtr be ∧ h !! be = Some benv⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ ⌜Z.of_nat (length (env_fields h e)) + x + 1 ≤ Max_young_wosize⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (Z.to_nat (x + 1)) stk) 0)).

  (* Specifications for function [rocq_accumulate_shr]. *)
  Definition type_of_rocq_accumulate_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((Z.of_nat n) @ (int (u64))), ((Z.of_nat n + x + 1) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜n = length (env_fields h e)⌝ ∗ ⌜∃ be benv, e = WPtr be ∧ h !! be = Some benv⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (Z.to_nat (x + 1)) stk) 0)).

  (* Specifications for function [rocq_accumulate_fill]. *)
  Definition type_of_rocq_accumulate_fill  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((Z.of_nat n) @ (int (u64))), ((Z.of_nat n + x + 1) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜n = length (env_fields h e)⌝ ∗ ⌜∃ be benv, e = WPtr be ∧ h !! be = Some benv⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ ⌜h2 !! wptr_blk e = h !! wptr_blk e⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (Z.of_nat (length (env_fields h e)) + x + 1) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  (env_fields h e `at_type` vmword (vmlay_set_addr L A))%I (take (Z.to_nat (x + 1)) stk) 0)).

  (* Specifications for function [step_ACCUMULATE]. *)
  Definition type_of_step_ACCUMULATE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ be benv c e' x' rest, e = WPtr be ∧ h !! be = Some benv ∧ 0 ≤ x ∧                  drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, pc2, e2, x2, h2) : (gmap blk loc) * blk * Z * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (Z.to_nat (x + 1) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (env_fields h e ++ take (Z.to_nat (x + 1)) stk)]> h2))) ∗ ⌜vl_prog (vmlay_set_addr L A) = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜∃ rest, drop (Z.to_nat (x + 1)) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler (vl_prog L) ACCUMULATE (St pc0 stk a e x h2)                  (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2                     (<[b := Block Closure_tag (env_fields h e ++ take (Z.to_nat (x + 1)) stk)]> h2))⌝.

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
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n⌝)
      → ∃ n : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, stk, WInt n, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (stk) (WInt n) e x h)) ∗ ⌜handler_x (vl_prog L) CONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (stk) (WInt n) e x h)⌝.

  (* Specifications for function [step_PUSHCONSTINT]. *)
  Definition type_of_step_PUSHCONSTINT  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ n : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, a :: stk, WInt n, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) (WInt n) e x h)) ∗ ⌜handler_x (vl_prog L) PUSHCONSTINT (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) (WInt n) e x h)⌝.

  (* Specifications for function [step_ENVACC0]. *)
  Definition type_of_step_ENVACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 2 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 2%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC0 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC0]. *)
  Definition type_of_step_PUSHENVACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 2 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 2%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC0 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC1]. *)
  Definition type_of_step_ENVACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 3 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 3%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC1 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC1]. *)
  Definition type_of_step_PUSHENVACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 3 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 3%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC2]. *)
  Definition type_of_step_ENVACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 4 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 4%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC2 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC2]. *)
  Definition type_of_step_PUSHENVACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 4 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 4%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC2 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC3]. *)
  Definition type_of_step_ENVACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 5 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (stk) w e x h)) ∗ ⌜env_fields h e !! 5%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC3 (St pc0 stk a e x h) (St pc0 (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC3]. *)
  Definition type_of_step_PUSHENVACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + 5 < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜env_fields h e !! 5%nat = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC3 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_ENVACC]. *)
  Definition type_of_step_ENVACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (stk) w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h e !! Z.to_nat (2 + n) = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENVACC (St pc0 stk a e x h) (St (pc0 + 1) (stk) w e x h)⌝.

  (* Specifications for function [step_PUSHENVACC]. *)
  Definition type_of_step_PUSHENVACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + 2 + n) < length bl.(blk_fields))%nat ∧ 2 + n < 2 ^ 31⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h e !! Z.to_nat (2 + n) = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_GETFIELD0]. *)
  Definition type_of_step_GETFIELD0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ (0 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜env_fields h a !! 0%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) GETFIELD0 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_GETFIELD1]. *)
  Definition type_of_step_GETFIELD1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ b bl, a = WPtr b ∧ h !! b = Some bl ∧ (1 < length bl.(blk_fields))%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜env_fields h a !! 1%nat = Some w⌝ ∗ ⌜handler_x (vl_prog L) GETFIELD1 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_GETFIELD]. *)
  Definition type_of_step_GETFIELD  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h a !! Z.to_nat n = Some w⌝ ∗ ⌜handler_x (vl_prog L) GETFIELD (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_POP]. *)
  Definition type_of_step_POP  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat⌝)
      → ∃ n : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, drop (Z.to_nat n) stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (drop (Z.to_nat n) stk) a e x h)) ∗ ⌜handler_x (vl_prog L) POP (St pc0 stk a e x h) (St (pc0 + 1) (drop (Z.to_nat n) stk) a e x h)⌝.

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
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 1 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜(a :: stk) !! Z.to_nat n = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACC (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_PUSH_RETADDR]. *)
  Definition type_of_step_PUSH_RETADDR  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ ofs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some ofs ∧                  0 ≤ pc0 + ofs ≤ length (vl_prog L) ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ ofs : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some ofs⌝ ∗ (p ◁ₗ (((L, pc0 + 1, WRet (pc0 + ofs) :: e :: WInt x :: stk, a, e, 0)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)) ∗ ⌜handler_x (vl_prog L) PUSH_RETADDR (St pc0 stk a e x h) (St (pc0 + 1) (WRet (pc0 + ofs) :: e :: WInt x :: stk) a e 0 h)⌝.

  (* Specifications for function [step_APPTERM1]. *)
  Definition type_of_step_APPTERM1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 rest b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧                  stk = w1 :: rest ∧ (1 ≤ Z.to_nat slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 1 stk ++ drop (Z.to_nat slot) stk, a, a, x + 0)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 1 stk ++ drop (Z.to_nat slot) stk) a a (x + 0) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM1 (St pc0 stk a e x h) (St pc2 (take 1 stk ++ drop (Z.to_nat slot) stk) a a (x + 0) h)⌝.

  (* Specifications for function [step_APPTERM2]. *)
  Definition type_of_step_APPTERM2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 w2 rest b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧                  stk = w1 :: w2 :: rest ∧ (2 ≤ Z.to_nat slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 2 stk ++ drop (Z.to_nat slot) stk, a, a, x + 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 2 stk ++ drop (Z.to_nat slot) stk) a a (x + 1) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM2 (St pc0 stk a e x h) (St pc2 (take 2 stk ++ drop (Z.to_nat slot) stk) a a (x + 1) h)⌝.

  (* Specifications for function [step_APPTERM3]. *)
  Definition type_of_step_APPTERM3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ slot w1 w2 w3 rest b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some slot ∧                  stk = w1 :: w2 :: w3 :: rest ∧ (3 ≤ Z.to_nat slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (slot, pc2) : Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take 3 stk ++ drop (Z.to_nat slot) stk, a, a, x + 2)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take 3 stk ++ drop (Z.to_nat slot) stk) a a (x + 2) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM3 (St pc0 stk a e x h) (St pc2 (take 3 stk ++ drop (Z.to_nat slot) stk) a a (x + 2) h)⌝.

  (* Specifications for function [step_PUSHACCMANY]. *)
  Definition type_of_step_PUSHACCMANY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ first size, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some first ∧                  vl_prog L !! Z.to_nat (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧                  (Z.to_nat first ≤ length stk)%nat ∧ first + size ≤ 2 ^ 31⌝ ∗ ⌜(length (pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 2, pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk) w e x h)) ∗ ⌜pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk !! Z.to_nat (vl_prog L !!! Z.to_nat pc0) = Some w⌝ ∗ ⌜handler_x (vl_prog L) PUSHACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (pushaccmany_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) a stk) w e x h)⌝.

  (* Specifications for function [step_APPTERM]. *)
  Definition type_of_step_APPTERM  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ nargs slot b k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nargs ∧                  vl_prog L !! Z.to_nat (pc0 + 1) = Some slot ∧ 0 ≤ nargs ≤ slot ∧ (Z.to_nat slot ≤ length stk)%nat ∧                  a = ptr_word b k ∧ 0 ≤ k ∧ h !! b = Some bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (nargs, slot, pc2) : Z * Z * Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some nargs⌝ ∗ ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some slot⌝ ∗ (p ◁ₗ (((L, pc2, take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk, a, a, x + nargs - 1)) @ (vm_state))) ∗ (vm_mem L (St pc2 (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) a a (x + nargs - 1) h)) ∗ ⌜closure_code (St pc0 stk a e x h) a = Some pc2⌝ ∗ ⌜handler_x (vl_prog L) APPTERM (St pc0 stk a e x h) (St pc2 (take (Z.to_nat nargs) stk ++ drop (Z.to_nat slot) stk) a a (x + nargs - 1) h)⌝.

  (* Specifications for function [step_RESTART]. *)
  Definition type_of_step_RESTART  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be bl, e = WPtr be ∧ h !! be = Some bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max⌝)
      → ∃ (L2, e2, x2) : vmlay * word * Z, (void); (p ◁ₗ (((L2, pc0, drop 3 (env_fields h e) ++ stk, a, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (drop 3 (env_fields h e) ++ stk) + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜env_fields h e !! 2%nat = Some e2⌝ ∗ ⌜x2 = (x + (Z.of_nat (length (env_fields h e)) - 3))%Z⌝ ∗ ⌜handler_x (vl_prog L) RESTART (St pc0 stk a e x h) (St pc0 (drop 3 (env_fields h e) ++ stk) a e2 x2 h)⌝.

  (* Specifications for function [step_PUSHFIELDS]. *)
  Definition type_of_step_PUSHFIELDS  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n ≤ length bl.(blk_fields))%nat⌝ ∗ ⌜(length (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0 + 1, take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) a e x h)) ∗ ⌜handler_x (vl_prog L) PUSHFIELDS (St pc0 stk a e x h) (St (pc0 + 1) (take (Z.to_nat (vl_prog L !!! Z.to_nat pc0)) (env_fields h a) ++ stk) a e x h)⌝.

  (* Specifications for function [step_GETGLOBAL]. *)
  Definition type_of_step_GETGLOBAL  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h (ir_gdata (vl_gdp L)) !! Z.to_nat n = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) GETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_PUSHGETGLOBAL]. *)
  Definition type_of_step_PUSHGETGLOBAL  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  ir_gdata (vl_gdp L) = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜env_fields h (ir_gdata (vl_gdp L)) !! Z.to_nat n = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHGETGLOBAL (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [step_BRANCH]. *)
  Definition type_of_step_BRANCH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ ofs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some ofs ∧ 0 ≤ pc0 + ofs ≤ Z.of_nat (length (vl_prog L))⌝)
      → ∃ ofs : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some ofs⌝ ∗ (p ◁ₗ (((L, pc0 + ofs, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + ofs) stk a e x h)) ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) BRANCH (St pc0 stk a e x h) (St (pc0 + ofs) stk a e x h)⌝.

  (* Specifications for function [step_ENSURESTACKCAPACITY]. *)
  Definition type_of_step_ENSURESTACKCAPACITY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n⌝)
      → ∃ (L2, sz) : vmlay * Z, (void); (p ◁ₗ (((L2, pc0 + 1, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + 1) stk a e x h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some sz⌝ ∗ ⌜(length stk + Z.to_nat sz + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) ENSURESTACKCAPACITY (St pc0 stk a e x h) (St (pc0 + 1) stk a e x h)⌝.

  (* Specifications for function [step_PUSHENVACCMANY]. *)
  Definition type_of_step_PUSHENVACCMANY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ first size be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some first ∧                  vl_prog L !! Z.to_nat (pc0 + 1) = Some size ∧ 0 ≤ first ∧ 1 ≤ size ∧ first + size + 2 ≤ 2 ^ 31 ∧                  e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat⌝ ∗ ⌜(length stk + Z.to_nat (vl_prog L !!! Z.to_nat (pc0 + 1)) + 3 ≤ vl_cap L)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0 + 2, penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 2) (penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk) w e x h)) ∗ ⌜env_fields h e !! Z.to_nat (2 + vl_prog L !!! Z.to_nat pc0) = Some w⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHENVACCMANY (St pc0 stk a e x h) (St (pc0 + 2) (penv_stk (vl_prog L !!! Z.to_nat pc0) (vl_prog L !!! Z.to_nat (pc0 + 1)) (env_fields h e) a stk) w e x h)⌝.

  (* Specifications for function [rocq_makeswitchblock_save_small]. *)
  Definition type_of_rocq_makeswitchblock_save_small  :=
    fn(∀ (L, pc0, an, w, rest, c, e, x, h, p, sz) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, an :: w :: rest, c, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 (an :: w :: rest) c e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 < sz ≤ Max_young_wosize⌝ ∗ ⌜sz + 5 ≤ 2 ^ 31⌝ ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat⌝ ∗ ⌜(2 ≤ stack_free L (an :: w :: rest))%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))))
      → ∃ (A, bs, h1, saved) : (gmap blk loc) * blk * (gmap blk block) * (list word), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr bs, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr bs) e x h1)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜h1 !! bs = None⌝ ∗ ⌜bs ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bs) sz Default_tag) ∗ (addr_of (vmlay_set_addr L A) bs ◁ₗ array value_ly (saved `at_type` vmword (vmlay_set_addr L A))) ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) rest)⌝.

  (* Specifications for function [rocq_makeswitchblock_save_shr]. *)
  Definition type_of_rocq_makeswitchblock_save_shr  :=
    fn(∀ (L, pc0, an, w, rest, c, e, x, h, p, sz) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, an :: w :: rest, c, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 (an :: w :: rest) c e x h)) ∗ (vm_state_ptr p) ∗ ⌜Max_young_wosize < sz⌝ ∗ ⌜sz + 5 ≤ 2 ^ 31⌝ ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))))
      → ∃ (A, bs, h1, saved) : (gmap blk loc) * blk * (gmap blk block) * (list word), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, an :: w :: rest, WPtr bs, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (an :: w :: rest) (WPtr bs) e x h1)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1⌝ ∗ ⌜h1 !! bs = None⌝ ∗ ⌜bs ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bs) sz Default_tag) ∗ (addr_of (vmlay_set_addr L A) bs ◁ₗ array value_ly (saved `at_type` vmword (vmlay_set_addr L A))) ∗ ⌜∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) rest)⌝.

  (* Specifications for function [rocq_makeswitchblock_save]. *)
  Definition type_of_rocq_makeswitchblock_save  :=
    fn(∀ (L, pc0, an, w, rest, c, e, x, h, p, sz) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, an :: w :: rest, c, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 (an :: w :: rest) c e x h)) ∗ (vm_state_ptr p) ∗ ⌜sz + 5 ≤ 2 ^ 31⌝ ∗ ⌜0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat⌝ ∗ ⌜(2 ≤ stack_free L (an :: w :: rest))%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝)
      → ∃ (L2, sv, H1, saved, A, bs, h1) : vmlay * word * (gmap blk block) * (list word) * (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ ⌜sv = if bool_decide (sz = 0) then WAtom 0 else WPtr bs⌝ ∗ ⌜L2 = if bool_decide (sz = 0) then L else vmlay_set_addr L A⌝ ∗ ⌜H1 = if bool_decide (sz = 0) then h else <[bs := Block Default_tag saved]> h1⌝ ∗ (p ◁ₗ (((L2, pc0, an :: w :: rest, sv, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 (an :: w :: rest) sv e x H1)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜sz = 0 → sv = WAtom 0 ∧ H1 = h⌝ ∗ ⌜0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                  (saved_ofs f1 + Z.to_nat sz ≤ length rest)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) rest) ∧                  ∃ bs h1, sv = WPtr bs ∧ collect (c :: e :: an :: w :: rest ++ ir_list (vl_gdp L)) h h1 ∧ h1 !! bs = None ∧                    H1 = <[bs := Block Default_tag saved]> h1⌝.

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
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((x + 4) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ ⌜x + 4 ≤ Max_young_wosize⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]                  (take (Z.to_nat (x + 1)) stk) 0)).

  (* Specifications for function [rocq_makeaccu_shr]. *)
  Definition type_of_rocq_makeaccu_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((x + 4) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗ ⌜Max_young_wosize < x + 4⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]                  (take (Z.to_nat (x + 1)) stk) 0)).

  (* Specifications for function [rocq_makeaccu_fill]. *)
  Definition type_of_rocq_makeaccu_fill  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), ((x + 4) @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat⌝ ∗ ⌜0 ≤ x⌝ ∗ ⌜(Z.to_nat (x + 1) ≤ length stk)%nat⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, drop (Z.to_nat (x + 1)) stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat (x + 1)) stk) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) (x + 4) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly (blk_tys (vmlay_set_addr L A)                  [uninit value_ly; uninit value_ly; makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 @ vmword (vmlay_set_addr L A)]                  (take (Z.to_nat (x + 1)) stk) 0)).

  (* Specifications for function [step_MAKEACCU]. *)
  Definition type_of_step_MAKEACCU  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n ba abl c e' x' rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  ir_atoms (vl_gdp L) = WPtr ba ∧ h !! ba = Some abl ∧ (Z.to_nat n < length abl.(blk_fields))%nat ∧                  0 ≤ x ≤ tagged_max ∧ drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (A, b, pc2, e2, x2, h2) : (gmap blk loc) * blk * Z * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (Z.to_nat (x + 1) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (Z.to_nat (x + 1)) stk)]> h2))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog (vmlay_set_addr L A) = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap (vmlay_set_addr L A))%nat⌝ ∗ ⌜rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h2)⌝ ∗ ⌜∃ rest, drop (Z.to_nat (x + 1)) stk = WRet pc2 :: e2 :: WInt x2 :: rest⌝ ∗ ⌜handler_y (vl_prog L) acc (vl_gdp L) MAKEACCU (St pc0 stk a e x h2)                  (St pc2 (drop (Z.to_nat (x + 1) + 3) stk) (WPtr b) e2 x2                     (<[b := Block Closure_tag (WCode acc :: WInt 2 :: makeaccu_atom (vl_prog L) (vl_gdp L) h pc0 :: take (Z.to_nat (x + 1)) stk)]> h2))⌝.

  (* Specifications for function [rocq_proj_default]. *)
  Definition type_of_rocq_proj_default  :=
    fn(∀ (L, pc0, w, stk, aw, e, x, h, p, n, acc, c0, n0) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, w :: stk, aw, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (w :: stk) aw e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜(2 ≤ stack_free L (w :: stk))%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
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
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ h !! be = Some bl ∧ 0 ≤ k - 3 ∧ k < Z.of_nat (length bl.(blk_fields))⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE1 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_PUSHOFFSETCLOSURE1]. *)
  Definition type_of_step_PUSHOFFSETCLOSURE1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ be k bl, e = ptr_word be k ∧ h !! be = Some bl ∧ 0 ≤ k - 3 ∧ k < Z.of_nat (length bl.(blk_fields))⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ w : word, (void); (p ◁ₗ (((L, pc0, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) w e x h)) ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE1 (St pc0 stk a e x h) (St pc0 (a :: stk) w e x h)⌝.

  (* Specifications for function [step_OFFSETCLOSURE]. *)
  Definition type_of_step_OFFSETCLOSURE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ - 2 ^ 31 < 3 * n < 2 ^ 31 ∧                  e = ptr_word be k ∧ h !! be = Some bl ∧ 0 ≤ k < Z.of_nat (length bl.(blk_fields)) ∧                  0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields))⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3 * n)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) OFFSETCLOSURE (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_PUSHOFFSETCLOSURE]. *)
  Definition type_of_step_PUSHOFFSETCLOSURE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n be k bl, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ - 2 ^ 31 < 3 * n < 2 ^ 31 ∧                  e = ptr_word be k ∧ h !! be = Some bl ∧ 0 ≤ k < Z.of_nat (length bl.(blk_fields)) ∧                  0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields))⌝ ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ (n, w) : Z * word, (void); (p ◁ₗ (((L, pc0 + 1, a :: stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (a :: stk) w e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜∃ be k, e = ptr_word be k ∧ w = ptr_word be (k - 3 * n)⌝ ∗ ⌜∀ acc, handler_y (vl_prog L) acc (vl_gdp L) PUSHOFFSETCLOSURE (St pc0 stk a e x h) (St (pc0 + 1) (a :: stk) w e x h)⌝.

  (* Specifications for function [rocq_grabrec_partial]. *)
  Definition type_of_rocq_grabrec_partial  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ x ≤ tagged_max⌝ ∗ ⌜3 ≤ pc0 ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, b, h2, pc2, e2, x2) : (gmap blk loc) * blk * (gmap blk block) * Z * word * Z, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (Z.to_nat (1 + x) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (Z.to_nat (1 + x) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (WCode (pc0 - 3) :: WInt 2 :: e :: take (Z.to_nat (1 + x)) stk)]> h2))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜drop (Z.to_nat (1 + x)) stk = WRet pc2 :: e2 :: WInt x2 :: drop (Z.to_nat (1 + x) + 3) stk⌝.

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
    fn(∀ (L, pc0, stk, a, e, x, h, p, sz, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (sz @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜3 ≤ sz⌝ ∗ ⌜(Z.to_nat (sz - 3) ≤ length stk)%nat⌝ ∗ ⌜∃ c e' x' rest, drop (Z.to_nat (sz - 3)) stk = WRet c :: e' :: WInt x' :: rest⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (A, b, h2, pc2, e2, x2) : (gmap blk loc) * blk * (gmap blk block) * Z * word * Z, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc2, drop (Z.to_nat (sz - 3) + 3) stk, WPtr b, e2, x2)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc2 (drop (Z.to_nat (sz - 3) + 3) stk) (WPtr b) e2 x2                  (<[b := Block Closure_tag (WCode acc :: WInt 2 :: a :: take (Z.to_nat (sz - 3)) stk)]> h2))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜drop (Z.to_nat (sz - 3)) stk = WRet pc2 :: e2 :: WInt x2 :: drop (Z.to_nat (sz - 3) + 3) stk⌝.

  (* Specifications for function [rocq_grabrec_env]. *)
  Definition type_of_rocq_grabrec_env  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜pc0 + 1 ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ be k bl info, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧                  bl.(blk_fields) !! Z.to_nat (k + 1) = Some (WInt info) ∧ - 2 ^ 31 + 2 ≤ info < 2 ^ 31 ∧                  0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields))⌝)
      → ∃ e2 : word, (void); (p ◁ₗ (((L, pc0 + 1, stk, a, e2, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk a e2 x h)) ∗ ⌜∃ be k bl info, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧                  bl.(blk_fields) !! Z.to_nat (k + 1) = Some (WInt info) ∧ - 2 ^ 31 + 2 ≤ info < 2 ^ 31 ∧                  0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields)) ∧ e2 = ptr_word be (k + info - 2)⌝.

  (* Specifications for function [rocq_grabrec_accumulator]. *)
  Definition type_of_rocq_grabrec_accumulator  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, rp, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (rp @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜1 ≤ pc0⌝ ∗ ⌜vl_prog L !! Z.to_nat (pc0 - 1) = Some rp⌝ ∗ ⌜0 ≤ rp ≤ x⌝ ∗ ⌜rp + 3 < 2 ^ 31⌝ ∗ ⌜0 ≤ x ≤ tagged_max⌝ ∗ ⌜∃ w, stk !! Z.to_nat rp = Some w ∧ is_accu_word h w = Some true⌝ ∗ ⌜∃ c e' x' stk3, drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: stk3⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1, rtc (gc_step_full (vl_gdp L)) (St (pc0 - 1) stk a e x h) (St (pc0 - 1) stk a e x h1) ∧                  handler_y (vl_prog L) acc (vl_gdp L) GRABREC (St (pc0 - 1) stk a e x h1) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_GRABREC]. *)
  Definition type_of_step_GRABREC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ rp, 2 ≤ pc0 ∧ pc0 + 2 ≤ Z.of_nat (length (vl_prog L)) ∧ vl_prog L !! Z.to_nat pc0 = Some rp ∧                  rp + 3 < 2 ^ 31 ∧ 0 ≤ x ≤ tagged_max ∧ grabrec_pre h stk e x rp⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧                  handler_y (vl_prog L) acc (vl_gdp L) GRABREC (St pc0 stk a e x h1) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [rocq_closurerec_types]. *)
  Definition type_of_rocq_closurerec_types  :=
    fn(∀ (L, pc0, stk, a, e, x, h, ps, nf) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (ps @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr ps) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, bt, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr ps) ∗ (ps ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr bt, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bt) e x                  (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (Z.to_nat nf))]> h2))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! bt = None⌝.

  (* Specifications for function [rocq_closurerec_alloc]. *)
  Definition type_of_rocq_closurerec_alloc  :=
    fn(∀ (L, pc0, w, stk, a, e, x, h, ps, nf, nv) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (ps @ (&own (((L, pc0, w :: stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))); (vm_mem L (St pc0 (w :: stk) a e x h)) ∗ (vm_state_ptr ps) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(2 ≤ stack_free L (w :: stk))%nat⌝)
      → ∃ (A, bc, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr ps) ∗ (ps ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ ⌜collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! bc = None⌝ ∗ ⌜bc ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly                  (crec_tys (vmlay_set_addr L A) (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) 0 stk 0 (Z.to_nat nv) w)).

  (* Specifications for function [rocq_closurerec_funs]. *)
  Definition type_of_rocq_closurerec_funs  :=
    fn(∀ (L, A, bc, h2, pc0, w, stk, e, x, ps, nf, nv, o) : vmlay * (gmap blk loc) * blk * (gmap blk block) * Z * word * (list word) * word * Z * loc * Z * Z * Z; (ps @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ o) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (o) (Z.to_nat (nf * 3 + nv))))); (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                   (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) 0 stk 0 (Z.to_nat nv) w)) ∗ ⌜o = 0⌝ ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag))
      → ∃ () : (), ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ (3 * nf - 1)) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (3 * nf - 1) (Z.to_nat (nf * 3 + nv))))); (ps ◁ₗ (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ (block_hdr (addr_of (vmlay_set_addr L A) bc) (nf * 3 + nv) Closure_tag) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                  (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (3 * Z.to_nat nf - 1) stk 0 (Z.to_nat nv) w)).

  (* Specifications for function [rocq_closurerec_fvs]. *)
  Definition type_of_rocq_closurerec_fvs  :=
    fn(∀ (L, A, bc, h2, pc0, w, stk, e, x, ps, o, n, nf, nv) : vmlay * (gmap blk loc) * blk * (gmap blk block) * Z * word * (list word) * word * Z * loc * Z * nat * Z * Z; (ps @ (&own (((vmlay_set_addr L A, pc0, stk, WPtr bc, e, x)) @ (vm_state)))), ((addr_of (vmlay_set_addr L A) bc offset{value_ly}ₗ o) @ (&own (array_ptr (value_ly) (addr_of (vmlay_set_addr L A) bc) (o) (n)))), (nf @ (int (i32))), (nv @ (int (i32))); ⌜o = 3 * nf - 1⌝ ∗ ⌜n = Z.to_nat (nf * 3 + nv)⌝ ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk (WPtr bc) e x h2)) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                   (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (3 * Z.to_nat nf - 1) stk 0 (Z.to_nat nv) w)))
      → ∃ () : (), (void); (ps ◁ₗ (((vmlay_set_addr L A, pc0, drop (Z.to_nat nv) stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (drop (Z.to_nat nv) stk) (WPtr bc) e x h2)) ∗ (addr_of (vmlay_set_addr L A) bc ◁ₗ array value_ly (crec_tys (vmlay_set_addr L A)                  (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (3 * Z.to_nat nf - 1) stk (Z.to_nat nv) (Z.to_nat nv) w)).

  (* Specifications for function [rocq_closurerec_block]. *)
  Definition type_of_rocq_closurerec_block  :=
    fn(∀ (L, pc0, w, stk, a, e, x, h, ps, nf, nv, st) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (ps @ (&own (((L, pc0, w :: stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (st @ (int (i32))); (vm_mem L (St pc0 (w :: stk) a e x h)) ∗ (vm_state_ptr ps) ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜0 ≤ st < nf⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(2 ≤ stack_free L (w :: stk))%nat⌝)
      → ∃ (A, bc, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr ps) ∗ (ps ◁ₗ (((vmlay_set_addr L A, pc0 + nf, drop (Z.to_nat nv) stk, ptr_word bc (st * 3), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + nf) (drop (Z.to_nat nv) stk) (ptr_word bc (st * 3)) e x                  (<[bc := Block Closure_tag (rec_funs (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) ++                     take (Z.to_nat nv) stk ++ [w])]> h2))) ∗ ⌜collect (a :: e :: (w :: stk) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! bc = None⌝.

  (* Specifications for function [rocq_closurerec_rest]. *)
  Definition type_of_rocq_closurerec_rest  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nf, nv, st) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (st @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜0 ≤ st < nf⌝ ∗ ⌜nf * 3 + nv < 2 ^ 31⌝ ∗ ⌜(Z.to_nat (pc0 + 2 * nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat →                   0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L)) ∧                   0 ≤ lbl_at (vl_prog L) (pc0 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (A, bt, A2, bc, h3, H) : (gmap blk loc) * blk * (gmap blk loc) * blk * (gmap blk block) * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr (vmlay_set_addr L A) A2, pc0 + nf + nf, drop (Z.to_nat nv) stk, ptr_word bc (st * 3), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr (vmlay_set_addr L A) A2) (St (pc0 + nf + nf) (drop (Z.to_nat nv) stk) (ptr_word bc (st * 3)) e x H)) ∗ ⌜H = <[bc := Block Closure_tag (rec_funs (lbls_at (vl_prog L) (pc0 + nf) (Z.to_nat nf)) ++                     take (Z.to_nat nv) stk ++ [WPtr bt])]> h3⌝ ∗ ⌜∃ h2, collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧                  collect (WPtr bt :: e :: (WPtr bt :: stk) ++ ir_list (vl_gdp L))                    (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (Z.to_nat nf))]> h2) h3⌝ ∗ ⌜h3 !! bc = None⌝.

  (* Specifications for function [step_CLOSUREREC]. *)
  Definition type_of_step_CLOSUREREC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ nf nv st, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nf ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some nv ∧                  vl_prog L !! Z.to_nat (pc0 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf * 3 + nv < 2 ^ 31 ∧                  (Z.to_nat (pc0 + 3 + 2 * nf) ≤ length (vl_prog L))%nat ∧                  (Z.to_nat nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧                  ∀ j, (j < Z.to_nat nf)%nat →                    0 ≤ lbl_at (vl_prog L) (pc0 + 3) j ≤ Z.of_nat (length (vl_prog L)) ∧                    0 ≤ lbl_at (vl_prog L) (pc0 + 3 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(4 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1, rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧                  ∀ acc, handler_y (vl_prog L) acc (vl_gdp L) CLOSUREREC (St pc0 stk a e x h1) (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [step_SETFIELD]. *)
  Definition type_of_step_SETFIELD  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ n b bl w rest, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr b ∧ h !! b = Some bl ∧ (Z.to_nat n < length bl.(blk_fields))%nat ∧ stk = w :: rest⌝)
      → ∃ n : Z, (void); ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ (p ◁ₗ (((L, pc0 + 1, drop 1 stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))) ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) SETFIELD (St pc0 stk a e x h)                  (St (pc0 + 1) (drop 1 stk) a e x (setfield_heap h a n (default (WInt 0) (head stk))))⌝.

  (* Specifications for function [rocq_closurecofix_accu]. *)
  Definition type_of_rocq_closurecofix_accu  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜(3 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, WPtr b :: stk, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (WPtr b :: stk) (WPtr b) e x (<[b := cofix_accu0 acc]> h2))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_closurecofix_accus]. *)
  Definition type_of_rocq_closurecofix_accus  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nf, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ nf⌝ ∗ ⌜(Z.to_nat nf + 2 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, bas, aw, H) : vmlay * (list blk) * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, (WPtr <$> bas) ++ stk, aw, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 ((WPtr <$> bas) ++ stk) aw e x H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_stk L2 = vl_stk L⌝ ∗ ⌜length bas = Z.to_nat nf⌝ ∗ ⌜accus_inv acc (e :: stk ++ ir_list (vl_gdp L)) h bas H⌝.

  (* Specifications for function [rocq_closurecofix_small]. *)
  Definition type_of_rocq_closurecofix_small  :=
    fn(∀ (L, pc0, ws1, w, ws2, a, e, x, h, p, nf, nv, sz) : vmlay * Z * (list word) * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (p @ (&own (((L, pc0, ws1 ++ w :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))); (vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ ⌜nf = Z.of_nat (length ws1)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(Z.to_nat nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜sz ≤ Max_young_wosize⌝ ∗ ⌜(2 ≤ stack_free L (ws1 ++ w :: ws2))%nat⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (Z.to_nat nv) ws2 ++ [w]) 0)).

  (* Specifications for function [rocq_closurecofix_shr]. *)
  Definition type_of_rocq_closurecofix_shr  :=
    fn(∀ (L, pc0, ws1, w, ws2, a, e, x, h, p, nf, nv, sz) : vmlay * Z * (list word) * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z; (p @ (&own (((L, pc0, ws1 ++ w :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))); (vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ ⌜nf = Z.of_nat (length ws1)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(Z.to_nat nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜Max_young_wosize < sz⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x h2)) ∗ ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) sz Closure_tag) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ array value_ly                  (blk_tys (vmlay_set_addr L A) [uninit value_ly; uninit value_ly] (ws1 ++ take (Z.to_nat nv) ws2 ++ [w]) 0)).

  (* Specifications for function [rocq_closurecofix_clos]. *)
  Definition type_of_rocq_closurecofix_clos  :=
    fn(∀ (L, pc0, ws1, w, ws2, a, e, x, h, p, nf, nv, sz, i) : vmlay * Z * (list word) * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z; (p @ (&own (((L, pc0, ws1 ++ w :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))), (i @ (int (i32))); (vm_mem L (St pc0 (ws1 ++ w :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ ⌜nf = Z.of_nat (length ws1)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(Z.to_nat nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜(2 ≤ stack_free L (ws1 ++ w :: ws2))%nat⌝ ∗ ⌜0 ≤ i < nf⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝)
      → ∃ (A, b, h2) : (gmap blk loc) * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((vmlay_set_addr L A, pc0, ws1 ++ w :: ws2, WPtr b, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 (ws1 ++ w :: ws2) (WPtr b) e x                  (<[b := Block Closure_tag (WCode (lbl_at (vl_prog L) pc0 (Z.to_nat i)) :: WInt 2 ::                     ws1 ++ take (Z.to_nat nv) ws2 ++ [w])]> h2))) ∗ ⌜collect (a :: e :: (ws1 ++ w :: ws2) ++ ir_list (vl_gdp L)) h h2⌝ ∗ ⌜h2 !! b = None⌝.

  (* Specifications for function [rocq_closurecofix_fun]. *)
  Definition type_of_rocq_closurecofix_fun  :=
    fn(∀ (L, pc0, bas, bt, ws2, a, e, x, h, p, nf, nv, sz, i, acc, c0, n0) : vmlay * Z * (list blk) * blk * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z * Z * loc * nat; (p @ (&own (((L, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))), (i @ (int (i32))); (vm_mem L (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝ ∗ ⌜nf = Z.of_nat (length bas)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(Z.to_nat nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜(2 ≤ stack_free L ((WPtr <$> bas) ++ WPtr bt :: ws2))%nat⌝ ∗ ⌜0 ≤ i < nf⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ h0, funs_inv acc (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (take (Z.to_nat nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) h0 (Z.to_nat i) h⌝)
      → ∃ (L2, bf, bx, h3, ba) : vmlay * blk * blk * (gmap blk block) * blk, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, WPtr bf, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) (WPtr bf) e x                  (setfield_heap (<[bx := Block Atom_cofix_tag [WPtr bf]]> h3) (WPtr ba) 2 (WPtr bx)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_stk L2 = vl_stk L⌝ ∗ ⌜bas !! Z.to_nat i = Some ba⌝ ∗ ⌜funs_imp acc (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (take (Z.to_nat nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) (Z.to_nat i) h (S (Z.to_nat i))                    (setfield_heap (<[bx := Block Atom_cofix_tag [WPtr bf]]> h3) (WPtr ba) 2 (WPtr bx))⌝.

  (* Specifications for function [rocq_closurecofix_funs]. *)
  Definition type_of_rocq_closurecofix_funs  :=
    fn(∀ (L, pc0, bas, bt, ws2, a, e, x, h, p, nf, nv, sz, acc, c0, n0) : vmlay * Z * (list blk) * blk * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z * loc * nat; (p @ (&own (((L, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (sz @ (int (i32))); (vm_mem L (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) a e x h)) ∗ (vm_state_ptr p) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝ ∗ ⌜nf = Z.of_nat (length bas)⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜(Z.to_nat nv ≤ length ws2)%nat⌝ ∗ ⌜sz = (nf + nv + 3)%Z⌝ ∗ ⌜sz ≤ max_int i32⌝ ∗ ⌜(2 ≤ stack_free L ((WPtr <$> bas) ++ WPtr bt :: ws2))%nat⌝ ∗ ⌜0 ≤ pc0⌝ ∗ ⌜(Z.to_nat (pc0 + nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat → 0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜∃ h0, funs_inv acc (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (take (Z.to_nat nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) h0 0 h⌝)
      → ∃ (L2, aw, H) : vmlay * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0, (WPtr <$> bas) ++ WPtr bt :: ws2, aw, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 ((WPtr <$> bas) ++ WPtr bt :: ws2) aw e x H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_stk L2 = vl_stk L⌝ ∗ ⌜funs_imp acc (lbls_at (vl_prog L) pc0 (Z.to_nat nf)) (take (Z.to_nat nv) ws2) bt bas                  (e :: (WPtr bt :: ws2) ++ ir_list (vl_gdp L)) 0 h (Z.to_nat nf) H⌝.

  (* Specifications for function [rocq_closurecofix_rest]. *)
  Definition type_of_rocq_closurecofix_rest  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, nf, nv, st, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z * Z * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (nf @ (int (i32))), (nv @ (int (i32))), (st @ (int (i32))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜0 < nf⌝ ∗ ⌜0 ≤ nv⌝ ∗ ⌜0 ≤ st < nf⌝ ∗ ⌜nf + nv + 3 < 2 ^ 31⌝ ∗ ⌜(Z.to_nat (pc0 + 2 * nf) ≤ length (vl_prog L))%nat⌝ ∗ ⌜(Z.to_nat nv ≤ length stk)%nat⌝ ∗ ⌜∀ j, (j < Z.to_nat nf)%nat →                   0 ≤ lbl_at (vl_prog L) pc0 j ≤ Z.of_nat (length (vl_prog L)) ∧                   0 ≤ lbl_at (vl_prog L) (pc0 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ ⌜(Z.to_nat nf + 7 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, stk2, H, ba) : vmlay * (list word) * (gmap blk block) * blk, (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0 + nf + nf, stk2, WPtr ba, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + nf + nf) stk2 (WPtr ba) e x H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜vl_cap L2 = vl_cap L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜stk2 = drop (Z.to_nat nv) stk⌝ ∗ ⌜∃ bt bas h2, collect (a :: e :: stk ++ ir_list (vl_gdp L)) h h2 ∧ h2 !! bt = None ∧                  length bas = Z.to_nat nf ∧ bas !! Z.to_nat st = Some ba ∧                  funs_inv acc (lbls_at (vl_prog L) (pc0 + nf) (Z.to_nat nf)) (take (Z.to_nat nv) stk) bt bas                    (e :: (WPtr bt :: stk) ++ ir_list (vl_gdp L))                    (<[bt := Block Abstract_tag (WCode <$> lbls_at (vl_prog L) pc0 (Z.to_nat nf))]> h2) (Z.to_nat nf) H⌝.

  (* Specifications for function [step_CLOSURECOFIX]. *)
  Definition type_of_step_CLOSURECOFIX  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ nf nv st, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some nf ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some nv ∧                  vl_prog L !! Z.to_nat (pc0 + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf + nv + 3 < 2 ^ 31 ∧                  (Z.to_nat (pc0 + 3 + 2 * nf) ≤ length (vl_prog L))%nat ∧                  (Z.to_nat nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧                  (Z.to_nat nf + 8 ≤ stack_free L stk)%nat ∧                  ∀ j, (j < Z.to_nat nf)%nat →                    0 ≤ lbl_at (vl_prog L) (pc0 + 3) j ≤ Z.of_nat (length (vl_prog L)) ∧                    0 ≤ lbl_at (vl_prog L) (pc0 + 3 + nf) j ≤ Z.of_nat (length (vl_prog L))⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜∃ h1 σ', rtc (gc_step_full (vl_gdp L)) (St pc0 stk a e x h) (St pc0 stk a e x h1) ∧                  handler_z (vl_prog L) acc (vl_gdp L) CLOSURECOFIX (St pc0 stk a e x h1) σ' ∧                  rtc (gc_step_full (vl_gdp L)) σ' (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [rocq_cofix_push_args]. *)
  Definition type_of_rocq_cofix_push_args  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))), (n @ (int (u64))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ bm bl, a = WPtr bm ∧ h !! bm = Some bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ n = Z.of_nat (length bl.(blk_fields)) - 3⌝)
      → ∃ L2 : vmlay, (void); (p ◁ₗ (((L2, pc0, cofix_args h a stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 (cofix_args h a stk) a e x h)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (cofix_args h a stk) + 1 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜Z.to_nat n = (length (env_fields h a) - 3)%nat⌝.

  (* Specifications for function [rocq_makeswitchblock_frame]. *)
  Definition type_of_rocq_makeswitchblock_frame  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ sofs ba fa f, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ a = WPtr ba ∧                  h !! ba = Some (Block Atom_cofix_tag fa) ∧ fa !! 0%nat = Some f ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ (sofs, f) : Z * word, (void); ⌜vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs⌝ ∗ ⌜f = cofix_body h a⌝ ∗ (p ◁ₗ (((L, pc0 + 1, WRet (pc0 + 1 + sofs) :: e :: WInt x :: stk, am, f, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) (WRet (pc0 + 1 + sofs) :: e :: WInt x :: stk) am f x h)).

  (* Specifications for function [rocq_proj_frame]. *)
  Definition type_of_rocq_proj_frame  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ ba fa f, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧ a = WPtr ba ∧                  h !! ba = Some (Block Atom_cofix_tag fa) ∧ fa !! 0%nat = Some f ∧ 0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ f : word, (void); ⌜f = cofix_body h a⌝ ∗ (p ◁ₗ (((L, pc0, WRet (pc0 - 1) :: e :: WInt x :: stk, am, f, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (WRet (pc0 - 1) :: e :: WInt x :: stk) am f x h)).

  (* Specifications for function [rocq_makeswitchblock_enter]. *)
  Definition type_of_rocq_makeswitchblock_enter  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ bm bl bf k bc c, a = WPtr bm ∧ h !! bm = Some bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ e = ptr_word bf k ∧ 0 ≤ k ∧                  h !! bf = Some bc ∧ bc.(blk_fields) !! Z.to_nat k = Some (WCode c)⌝)
      → ∃ (L2, pc2, H) : vmlay * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, a :: cofix_args h a stk, a, e, Z.of_nat (length (env_fields h a)) - 3)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 (a :: cofix_args h a stk) a e (Z.of_nat (length (env_fields h a)) - 3) H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (a :: cofix_args h a stk) + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜closure_code (St pc0 stk a e x h) e = Some pc2⌝ ∗ ⌜collect (a :: e :: (a :: cofix_args h a stk) ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_proj_enter]. *)
  Definition type_of_rocq_proj_enter  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜∃ bm bl bf k bc c, a = WPtr bm ∧ h !! bm = Some bl ∧ (3 ≤ length bl.(blk_fields))%nat ∧                  Z.of_nat (length bl.(blk_fields)) ≤ 2 ^ 31 + 1 ∧ e = ptr_word bf k ∧ 0 ≤ k ∧                  h !! bf = Some bc ∧ bc.(blk_fields) !! Z.to_nat k = Some (WCode c)⌝)
      → ∃ (L2, pc2, H) : vmlay * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, a :: cofix_args h a stk, a, e, Z.of_nat (length (env_fields h a)) - 3)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 (a :: cofix_args h a stk) a e (Z.of_nat (length (env_fields h a)) - 3) H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length (a :: cofix_args h a stk) + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜closure_code (St pc0 stk a e x h) e = Some pc2⌝ ∗ ⌜collect (a :: e :: (a :: cofix_args h a stk) ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_makeswitchblock_force]. *)
  Definition type_of_rocq_makeswitchblock_force  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ sofs bm fm ba fa f bf k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ bm ≠ ba ∧ h !! ba = Some (Block Atom_cofix_tag fa) ∧                  fa !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧                  bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧                  0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ (L2, pc2, stk2, e2, x2, H) : vmlay * Z * (list word) * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, am, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 am e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h) (St pc2 stk2 am e2 x2 h)⌝ ∗ ⌜collect (am :: e2 :: stk2 ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_makeswitchblock_cofixeval]. *)
  Definition type_of_rocq_makeswitchblock_cofixeval  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ sofs bm tm fm ba fa r, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧                  0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ am = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ h !! ba = Some (Block Atom_cofixevaluated_tag fa) ∧                  fa !! 1%nat = Some r⌝)
      → ∃ (pc2, r) : Z * word, (void); (p ◁ₗ (((L, pc2, stk, r, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc2 stk r e x h)) ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h) (St pc2 stk r e x h)⌝.

  (* Specifications for function [rocq_proj_force]. *)
  Definition type_of_rocq_proj_force  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ bm fm ba fa f bf k bl c, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧                  am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ bm ≠ ba ∧ h !! ba = Some (Block Atom_cofix_tag fa) ∧                  fa !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧                  bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧                  0 ≤ x ≤ tagged_max⌝ ∗ ⌜(2 ≤ stack_free L (am :: stk))%nat⌝)
      → ∃ (L2, pc2, stk2, e2, x2, H) : vmlay * Z * (list word) * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, am, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 am e2 x2 H)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk am e x h) (St pc2 stk2 am e2 x2 h)⌝ ∗ ⌜collect (am :: e2 :: stk2 ++ ir_list (vl_gdp L)) h H⌝.

  (* Specifications for function [rocq_proj_cofixeval]. *)
  Definition type_of_rocq_proj_cofixeval  :=
    fn(∀ (L, pc0, am, stk, a, e, x, h, p) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, am :: stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) a e x h)) ∗ ⌜∃ bm fm ba fa r, 1 ≤ pc0 ∧ pc0 ≤ Z.of_nat (length (vl_prog L)) ∧                  am = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧                  fm !! 2%nat = Some (WPtr ba) ∧ a = WPtr ba ∧ h !! ba = Some (Block Atom_cofixevaluated_tag fa) ∧                  fa !! 1%nat = Some r⌝)
      → ∃ r : word, (void); (p ◁ₗ (((L, pc0 - 1, stk, r, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 - 1) stk r e x h)) ∗ ⌜∀ acc, handler_z (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk am e x h) (St (pc0 - 1) stk r e x h)⌝.

  (* Specifications for function [rocq_makeswitchblock_default]. *)
  Definition type_of_rocq_makeswitchblock_default  :=
    fn(∀ (L, pc0, am, stk, aw, e, x, h, p, acc, c0, n0) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, am :: stk, aw, e, x)) @ (vm_state)))); (vm_mem L (St pc0 (am :: stk) aw e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ tofs sofs annot sz bm tm fm bat t afs bg gbl an,                  0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tofs ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧                  vl_prog L !! Z.to_nat (pc0 + 2) = Some annot ∧ vl_prog L !! Z.to_nat (pc0 + 3) = Some sz ∧                  0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧                  0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧                  am = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧ aw = WPtr bat ∧                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧ t ≠ Atom_cofix_tag ∧ t ≠ Atom_cofixevaluated_tag ∧                  ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧                  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                     (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat)⌝ ∗ ⌜(5 ≤ stack_free L (am :: stk))%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, bc, H) : vmlay * blk * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc0 + 4, stk, WPtr bc, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St (pc0 + 4) stk (WPtr bc) e x H)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜∃ h0, rtc (gc_step_full (vl_gdp L)) (St pc0 stk am e x h) (St pc0 stk am e x h0) ∧                  handler_y (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk am e x h0) (St (pc0 + 4) stk (WPtr bc) e x H)⌝.

  (* Specifications for function [step_MAKESWITCHBLOCK]. *)
  Definition type_of_step_MAKESWITCHBLOCK  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ bm tm fm bat t afs, a = WPtr bm ∧ h !! bm = Some (Block tm fm) ∧ fm !! 2%nat = Some (WPtr bat) ∧                  h !! bat = Some (Block t afs) ∧ 0 ≤ t < 256 ∧                  (t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →                     ∃ tofs sofs annot sz bg gbl an,                     0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some tofs ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧                     vl_prog L !! Z.to_nat (pc0 + 2) = Some annot ∧ vl_prog L !! Z.to_nat (pc0 + 3) = Some sz ∧                     0 ≤ annot ∧ 0 ≤ sz ∧ sz + 5 ≤ 2 ^ 31 ∧                     0 ≤ pc0 + tofs ≤ Z.of_nat (length (vl_prog L)) ∧ 0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧                     ir_gdata (vl_gdp L) = WPtr bg ∧ h !! bg = Some gbl ∧ gbl.(blk_fields) !! Z.to_nat annot = Some an ∧                     (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧                        (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat)) ∧                  (t = Atom_cofix_tag →                     ∃ sofs f bf k bl c, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧                     0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ tm = Closure_tag ∧ bm ≠ bat ∧                     afs !! 0%nat = Some f ∧ f = ptr_word bf k ∧ 0 ≤ k ∧ h !! bf = Some bl ∧                     bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1 ∧                     0 ≤ x ≤ tagged_max) ∧                  (t = Atom_cofixevaluated_tag →                     ∃ sofs r, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat (pc0 + 1) = Some sofs ∧                     0 ≤ pc0 + 1 + sofs ≤ Z.of_nat (length (vl_prog L)) ∧ afs !! 1%nat = Some r)⌝ ∗ ⌜(6 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜co_run (vl_prog L) acc (vl_gdp L) MAKESWITCHBLOCK (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_proj_accu]. *)
  Definition type_of_rocq_proj_accu  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n bm fm, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧                  a = WPtr bm ∧ h !! bm = Some (Block Closure_tag fm) ∧ proj_pre_co h bm Closure_tag fm n pc0 x⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜co_run (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [step_PROJ]. *)
  Definition type_of_step_PROJ  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, acc, c0, n0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜∃ n b tg fs, 0 ≤ pc0 ∧ vl_prog L !! Z.to_nat pc0 = Some n ∧ 0 ≤ n ∧ a = WPtr b ∧                  h !! b = Some (Block tg fs) ∧ 0 ≤ tg < 256 ∧ proj_pre_co h b tg fs n pc0 x⌝ ∗ ⌜(3 ≤ stack_free L stk)%nat⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length (vl_prog L)⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, H) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (vm_state_ptr p) ∗ (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 H)) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc) (n0)))) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜(vl_cap L ≤ vl_cap L2)%nat⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_gdp L2 = vl_gdp L⌝ ∗ ⌜(length stk < length stk2 → length stk2 + 256 ≤ vl_cap L2)%nat⌝ ∗ ⌜co_run (vl_prog L) acc (vl_gdp L) PROJ (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 H)⌝.

  (* Specifications for function [rocq_bad_opcode]. *)
  Definition type_of_rocq_bad_opcode  :=
    fn(∀ () : (); ⌜vm_unreachable⌝)
      → ∃ () : (), (void); ⌜False⌝.

  (* Specifications for function [dispatch_1]. *)
  Definition type_of_dispatch_1  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜n ≤ 7⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_2]. *)
  Definition type_of_dispatch_2  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜7 < n ∧ n ≤ 15⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_3]. *)
  Definition type_of_dispatch_3  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜15 < n ∧ n ≤ 23⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_4]. *)
  Definition type_of_dispatch_4  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜23 < n ∧ n ≤ 32⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_5]. *)
  Definition type_of_dispatch_5  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜32 < n ∧ n ≤ 40⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_6]. *)
  Definition type_of_dispatch_6  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜40 < n ∧ n ≤ 47⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_6b]. *)
  Definition type_of_dispatch_6b  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜47 < n ∧ n ≤ 59⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_7]. *)
  Definition type_of_dispatch_7  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜59 < n ∧ n ≤ 70⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_8]. *)
  Definition type_of_dispatch_8  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜70 < n ∧ n ≤ 78⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝.

  (* Specifications for function [dispatch_9]. *)
  Definition type_of_dispatch_9  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜78 < n ∧ n ≤ 83⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))).

  (* Specifications for function [dispatch_a]. *)
  Definition type_of_dispatch_a  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜n ≤ 23⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))).

  (* Specifications for function [dispatch_b]. *)
  Definition type_of_dispatch_b  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜23 < n ∧ n ≤ 59⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch_c]. *)
  Definition type_of_dispatch_c  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜59 < n ∧ n ≠ Z.of_nat (opcode_number STOP)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [dispatch]. *)
  Definition type_of_dispatch  :=
    fn(∀ (prog0, acc0, gdp0, cap0, s0, L, pc1, stk, a, e, x, h, p, n, c0, n0) : (list Z) * Z * iroots * nat * state * vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * loc * nat; (p @ (&own (((L, pc1 + 1, stk, a, e, x)) @ (vm_state)))), (n @ (int (i32))); (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_mem L (St (pc1 + 1) stk a e x h)) ∗ (vm_state_ptr p) ∗ ⌜vm_safe_co prog0 acc0 gdp0 cap0 s0⌝ ∗ ⌜vl_prog L = prog0⌝ ∗ ⌜vl_gdp L = gdp0⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜prog0 !! Z.to_nat pc1 = Some n⌝ ∗ ⌜n ≠ Z.of_nat (opcode_number STOP)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (alloc_global (vl_atoms L)) ∗ ⌜0 ≤ (vl_atoms L).2 ∧ (vl_atoms L).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))) ∗ ⌜c0 = vl_code L⌝ ∗ ⌜n0 = length prog0⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ (vm_run prog0 acc0 gdp0 cap0 s0) ∗ (vm_state_ptr p) ∗ ⌜vl_prog L2 = prog0⌝ ∗ ⌜vl_gdp L2 = gdp0⌝ ∗ ⌜vl_code L2 = vl_code L⌝ ∗ ⌜vl_atoms L2 = vl_atoms L⌝ ∗ ⌜reach prog0 acc0 gdp0 cap0 s0 (St pc2 stk2 a2 e2 x2 h2) (vl_cap L2)⌝ ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L) (0) (256)))) ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (c0) (acc0) (n0)))).

  (* Specifications for function [rocq_interprete_slice]. *)
  Definition type_of_rocq_interprete_slice  :=
    fn(∀ (L0, pc0, stk0, a0, e0, x0, h0, p, acc0) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L0, pc0, stk0, a0, e0, x0)) @ (vm_state)))); (vm_mem L0 (St pc0 stk0 a0 e0 x0 h0)) ∗ (vm_state_ptr p) ∗ (global_with_type "rocq_sp" Own (uninit (void*))) ∗ (vm_run (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)) ∗ (global_with_type "caml_atom_table" Own (&shr (array_ptr (value_ly) (vl_atoms L0) (0) (256)))) ∗ (alloc_global (vl_atoms L0)) ∗ ⌜0 ≤ (vl_atoms L0).2 ∧ (vl_atoms L0).2 + 8 * 257 ≤ max_int i64⌝ ∗ (global_with_type "accumulate" Own (&shr (array_ptr (code_ly) (vl_code L0) (acc0) (length (vl_prog L0))))) ∗ ⌜vm_safe_co (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)⌝)
      → ∃ (L, pc1, stk, a, e, x, h, lsp) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc, (a @ (vmword (L))); (p ◁ₗ (((L, pc1 + 1, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc1 stk a e x h)) ∗ (vm_state_ptr p) ∗ (vm_run (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0)) ∗ (global_with_type "rocq_sp" Own (&own (place (lsp)))) ∗ ⌜vl_prog L = vl_prog L0⌝ ∗ ⌜rtc (vm_step_co (vl_prog L0) acc0 (vl_gdp L0)) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h)⌝ ∗ ⌜reach (vl_prog L0) acc0 (vl_gdp L0) (vl_cap L0) (St pc0 stk0 a0 e0 x0 h0) (St pc1 stk a e x h) (vl_cap L)⌝ ∗ ⌜final (vl_prog L0) (St pc1 stk a e x h) a⌝.
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
