From refinedc.typing Require Import typing.
From vmc.c.src.vm_slice Require Import generated_code.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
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
      ⌜(length stk ≤ vl_cap L)%nat⌝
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
        ⌜(length stk ≤ vl_cap L)%nat⌝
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
      → ∃ (A, b) : (gmap blk loc) * blk, ((WPtr b) @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h)) ∗ ⌜h !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))).

  (* Specifications for function [caml_alloc_shr]. *)
  Definition type_of_caml_alloc_shr  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n, t) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * Z; (n @ (int (u64))), (t @ (int (u32))); (p ◁ₗ (((L, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 < n⌝ ∗ ⌜0 ≤ t < 256⌝)
      → ∃ (A, b) : (gmap blk loc) * blk, ((WPtr b) @ (vmword (vmlay_set_addr L A))); (p ◁ₗ (((vmlay_set_addr L A, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St pc0 stk a e x h)) ∗ ⌜h !! b = None⌝ ∗ ⌜b ∈ dom A⌝ ∗ (block_hdr (addr_of (vmlay_set_addr L A) b) n t) ∗ (addr_of (vmlay_set_addr L A) b ◁ₗ uninit (mk_array_layout value_ly (Z.to_nat n))).

  (* Specifications for function [caml_initialize]. *)
  Definition type_of_caml_initialize  :=
    fn(∀ (L, l, w) : vmlay * loc * word; (l @ (&own (uninit (value_ly)))), (w @ (vmword (L))); True)
      → ∃ () : (), (void); (l ◁ₗ (w @ (vmword (L)))).

  (* Specifications for function [rocq_check_stack]. *)
  Definition type_of_rocq_check_stack  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ L2 : vmlay, (void); (p ◁ₗ (((L2, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc0 stk a e x h)) ∗ ⌜vl_prog L2 = vl_prog L⌝.

  (* Specifications for function [step_ACC0]. *)
  Definition type_of_step_ACC0  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 0%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC0 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC1]. *)
  Definition type_of_step_ACC1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 1%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC1 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC2]. *)
  Definition type_of_step_ACC2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 2%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC2 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC3]. *)
  Definition type_of_step_ACC3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 3%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC3 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC4]. *)
  Definition type_of_step_ACC4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 4%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC4 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC5]. *)
  Definition type_of_step_ACC5  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 5%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC5 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC6]. *)
  Definition type_of_step_ACC6  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 6%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC6 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC7]. *)
  Definition type_of_step_ACC7  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜stk !! 7%nat = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk w e x h)) ∗ ⌜handler (vl_prog L) ACC7 (St pc0 stk a e x h) (St pc0 stk w e x h)⌝.

  (* Specifications for function [step_ACC]. *)
  Definition type_of_step_ACC  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, n, w) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z * word; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜0 ≤ pc0⌝ ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some n⌝ ∗ ⌜0 ≤ n⌝ ∗ ⌜stk !! Z.to_nat n = Some w⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, (pc0 + 1), stk, w, e, x)) @ (vm_state))) ∗ (vm_mem L (St (pc0 + 1) stk w e x h)) ∗ ⌜handler (vl_prog L) ACC (St pc0 stk a e x h) (St (pc0 + 1) stk w e x h)⌝.

  (* Specifications for function [step_PUSH]. *)
  Definition type_of_step_PUSH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(1 ≤ stack_free L stk)%nat⌝)
      → ∃ () : (), (void); (p ◁ₗ (((L, pc0, (a :: stk), a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 (a :: stk) a e x h)) ∗ ⌜handler (vl_prog L) PUSH (St pc0 stk a e x h) (St pc0 (a :: stk) a e x h)⌝.

  (* Specifications for function [step_MAKEBLOCK1]. *)
  Definition type_of_step_MAKEBLOCK1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p, tag) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, (stk), a, e, x)) @ (vm_state)))); ⌜0 ≤ pc0⌝ ∗ (vm_mem L (St pc0 (stk) a e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜0 ≤ tag < 256⌝ ∗ ⌜(2 ≤ stack_free L (stk))%nat⌝)
      → ∃ (A, b) : (gmap blk loc) * blk, (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a]]> h))) ∗ ⌜handler (vl_prog L) MAKEBLOCK1 (St pc0 (stk) a e x h) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a]]> h))⌝.

  (* Specifications for function [step_MAKEBLOCK2]. *)
  Definition type_of_step_MAKEBLOCK2  :=
    fn(∀ (L, pc0, w1, stk, a, e, x, h, p, tag) : vmlay * Z * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, (w1 :: stk), a, e, x)) @ (vm_state)))); ⌜0 ≤ pc0⌝ ∗ (vm_mem L (St pc0 (w1 :: stk) a e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜0 ≤ tag < 256⌝ ∗ ⌜(2 ≤ stack_free L (w1 :: stk))%nat⌝)
      → ∃ (A, b) : (gmap blk loc) * blk, (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a; w1]]> h))) ∗ ⌜handler (vl_prog L) MAKEBLOCK2 (St pc0 (w1 :: stk) a e x h) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a; w1]]> h))⌝.

  (* Specifications for function [step_MAKEBLOCK3]. *)
  Definition type_of_step_MAKEBLOCK3  :=
    fn(∀ (L, pc0, w1, w2, stk, a, e, x, h, p, tag) : vmlay * Z * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, (w1 :: w2 :: stk), a, e, x)) @ (vm_state)))); ⌜0 ≤ pc0⌝ ∗ (vm_mem L (St pc0 (w1 :: w2 :: stk) a e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜0 ≤ tag < 256⌝ ∗ ⌜(2 ≤ stack_free L (w1 :: w2 :: stk))%nat⌝)
      → ∃ (A, b) : (gmap blk loc) * blk, (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a; w1; w2]]> h))) ∗ ⌜handler (vl_prog L) MAKEBLOCK3 (St pc0 (w1 :: w2 :: stk) a e x h) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a; w1; w2]]> h))⌝.

  (* Specifications for function [step_MAKEBLOCK4]. *)
  Definition type_of_step_MAKEBLOCK4  :=
    fn(∀ (L, pc0, w1, w2, w3, stk, a, e, x, h, p, tag) : vmlay * Z * word * word * word * (list word) * word * word * Z * (gmap blk block) * loc * Z; (p @ (&own (((L, pc0, (w1 :: w2 :: w3 :: stk), a, e, x)) @ (vm_state)))); ⌜0 ≤ pc0⌝ ∗ (vm_mem L (St pc0 (w1 :: w2 :: w3 :: stk) a e x h)) ∗ ⌜vl_prog L !! Z.to_nat pc0 = Some tag⌝ ∗ ⌜0 ≤ tag < 256⌝ ∗ ⌜(2 ≤ stack_free L (w1 :: w2 :: w3 :: stk))%nat⌝)
      → ∃ (A, b) : (gmap blk loc) * blk, (void); (p ◁ₗ (((vmlay_set_addr L A, (pc0 + 1), stk, (WPtr b), e, x)) @ (vm_state))) ∗ (vm_mem (vmlay_set_addr L A) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a; w1; w2; w3]]> h))) ∗ ⌜handler (vl_prog L) MAKEBLOCK4 (St pc0 (w1 :: w2 :: w3 :: stk) a e x h) (St (pc0 + 1) stk (WPtr b) e x (<[b := Block tag [a; w1; w2; w3]]> h))⌝.

  (* Specifications for function [step_MAKEBLOCK]. *)
  Definition type_of_step_MAKEBLOCK  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, h2) : vmlay * Z * (list word) * word * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e, x)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e x h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) MAKEBLOCK (St pc0 stk a e x h) (St pc2 stk2 a2 e x h2)⌝.

  (* Specifications for function [step_APPLY]. *)
  Definition type_of_step_APPLY  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) APPLY (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_APPLY1]. *)
  Definition type_of_step_APPLY1  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) APPLY1 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_APPLY2]. *)
  Definition type_of_step_APPLY2  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) APPLY2 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_APPLY3]. *)
  Definition type_of_step_APPLY3  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) APPLY3 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_APPLY4]. *)
  Definition type_of_step_APPLY4  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) APPLY4 (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_RETURN]. *)
  Definition type_of_step_RETURN  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) RETURN (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_GRAB]. *)
  Definition type_of_step_GRAB  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) GRAB (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_CLOSURE]. *)
  Definition type_of_step_CLOSURE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(3 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) CLOSURE (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_SWITCH]. *)
  Definition type_of_step_SWITCH  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)))
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) SWITCH (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_ACCUMULATE]. *)
  Definition type_of_step_ACCUMULATE  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ ⌜(2 ≤ stack_free L stk)%nat⌝)
      → ∃ (L2, pc2, stk2, a2, e2, x2, h2) : vmlay * Z * (list word) * word * word * Z * (gmap blk block), (void); (p ◁ₗ (((L2, pc2, stk2, a2, e2, x2)) @ (vm_state))) ∗ (vm_mem L2 (St pc2 stk2 a2 e2 x2 h2)) ∗ ⌜vl_prog L2 = vl_prog L⌝ ∗ ⌜handler (vl_prog L) ACCUMULATE (St pc0 stk a e x h) (St pc2 stk2 a2 e2 x2 h2)⌝.

  (* Specifications for function [step_STOP]. *)
  Definition type_of_step_STOP  :=
    fn(∀ (L, pc0, stk, a, e, x, h, p) : vmlay * Z * (list word) * word * word * Z * (gmap blk block) * loc; (p @ (&own (((L, pc0, stk, a, e, x)) @ (vm_state)))); (vm_mem L (St pc0 stk a e x h)) ∗ (∃ ty, global_with_type "rocq_sp" Own ty))
      → ∃ () : (), (a @ (vmword (L))); (p ◁ₗ (((L, pc0, stk, a, e, x)) @ (vm_state))) ∗ (vm_mem L (St pc0 stk a e x h)) ∗ (∃ ty, global_with_type "rocq_sp" Own ty).
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
