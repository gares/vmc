From refinedc.typing Require Import typing.
From vmc.c.src.vm_force Require Import generated_code.
From caesium Require Import builtins_specs.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Repr Require Import Types.
From VMC.Repr Require Import ModelSlice.
From VMC.Repr Require Import StatePtr.
From VMC.Repr Require Import ModelClosure.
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
End spec.

Global Typeclasses Opaque vm_state_rec.
Global Typeclasses Opaque vm_state.
