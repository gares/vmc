From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_int63.c]. *)
Section code.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [vm_state]. *)
  Program Definition struct_vm_state := {|
    sl_members := [
      (Some "accu", it_layout i64);
      (Some "env", it_layout i64);
      (Some "global_data", it_layout i64);
      (Some "atom_tbl", it_layout i64);
      (Some "extra_args", it_layout i64);
      (Some "pc", void*);
      (Some "sp", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [copy_alloc_id]. *)
  Definition impl_copy_alloc_id : function := {|
    f_args := [
      ("to", it_layout uintptr_t);
      ("from", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Return (CopyAllocId (IntOp uintptr_t) (use{IntOp uintptr_t} ("to")) (use{PtrOp} ("from")))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_u64_of_value]. *)
  Definition impl_rocq_u64_of_value : function := {|
    f_args := [
      ("v", it_layout i64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (use{IntOp i64} ("v")) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        Return ((UnOp (CastOp $ IntOp u64) (IntOp i64) ((use{IntOp i64} ("v")) &{IntOp i64, IntOp i64} (i2v 9223372036854775807 i64))) +{IntOp u64, IntOp u64} (i2v 9223372036854775808 u64))
      ]> $
      <[ "#2" :=
        Return (UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} ("v")))
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_value_of_u64]. *)
  Definition impl_rocq_value_of_u64 : function := {|
    f_args := [
      ("u", it_layout u64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (use{IntOp u64} ("u")) ≤{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i64) (i2v 9223372036854775807 i64))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        Return (((UnOp (CastOp $ IntOp i64) (IntOp u64) ((use{IntOp u64} ("u")) &{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i64) (i2v 9223372036854775807 i64)))) -{IntOp i64, IntOp i64} (i2v 9223372036854775807 i64)) -{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $
      <[ "#2" :=
        Return (UnOp (CastOp $ IntOp i64) (IntOp u64) (use{IntOp u64} ("u")))
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_prim_apply2]. *)
  Definition impl_rocq_prim_apply2 (global_rocq_check_stack global_step_APPLY2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "global_data"))) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        expr: (Call (global_step_APPLY2) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_add]. *)
  Definition impl_rocq_int63_add (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) +{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ])) -{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKADDINT63]. *)
  Definition impl_step_CHECKADDINT63 (global_rocq_int63_add global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_add) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_sub]. *)
  Definition impl_rocq_int63_sub (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) -{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ])) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKSUBINT63]. *)
  Definition impl_step_CHECKSUBINT63 (global_rocq_int63_sub global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_sub) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_mul]. *)
  Definition impl_rocq_int63_mul (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          (Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) ×{IntOp u64, IntOp u64} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKMULINT63]. *)
  Definition impl_step_CHECKMULINT63 (global_rocq_int63_mul global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_mul) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_mod]. *)
  Definition impl_rocq_int63_mod (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ={IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        if{IntOp i32, None}: use{IntOp i32} ("b")
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          (Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) %{IntOp u64, IntOp u64} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKMODINT63]. *)
  Definition impl_step_CHECKMODINT63 (global_rocq_int63_mod global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_mod) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_mods]. *)
  Definition impl_rocq_int63_mods (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ={IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        if{IntOp i32, None}: use{IntOp i32} ("b")
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          (Call (global_rocq_value_of_u64) [@{expr} (Call (global_rocq_u64_of_value) [@{expr} (IfE
          (IntOp i32)
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))))) %{IntOp i64, IntOp i64} (IfE
          (IntOp i32)
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp"))))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))))) ]) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKMODSINT63]. *)
  Definition impl_step_CHECKMODSINT63 (global_rocq_int63_mods global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_mods) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_lxor]. *)
  Definition impl_rocq_int63_lxor (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) ^{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ])) |{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLXORINT63]. *)
  Definition impl_step_CHECKLXORINT63 (global_rocq_int63_lxor global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_lxor) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_lor]. *)
  Definition impl_rocq_int63_lor (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) |{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ] ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLORINT63]. *)
  Definition impl_step_CHECKLORINT63 (global_rocq_int63_lor global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_lor) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_land]. *)
  Definition impl_rocq_int63_land (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) &{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ] ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLANDINT63]. *)
  Definition impl_step_CHECKLANDINT63 (global_rocq_int63_land global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_land) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_lsl]. *)
  Definition impl_rocq_int63_lsl (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("uint63_lsl_y__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "uint63_lsl_y__" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        if{IntOp i32, Some "#1"}: (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("uint63_lsl_y__") ]) <{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 127 i32))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} (((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) -{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) <<{IntOp u64, IntOp u64} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("uint63_lsl_y__") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) |{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLSLINT63]. *)
  Definition impl_step_CHECKLSLINT63 (global_rocq_int63_lsl global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_lsl) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_lsr]. *)
  Definition impl_rocq_int63_lsr (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("uint63_lsl_y__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "uint63_lsl_y__" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        if{IntOp i32, Some "#1"}: (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("uint63_lsl_y__") ]) <{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 127 i32))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) >>{IntOp u64, IntOp u64} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("uint63_lsl_y__") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) |{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLSRINT63]. *)
  Definition impl_step_CHECKLSRINT63 (global_rocq_int63_lsr global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_lsr) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_asr]. *)
  Definition impl_rocq_int63_asr (global_rocq_u64_of_value : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("uint63_asr_x__", it_layout i64);
      ("uint63_asr_y__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "uint63_asr_x__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        "uint63_asr_y__" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        if{IntOp i32, Some "#1"}: (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("uint63_asr_y__") ]) <{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 127 i32))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i64) ((IfE (IntOp i32)
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp u64) ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("uint63_asr_y__") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp u64) ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("uint63_asr_y__") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))))))) |{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        if{IntOp i32, None}: ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ("uint63_asr_x__"))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) ||{IntOp i32, IntOp i32, i32} ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ("uint63_asr_y__"))) <{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#4"
        else
        Goto "#5"
      ]> $
      <[ "#4" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp i32) (UnOp NegOp (IntOp i32) (i2v 1 i32))) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKASRINT63]. *)
  Definition impl_step_CHECKASRINT63 (global_rocq_int63_asr global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_asr) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_lt]. *)
  Definition impl_rocq_int63_lt (global_rocq_u64_of_value : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) <{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 } IfE
          (IntOp i32) (use{IntOp i32} ("b"))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLTINT63]. *)
  Definition impl_step_CHECKLTINT63 (global_rocq_int63_lt global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_lt) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_le]. *)
  Definition impl_rocq_int63_le (global_rocq_u64_of_value : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) ≤{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 } IfE
          (IntOp i32) (use{IntOp i32} ("b"))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLEINT63]. *)
  Definition impl_step_CHECKLEINT63 (global_rocq_int63_le global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_le) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_lts]. *)
  Definition impl_rocq_int63_lts : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) <{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 } IfE
          (IntOp i32) (use{IntOp i32} ("b"))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLTSINT63]. *)
  Definition impl_step_CHECKLTSINT63 (global_rocq_int63_lts global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_lts) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_les]. *)
  Definition impl_rocq_int63_les : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) ≤{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 } IfE
          (IntOp i32) (use{IntOp i32} ("b"))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKLESINT63]. *)
  Definition impl_step_CHECKLESINT63 (global_rocq_int63_les global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_les) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_compares]. *)
  Definition impl_rocq_int63_compares : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) ={IntOp i64, IntOp i64, i32} (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp"))) ;
        if{IntOp i32, None}: use{IntOp i32} ("b")
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        "b" <-{ IntOp i32 }
          (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) <{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 } IfE
          (IntOp i32) (use{IntOp i32} ("b"))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKCOMPARESINT63]. *)
  Definition impl_step_CHECKCOMPARESINT63 (global_rocq_int63_compares global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_compares) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_eq]. *)
  Definition impl_rocq_int63_eq : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) ={IntOp i64, IntOp i64, i32} (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 } IfE
          (IntOp i32) (use{IntOp i32} ("b"))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKEQINT63]. *)
  Definition impl_step_CHECKEQINT63 (global_rocq_int63_eq global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_eq) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_compare]. *)
  Definition impl_rocq_int63_compare (global_rocq_u64_of_value : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) ={IntOp i64, IntOp i64, i32} (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp"))) ;
        if{IntOp i32, None}: use{IntOp i32} ("b")
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) <{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 } IfE
          (IntOp i32) (use{IntOp i32} ("b"))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKCOMPAREINT63]. *)
  Definition impl_step_CHECKCOMPAREINT63 (global_rocq_int63_compare global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_compare) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_div]. *)
  Definition impl_rocq_int63_div (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ={IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        if{IntOp i32, None}: use{IntOp i32} ("b")
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          (Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) /{IntOp u64, IntOp u64} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKDIVINT63]. *)
  Definition impl_step_CHECKDIVINT63 (global_rocq_int63_div global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_div) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_divs]. *)
  Definition impl_rocq_int63_divs (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ={IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        if{IntOp i32, None}: use{IntOp i32} ("b")
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ={IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} UnOp (CastOp $ IntOp i64) (IntOp i32) (UnOp NegOp (IntOp i32) (i2v 1 i32)) ]) ;
        if{IntOp i32, None}: use{IntOp i32} ("b")
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) -{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) ] ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          (Call (global_rocq_value_of_u64) [@{expr} (Call (global_rocq_u64_of_value) [@{expr} (IfE
          (IntOp i32)
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))))) /{IntOp i64, IntOp i64} (IfE
          (IntOp i32)
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp"))))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))))) ]) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKDIVSINT63]. *)
  Definition impl_step_CHECKDIVSINT63 (global_rocq_int63_divs global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_divs) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [uint63_addmuldiv]. *)
  Definition impl_uint63_addmuldiv (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("p", it_layout i64);
      ("x", it_layout i64);
      ("y", it_layout i64)
    ];
    f_local_vars := [
      ("r", it_layout u64);
      ("shiftby", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "shiftby" <-{ IntOp u64 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("p") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        if{IntOp i32, Some "#1"}: (use{IntOp u64} ("shiftby")) ≥{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 64 i32))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        "r" <-{ IntOp u64 }
          ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("x") ]) -{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) <<{IntOp u64, IntOp u64} (use{IntOp u64} ("shiftby")) ;
        "r" <-{ IntOp u64 }
          (use{IntOp u64} ("r")) |{IntOp u64, IntOp u64} (((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("y") ]) >>{IntOp u64, IntOp u64} ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 63 i32)) -{IntOp u64, IntOp u64} (use{IntOp u64} ("shiftby")))) |{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) ;
        Return (Call (global_rocq_value_of_u64) [@{expr} use{IntOp u64} ("r") ])
      ]> $
      <[ "#2" :=
        Return (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_head0_step]. *)
  Definition impl_rocq_head0_step : function := {|
    f_args := [
      ("x", void*);
      ("r", it_layout i32);
      ("mask", it_layout u64);
      ("k", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) ={IntOp u64, IntOp u64, i32} ((use{IntOp u64} (!{PtrOp} ("x"))) &{IntOp u64, IntOp u64} (use{IntOp u64} ("mask")))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        Return (use{IntOp i32} ("r"))
      ]> $
      <[ "#2" :=
        !{PtrOp} ("x") <-{ IntOp u64 }
          (use{IntOp u64} (!{PtrOp} ("x"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("k"))) ;
        "r" <-{ IntOp i32 }
          (use{IntOp i32} ("r")) +{IntOp i32, IntOp i32} (use{IntOp i32} ("k")) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_tail0_step]. *)
  Definition impl_rocq_tail0_step : function := {|
    f_args := [
      ("x", void*);
      ("r", it_layout i32);
      ("mask", it_layout i64);
      ("k", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)) ={IntOp i64, IntOp i64, i32} ((use{IntOp i64} (!{PtrOp} ("x"))) &{IntOp i64, IntOp i64} (use{IntOp i64} ("mask")))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        Return (use{IntOp i32} ("r"))
      ]> $
      <[ "#2" :=
        !{PtrOp} ("x") <-{ IntOp i64 }
          (use{IntOp i64} (!{PtrOp} ("x"))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (use{IntOp i32} ("k"))) ;
        "r" <-{ IntOp i32 }
          (use{IntOp i32} ("r")) +{IntOp i32, IntOp i32} (use{IntOp i32} ("k")) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [uint63_head0]. *)
  Definition impl_uint63_head0 (global_rocq_head0_step : loc): function := {|
    f_args := [
      ("x", it_layout u64)
    ];
    f_local_vars := [
      ("r", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "r" <-{ IntOp i32 } i2v 0 i32 ;
        "r" <-{ IntOp i32 } Call (global_rocq_head0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ; i2v 18446744069414584320 u64 ;
          i2v 32 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_head0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ; i2v 18446462598732840960 u64 ;
          i2v 16 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_head0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ; i2v 18374686479671623680 u64 ; i2v 8 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_head0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ; i2v 17293822569102704640 u64 ; i2v 4 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_head0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ; i2v 13835058055282163712 u64 ; i2v 2 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_head0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ; i2v 9223372036854775808 u64 ; i2v 1 i32 ] ;
        Return ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("r"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $∅
    )%E
  |}.

  (* Definition of function [uint63_tail0]. *)
  Definition impl_uint63_tail0 (global_rocq_tail0_step global_rocq_u64_of_value : loc): function := {|
    f_args := [
      ("x", it_layout i64)
    ];
    f_local_vars := [
      ("r", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "r" <-{ IntOp i32 } i2v 0 i32 ;
        "x" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp u64) ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("x") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) ;
        "r" <-{ IntOp i32 } Call (global_rocq_tail0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ;
          UnOp (CastOp $ IntOp i64) (IntOp u32) (i2v 4294967295 u32) ;
          i2v 32 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_tail0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ;
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 65535 i32) ;
          i2v 16 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_tail0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ;
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 255 i32) ; i2v 8 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_tail0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ;
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 15 i32) ; i2v 4 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_tail0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ;
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 3 i32) ; i2v 2 i32 ] ;
        "r" <-{ IntOp i32 } Call (global_rocq_tail0_step) [@{expr} &("x") ;
          use{IntOp i32} ("r") ;
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32) ; i2v 1 i32 ] ;
        Return ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("r"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_mulc_carry]. *)
  Definition impl_rocq_mulc_carry : function := {|
    f_args := [
      ("lr", void*);
      ("hr", void*);
      ("l", it_layout u64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        !{PtrOp} ("lr") <-{ IntOp u64 }
          (use{IntOp u64} (!{PtrOp} ("lr"))) +{IntOp u64, IntOp u64} (use{IntOp u64} ("l")) ;
        if{IntOp i32, None}: (use{IntOp u64} (!{PtrOp} ("lr"))) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("l"))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        !{PtrOp} ("hr") <-{ IntOp u64 }
          (use{IntOp u64} (!{PtrOp} ("hr"))) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_div21_step]. *)
  Definition impl_rocq_div21_step : function := {|
    f_args := [
      ("nh", void*);
      ("nl", void*);
      ("q", void*);
      ("y", it_layout u64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        !{PtrOp} ("nl") <-{ IntOp u64 }
          (use{IntOp u64} (!{PtrOp} ("nl"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        !{PtrOp} ("nh") <-{ IntOp u64 }
          ((use{IntOp u64} (!{PtrOp} ("nh"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) |{IntOp u64, IntOp u64} ((use{IntOp u64} (!{PtrOp} ("nl"))) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 63 i32))) ;
        !{PtrOp} ("q") <-{ IntOp u64 }
          (use{IntOp u64} (!{PtrOp} ("q"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        if{IntOp i32, None}: (use{IntOp u64} (!{PtrOp} ("nh"))) ≥{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("y"))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        !{PtrOp} ("q") <-{ IntOp u64 }
          (use{IntOp u64} (!{PtrOp} ("q"))) |{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        !{PtrOp} ("nh") <-{ IntOp u64 }
          (use{IntOp u64} (!{PtrOp} ("nh"))) -{IntOp u64, IntOp u64} (use{IntOp u64} ("y")) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [uint63_mulc]. *)
  Definition impl_uint63_mulc (global_rocq_mulc_carry global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("x", it_layout i64);
      ("y", it_layout i64);
      ("h", void*)
    ];
    f_local_vars := [
      ("lx", it_layout u64);
      ("hy", it_layout u64);
      ("hr", it_layout u64);
      ("hx", it_layout u64);
      ("ly", it_layout u64);
      ("lr", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "x" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp u64) ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("x") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) ;
        "y" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp u64) ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("y") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) ;
        "lx" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i64) ((use{IntOp i64} ("x")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp u32) (i2v 4294967295 u32))) ;
        "ly" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i64) ((use{IntOp i64} ("y")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp u32) (i2v 4294967295 u32))) ;
        "hx" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i64) ((use{IntOp i64} ("x")) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 32 i32))) ;
        "hy" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i64) ((use{IntOp i64} ("y")) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 32 i32))) ;
        "hr" <-{ IntOp u64 }
          (use{IntOp u64} ("hx")) ×{IntOp u64, IntOp u64} (use{IntOp u64} ("hy")) ;
        "lr" <-{ IntOp u64 }
          (use{IntOp u64} ("lx")) ×{IntOp u64, IntOp u64} (use{IntOp u64} ("ly")) ;
        "lx" <-{ IntOp u64 }
          (use{IntOp u64} ("lx")) ×{IntOp u64, IntOp u64} (use{IntOp u64} ("hy")) ;
        "ly" <-{ IntOp u64 }
          (use{IntOp u64} ("ly")) ×{IntOp u64, IntOp u64} (use{IntOp u64} ("hx")) ;
        "hr" <-{ IntOp u64 }
          (use{IntOp u64} ("hr")) +{IntOp u64, IntOp u64} (((use{IntOp u64} ("lx")) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 32 i32))) +{IntOp u64, IntOp u64} ((use{IntOp u64} ("ly")) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 32 i32)))) ;
        "lx" <-{ IntOp u64 }
          (use{IntOp u64} ("lx")) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 32 i32)) ;
        expr: (Call (global_rocq_mulc_carry) [@{expr} &("lr") ;
        &("hr") ;
        use{IntOp u64} ("lx") ]) ;
        "ly" <-{ IntOp u64 }
          (use{IntOp u64} ("ly")) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 32 i32)) ;
        expr: (Call (global_rocq_mulc_carry) [@{expr} &("lr") ;
        &("hr") ;
        use{IntOp u64} ("ly") ]) ;
        "hr" <-{ IntOp u64 }
          ((use{IntOp u64} ("hr")) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) |{IntOp u64, IntOp u64} ((use{IntOp u64} ("lr")) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 63 i32))) ;
        !{PtrOp} ("h") <-{ IntOp i64 }
          (Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (use{IntOp u64} ("hr"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        Return ((Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (use{IntOp u64} ("lr"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $∅
    )%E
  |}.

  (* Definition of function [uint63_div21_aux]. *)
  Definition impl_uint63_div21_aux (global_rocq_div21_step global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("xh", it_layout i64);
      ("xl", it_layout i64);
      ("y", it_layout i64);
      ("ql", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("q", it_layout u64);
      ("nl", it_layout u64);
      ("nh", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "nh" <-{ IntOp u64 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("xh") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        "nl" <-{ IntOp u64 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("xl") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        "y" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp u64) ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("y") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) ;
        "q" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        "i" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp i32} ("i")) <{IntOp i32, IntOp i32, i32} (i2v 63 i32)
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        expr: (Call (global_rocq_div21_step) [@{expr} &("nh") ;
        &("nl") ;
        &("q") ;
        UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} ("y")) ]) ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#3" :=
        !{PtrOp} ("ql") <-{ IntOp i64 }
          (Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (use{IntOp u64} ("q"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        Return ((Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (use{IntOp u64} ("nh"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $
      <[ "__cerb_continue0" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [uint63_div21]. *)
  Definition impl_uint63_div21 (global_rocq_u64_of_value global_uint63_div21_aux : loc): function := {|
    f_args := [
      ("xh", it_layout i64);
      ("xl", it_layout i64);
      ("y", it_layout i64);
      ("ql", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("y") ]) ≤{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("xh") ])
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        !{PtrOp} ("ql") <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        Return ((UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $
      <[ "#2" :=
        Return (Call (global_uint63_div21_aux) [@{expr} use{IntOp i64} ("xh") ;
               use{IntOp i64} ("xl") ; use{IntOp i64} ("y") ;
               use{PtrOp} ("ql") ])
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_prim_apply1]. *)
  Definition impl_rocq_prim_apply1 (global_rocq_check_stack global_step_APPLY1 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "global_data"))) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        expr: (Call (global_step_APPLY1) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_prim_apply3]. *)
  Definition impl_rocq_prim_apply3 (global_rocq_check_stack global_step_APPLY3 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "global_data"))) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        expr: (Call (global_step_APPLY3) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_alloc_carry]. *)
  Definition impl_rocq_alloc_carry (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("c", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (IfE (IntOp i32)
          (use{IntOp i32} ("c")) (i2v 2 i32) (i2v 1 i32)) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_alloc_pair_mulc]. *)
  Definition impl_rocq_alloc_pair_mulc (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 1 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_alloc_pair_sp]. *)
  Definition impl_rocq_alloc_pair_sp (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 1 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_addc]. *)
  Definition impl_rocq_int63_addc (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32);
      ("swap_accu_sp_tmp__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) +{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ])) -{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        "c" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) <{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        "swap_accu_sp_tmp__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("swap_accu_sp_tmp__") ;
        Return (use{IntOp i32} ("c"))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_addcarryc]. *)
  Definition impl_rocq_int63_addcarryc (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32);
      ("swap_accu_sp_tmp__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) +{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ])) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        "c" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) ≤{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        "swap_accu_sp_tmp__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("swap_accu_sp_tmp__") ;
        Return (use{IntOp i32} ("c"))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_subc]. *)
  Definition impl_rocq_int63_subc (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32);
      ("swap_accu_sp_tmp__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "c" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) <{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) -{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ])) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        "swap_accu_sp_tmp__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("swap_accu_sp_tmp__") ;
        Return (use{IntOp i32} ("c"))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_subcarryc]. *)
  Definition impl_rocq_int63_subcarryc (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32);
      ("swap_accu_sp_tmp__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "c" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) ≤{IntOp u64, IntOp u64, i32} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_value_of_u64) [@{expr} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) -{IntOp u64, IntOp u64} (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ])) -{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ] ;
        "swap_accu_sp_tmp__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("swap_accu_sp_tmp__") ;
        Return (use{IntOp i32} ("c"))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_mulc]. *)
  Definition impl_rocq_int63_mulc (global_uint63_mulc : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("h", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_uint63_mulc) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
          &("h") ] ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("h") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_uint63_div]. *)
  Definition impl_rocq_uint63_div (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("x", it_layout i64);
      ("y", it_layout i64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Return ((Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("x") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) /{IntOp u64, IntOp u64} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("y") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_uint63_mod]. *)
  Definition impl_rocq_uint63_mod (global_rocq_u64_of_value global_rocq_value_of_u64 : loc): function := {|
    f_args := [
      ("x", it_layout i64);
      ("y", it_layout i64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Return ((Call (global_rocq_value_of_u64) [@{expr} (UnOp (CastOp $ IntOp u64) (IntOp u64) (((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("x") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))) %{IntOp u64, IntOp u64} ((Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ("y") ]) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32))))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ]) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_diveucl_c]. *)
  Definition impl_rocq_int63_diveucl_c (global_rocq_uint63_div global_rocq_uint63_mod : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("swap_accu_sp_tmp__", it_layout i64);
      ("swap_accu_sp_tmp2__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_uint63_div) [@{expr} use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ] ;
        "swap_accu_sp_tmp__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("swap_accu_sp_tmp__") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_uint63_mod) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ] ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        "swap_accu_sp_tmp2__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("swap_accu_sp_tmp2__") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_diveucl_test]. *)
  Definition impl_rocq_int63_diveucl_test (global_rocq_u64_of_value : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "b" <-{ IntOp i32 }
          (Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ={IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Return (use{IntOp i32} ("b"))
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_diveucl_0]. *)
  Definition impl_rocq_int63_diveucl_0 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_div21]. *)
  Definition impl_rocq_int63_div21 (global_uint63_div21 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("ql", it_layout i64);
      ("swap_accu_sp_tmp__", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_uint63_div21) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
          &("ql") ] ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ("ql") ;
        "swap_accu_sp_tmp__" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ("swap_accu_sp_tmp__") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_addmuldiv]. *)
  Definition impl_rocq_int63_addmuldiv (global_uint63_addmuldiv : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_uint63_addmuldiv) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ] ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_head0]. *)
  Definition impl_rocq_int63_head0 (global_rocq_u64_of_value global_uint63_head0 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_uint63_head0) [@{expr} Call (global_rocq_u64_of_value) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ] ] ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_int63_tail0]. *)
  Definition impl_rocq_int63_tail0 (global_uint63_tail0 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_uint63_tail0) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ] ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKADDCINT63]. *)
  Definition impl_step_CHECKADDCINT63 (global_rocq_alloc_carry global_rocq_int63_addc global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        "c" <-{ IntOp i32 }
          Call (global_rocq_int63_addc) [@{expr} use{PtrOp} ("s") ] ;
        expr: (Call (global_rocq_alloc_carry) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("c") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKADDCARRYCINT63]. *)
  Definition impl_step_CHECKADDCARRYCINT63 (global_rocq_alloc_carry global_rocq_int63_addcarryc global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        "c" <-{ IntOp i32 }
          Call (global_rocq_int63_addcarryc) [@{expr} use{PtrOp} ("s") ] ;
        expr: (Call (global_rocq_alloc_carry) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("c") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKSUBCINT63]. *)
  Definition impl_step_CHECKSUBCINT63 (global_rocq_alloc_carry global_rocq_int63_subc global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        "c" <-{ IntOp i32 }
          Call (global_rocq_int63_subc) [@{expr} use{PtrOp} ("s") ] ;
        expr: (Call (global_rocq_alloc_carry) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("c") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKSUBCARRYCINT63]. *)
  Definition impl_step_CHECKSUBCARRYCINT63 (global_rocq_alloc_carry global_rocq_int63_subcarryc global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("c", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        "c" <-{ IntOp i32 }
          Call (global_rocq_int63_subcarryc) [@{expr} use{PtrOp} ("s") ] ;
        expr: (Call (global_rocq_alloc_carry) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("c") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKMULCINT63]. *)
  Definition impl_step_CHECKMULCINT63 (global_rocq_alloc_pair_mulc global_rocq_int63_mulc global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_mulc) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_alloc_pair_mulc) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKDIVEUCLINT63]. *)
  Definition impl_step_CHECKDIVEUCLINT63 (global_rocq_alloc_pair_sp global_rocq_int63_diveucl_0 global_rocq_int63_diveucl_c global_rocq_int63_diveucl_test global_rocq_prim_apply2 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("b", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#1" :=
        "b" <-{ IntOp i32 }
          Call (global_rocq_int63_diveucl_test) [@{expr} use{PtrOp} ("s") ] ;
        if{IntOp i32, Some "#2"}: use{IntOp i32} ("b")
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#2" :=
        expr: (Call (global_rocq_alloc_pair_sp) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_int63_diveucl_0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#2"
      ]> $
      <[ "#4" :=
        expr: (Call (global_rocq_int63_diveucl_c) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#2"
      ]> $
      <[ "#5" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_rocq_prim_apply2) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKDIV21INT63]. *)
  Definition impl_step_CHECKDIV21INT63 (global_rocq_alloc_pair_sp global_rocq_int63_div21 global_rocq_prim_apply3 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: ((((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_div21) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_alloc_pair_sp) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply3) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKADDMULDIVINT63]. *)
  Definition impl_step_CHECKADDMULDIVINT63 (global_rocq_int63_addmuldiv global_rocq_prim_apply3 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: ((((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))) &&{IntOp i32, IntOp i32, i32} (((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32))) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_addmuldiv) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply3) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKHEAD0INT63]. *)
  Definition impl_step_CHECKHEAD0INT63 (global_rocq_int63_head0 global_rocq_prim_apply1 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: ((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_head0) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply1) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CHECKTAIL0INT63]. *)
  Definition impl_step_CHECKTAIL0INT63 (global_rocq_int63_tail0 global_rocq_prim_apply1 : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: ((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) !={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_int63_tail0) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_prim_apply1) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
