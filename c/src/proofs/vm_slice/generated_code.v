From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_slice.c]. *)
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

  (* Definition of function [rocq_pop_frame]. *)
  Definition impl_rocq_pop_frame (global_copy_alloc_id : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (PtrOp) (Call (global_copy_alloc_id) [@{expr} UnOp (CastOp $ IntOp uintptr_t) (IntOp i64) ((UnOp (CastOp $ IntOp i64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)))) -{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ;
          use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc") ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 } IfE
          (IntOp i32)
          ((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC0]. *)
  Definition impl_step_ACC0 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC1]. *)
  Definition impl_step_ACC1 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC2]. *)
  Definition impl_step_ACC2 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC3]. *)
  Definition impl_step_ACC3 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC4]. *)
  Definition impl_step_ACC4 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 4 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC5]. *)
  Definition impl_step_ACC5 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 5 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC6]. *)
  Definition impl_step_ACC6 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 6 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC7]. *)
  Definition impl_step_ACC7 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 7 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACC]. *)
  Definition impl_step_ACC : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_PUSH]. *)
  Definition impl_step_PUSH : function := {|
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

  (* Definition of function [step_MAKEBLOCK1]. *)
  Definition impl_step_MAKEBLOCK1 (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("block", it_layout i64);
      ("tag", it_layout u32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "tag" <-{ IntOp u32 }
          UnOp (CastOp $ IntOp u32) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32) ;
          use{IntOp u32} ("tag") ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_MAKEBLOCK2]. *)
  Definition impl_step_MAKEBLOCK2 (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("block", it_layout i64);
      ("tag", it_layout u32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "tag" <-{ IntOp u32 }
          UnOp (CastOp $ IntOp u32) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32) ;
          use{IntOp u32} ("tag") ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_MAKEBLOCK3]. *)
  Definition impl_step_MAKEBLOCK3 (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("block", it_layout i64);
      ("tag", it_layout u32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "tag" <-{ IntOp u32 }
          UnOp (CastOp $ IntOp u32) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32) ;
          use{IntOp u32} ("tag") ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_MAKEBLOCK4]. *)
  Definition impl_step_MAKEBLOCK4 (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("block", it_layout i64);
      ("tag", it_layout u32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "tag" <-{ IntOp u32 }
          UnOp (CastOp $ IntOp u32) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 4 i32) ;
          use{IntOp u32} ("tag") ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_MAKEBLOCK]. *)
  Definition impl_step_MAKEBLOCK (global_caml_atom_table global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("wosize", it_layout u64);
      ("block", it_layout i64);
      ("tag", it_layout u32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "wosize" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "tag" <-{ IntOp u32 }
          UnOp (CastOp $ IntOp u32) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        if{IntOp i32, None}: (use{IntOp u64} ("wosize")) ={IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((UnOp (CastOp $ PtrOp) (PtrOp) (&((!{PtrOp} (global_caml_atom_table)) at_offset{it_layout u64, PtrOp, IntOp u32} (use{IntOp u32} ("tag"))))) at_offset{it_layout u64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        Return (VOID)
      ]> $
      <[ "#10" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp u64} ("wosize")) ≤{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 256 i32))
        then
        Goto "#3"
        else
        Goto "#7"
      ]> $
      <[ "#3" :=
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          use{IntOp u64} ("wosize") ; use{IntOp u32} ("tag") ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32) ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("wosize"))
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i")) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#6" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        Return (VOID)
      ]> $
      <[ "#7" :=
        "block" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} use{IntOp u64} ("wosize") ;
          use{IntOp u32} ("tag") ] ;
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32) ;
        Goto "#8"
      ]> $
      <[ "#8" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("wosize"))
        then
        Goto "#9"
        else
        Goto "#10"
      ]> $
      <[ "#9" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ;
        use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue1"
      ]> $
      <[ "__cerb_continue0" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#4"
      ]> $
      <[ "__cerb_continue1" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#8"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_APPLY]. *)
  Definition impl_step_APPLY : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) ((use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) -{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_APPLY1]. *)
  Definition impl_step_APPLY1 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("arg1", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Goto "apply1"
      ]> $
      <[ "apply1" :=
        "arg1" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg1") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (PtrOp) (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_APPLY2]. *)
  Definition impl_step_APPLY2 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("arg1", it_layout i64);
      ("arg2", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Goto "apply2"
      ]> $
      <[ "apply2" :=
        "arg1" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        "arg2" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg1") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg2") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (PtrOp) (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 4 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_APPLY3]. *)
  Definition impl_step_APPLY3 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("arg3", it_layout i64);
      ("arg1", it_layout i64);
      ("arg2", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Goto "apply3"
      ]> $
      <[ "apply3" :=
        "arg1" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        "arg2" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        "arg3" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg1") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg2") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg3") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (PtrOp) (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 4 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 5 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 2 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_APPLY4]. *)
  Definition impl_step_APPLY4 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("arg3", it_layout i64);
      ("arg1", it_layout i64);
      ("arg2", it_layout i64);
      ("arg4", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "arg1" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32)) ;
        "arg2" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) ;
        "arg3" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        "arg4" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg1") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg2") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg3") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32) <-{ IntOp i64 }
          use{IntOp i64} ("arg4") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 4 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (PtrOp) (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 5 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 6 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args"))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 3 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_RETURN]. *)
  Definition impl_step_RETURN (global_rocq_pop_frame : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        if{IntOp i32, None}: (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args")) >{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 }
          (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args")) -{IntOp i64, IntOp i64} (i2v 1 i64) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_rocq_pop_frame) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_grab_closure]. *)
  Definition impl_rocq_grab_closure (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("num_args", it_layout u64)
    ];
    f_local_vars := [
      ("i", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: ((use{IntOp u64} ("num_args")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32))) ≤{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 256 i32))
        then
        Goto "#1"
        else
        Goto "#5"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          (use{IntOp u64} ("num_args")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#2"
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("num_args"))
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} ((use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32))) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ;
        Goto "__cerb_continue2"
      ]> $
      <[ "#4" :=
        Return (VOID)
      ]> $
      <[ "#5" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} (use{IntOp u64} ("num_args")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ]) ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#6"
      ]> $
      <[ "#6" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("num_args"))
        then
        Goto "#7"
        else
        Goto "#8"
      ]> $
      <[ "#7" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} ((use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)))) ;
        use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ]) ;
        Goto "__cerb_continue3"
      ]> $
      <[ "#8" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue2" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#2"
      ]> $
      <[ "__cerb_continue3" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#6"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_GRAB]. *)
  Definition impl_step_GRAB (global_rocq_grab_closure global_rocq_pop_frame : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("required", it_layout i32);
      ("num_args", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "required" <-{ IntOp i32 }
          use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        if{IntOp i32, None}: (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args")) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (use{IntOp i32} ("required")))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "extra_args" <-{ IntOp i64 }
          (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args")) -{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (use{IntOp i32} ("required"))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        "num_args" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i64) ((UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) +{IntOp i64, IntOp i64} (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args"))) ;
        expr: (Call (global_rocq_grab_closure) [@{expr} use{PtrOp} ("s") ;
        use{IntOp u64} ("num_args") ]) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (i2v 3 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("num_args")) ;
        expr: (Call (global_rocq_pop_frame) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closure_alloc]. *)
  Definition impl_rocq_closure_alloc (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("nvars", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: ((i2v 2 i32) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) ≤{IntOp i32, IntOp i32, i32} (i2v 256 i32)
        then
        Goto "#1"
        else
        Goto "#5"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) ((i2v 2 i32) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        "i" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#2"
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("i")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nvars"))
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 2 i32)) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("i"))) ;
        Goto "__cerb_continue4"
      ]> $
      <[ "#4" :=
        Return (VOID)
      ]> $
      <[ "#5" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} UnOp (CastOp $ IntOp u64) (IntOp i32) ((i2v 2 i32) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        "i" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#6"
      ]> $
      <[ "#6" :=
        if{IntOp i32, None}: (use{IntOp i32} ("i")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nvars"))
        then
        Goto "#7"
        else
        Goto "#8"
      ]> $
      <[ "#7" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 2 i32))) ;
        use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("i"))) ]) ;
        Goto "__cerb_continue5"
      ]> $
      <[ "#8" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue4" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#2"
      ]> $
      <[ "__cerb_continue5" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#6"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CLOSURE]. *)
  Definition impl_step_CLOSURE (global_rocq_closure_alloc : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("nvars", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "nvars" <-{ IntOp i32 }
          use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        if{IntOp i32, Some "#1"}: (use{IntOp i32} ("nvars")) >{IntOp i32, IntOp i32, i32} (i2v 0 i32)
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_closure_alloc) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nvars") ]) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("nvars")) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_SWITCH]. *)
  Definition impl_step_SWITCH : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("index", it_layout i64);
      ("index_int", it_layout i64);
      ("sizes", it_layout u32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "sizes" <-{ IntOp u32 }
          UnOp (CastOp $ IntOp u32) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        if{IntOp i32, None}: ((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))
        then
        Goto "#1"
        else
        Goto "#5"
      ]> $
      <[ "#1" :=
        "index" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp u8) (use{IntOp u8} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout u8, PtrOp, IntOp i64} (UnOp NegOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp size_t) (i2v (it_layout i64).(ly_size) size_t))))) ;
        if{IntOp i32, Some "#2"}: (use{IntOp i64} ("index")) ={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 247 i32))
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i64} ((UnOp (CastOp $ IntOp i64) (IntOp u32) ((use{IntOp u32} ("sizes")) >>{IntOp u32, IntOp u32} (UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 8 i32)))) +{IntOp i64, IntOp i64} (use{IntOp i64} ("index"))))) ;
        Return (VOID)
      ]> $
      <[ "#3" :=
        "index" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32) ;
        Goto "#2"
      ]> $
      <[ "#4" :=
        Goto "#2"
      ]> $
      <[ "#5" :=
        "index_int" <-{ IntOp i64 } IfE (IntOp i32)
          ((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu")) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i64} (use{IntOp i64} ("index_int")))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_accumulate_small]. *)
  Definition impl_rocq_accumulate_small (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("size", it_layout u64);
      ("sz", it_layout u64)
    ];
    f_local_vars := [
      ("i", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          use{IntOp u64} ("sz") ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("size"))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i")) <-{ IntOp i64 }
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ;
        Goto "__cerb_continue6"
      ]> $
      <[ "#3" :=
        "i" <-{ IntOp u64 } use{IntOp u64} ("size") ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("sz"))
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i")) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue7"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue6" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue7" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_accumulate_shr]. *)
  Definition impl_rocq_accumulate_shr (global_caml_alloc_shr global_caml_initialize : loc): function := {|
    f_args := [
      ("s", void*);
      ("size", it_layout u64);
      ("sz", it_layout u64)
    ];
    f_local_vars := [
      ("i", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} use{IntOp u64} ("sz") ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("size"))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ;
        use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ]) ;
        Goto "__cerb_continue8"
      ]> $
      <[ "#3" :=
        "i" <-{ IntOp u64 } use{IntOp u64} ("size") ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("sz"))
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ;
        use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue9"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue8" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue9" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_accumulate_fill]. *)
  Definition impl_rocq_accumulate_fill (global_rocq_accumulate_shr global_rocq_accumulate_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("size", it_layout u64);
      ("sz", it_layout u64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp u64} ("sz")) ≤{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 256 i32))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_accumulate_small) [@{expr} use{PtrOp} ("s") ;
        use{IntOp u64} ("size") ;
        use{IntOp u64} ("sz") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_rocq_accumulate_shr) [@{expr} use{PtrOp} ("s") ;
        use{IntOp u64} ("size") ;
        use{IntOp u64} ("sz") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_ACCUMULATE]. *)
  Definition impl_step_ACCUMULATE (global_rocq_accumulate_fill global_rocq_pop_frame : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("size", it_layout u64);
      ("sz", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "size" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp u64) ((use{IntOp u64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_offset{it_layout u64, PtrOp, IntOp i32} (UnOp NegOp (IntOp i32) (i2v 1 i32)))) >>{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 10 i32))) ;
        "sz" <-{ IntOp u64 }
          ((use{IntOp u64} ("size")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args")))) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        expr: (Call (global_rocq_accumulate_fill) [@{expr} use{PtrOp} ("s") ;
        use{IntOp u64} ("size") ;
        use{IntOp u64} ("sz") ]) ;
        expr: (Call (global_rocq_pop_frame) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_STOP]. *)
  Definition impl_step_STOP (global_rocq_sp : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        global_rocq_sp <-{ PtrOp }
          use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") ;
        Return (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))
      ]> $∅
    )%E
  |}.
End code.
