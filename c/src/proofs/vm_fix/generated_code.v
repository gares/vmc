From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_fix.c]. *)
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

  (* Definition of function [rocq_is_accu]. *)
  Definition impl_rocq_is_accu : function := {|
    f_args := [
      ("v", it_layout i64)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Return ((((use{IntOp i64} ("v")) &{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32))) ={IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32))) &&{IntOp i32, IntOp i32, i32} ((UnOp (CastOp $ IntOp i32) (IntOp u8) (use{IntOp u8} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("v"))) at_offset{it_layout u8, PtrOp, IntOp i64} (UnOp NegOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp size_t) (i2v (it_layout i64).(ly_size) size_t)))))) ={IntOp i32, IntOp i32, i32} (i2v 247 i32)))
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_OFFSETCLOSURE0]. *)
  Definition impl_step_OFFSETCLOSURE0 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_PUSHOFFSETCLOSURE0]. *)
  Definition impl_step_PUSHOFFSETCLOSURE0 : function := {|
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
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_OFFSETCLOSURE1]. *)
  Definition impl_step_OFFSETCLOSURE1 : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_PUSHOFFSETCLOSURE1]. *)
  Definition impl_step_PUSHOFFSETCLOSURE1 : function := {|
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
          UnOp (CastOp $ IntOp i64) (PtrOp) ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 3 i32)) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_OFFSETCLOSURE]. *)
  Definition impl_step_OFFSETCLOSURE : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ×{IntOp i32, IntOp i32} (i2v 3 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_PUSHOFFSETCLOSURE]. *)
  Definition impl_step_PUSHOFFSETCLOSURE : function := {|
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
          UnOp (CastOp $ IntOp i64) (PtrOp) ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_neg_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ×{IntOp i32, IntOp i32} (i2v 3 i32))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_grabrec_partial]. *)
  Definition impl_rocq_grabrec_partial (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small global_rocq_pop_frame : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("num_args", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "num_args" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i64) ((UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) +{IntOp i64, IntOp i64} (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args"))) ;
        if{IntOp i32, Some "#1"}: ((use{IntOp u64} ("num_args")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32))) ≤{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 256 i32))
        then
        Goto "#2"
        else
        Goto "#6"
      ]> $
      <[ "#1" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_neg_offset{it_layout i32, PtrOp, IntOp i32} (i2v 3 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("num_args")) ;
        expr: (Call (global_rocq_pop_frame) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          (use{IntOp u64} ("num_args")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#3"
      ]> $
      <[ "#3" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("num_args"))
        then
        Goto "#4"
        else
        Goto "#5"
      ]> $
      <[ "#4" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} ((use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32))) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#5" :=
        Goto "#1"
      ]> $
      <[ "#6" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} (use{IntOp u64} ("num_args")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ]) ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#7"
      ]> $
      <[ "#7" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("num_args"))
        then
        Goto "#8"
        else
        Goto "#9"
      ]> $
      <[ "#8" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} ((use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)))) ;
        use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ]) ;
        Goto "__cerb_continue1"
      ]> $
      <[ "#9" :=
        Goto "#1"
      ]> $
      <[ "__cerb_continue0" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#3"
      ]> $
      <[ "__cerb_continue1" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#7"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_grabrec_closure]. *)
  Definition impl_rocq_grabrec_closure (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("rec_pos", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: ((use{IntOp i32} ("rec_pos")) +{IntOp i32, IntOp i32} (i2v 3 i32)) ≤{IntOp i32, IntOp i32, i32} (i2v 256 i32)
        then
        Goto "#2"
        else
        Goto "#6"
      ]> $
      <[ "#1" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) ((use{IntOp i32} ("rec_pos")) +{IntOp i32, IntOp i32} (i2v 3 i32)) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#3"
      ]> $
      <[ "#3" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("rec_pos")))
        then
        Goto "#4"
        else
        Goto "#5"
      ]> $
      <[ "#4" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} ((use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32))) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue2"
      ]> $
      <[ "#5" :=
        Goto "#1"
      ]> $
      <[ "#6" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} UnOp (CastOp $ IntOp u64) (IntOp i32) ((use{IntOp i32} ("rec_pos")) +{IntOp i32, IntOp i32} (i2v 3 i32)) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env") ]) ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32) ;
        Goto "#7"
      ]> $
      <[ "#7" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("rec_pos")))
        then
        Goto "#8"
        else
        Goto "#9"
      ]> $
      <[ "#8" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp u64} ((use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)))) ;
        use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue3"
      ]> $
      <[ "#9" :=
        Goto "#1"
      ]> $
      <[ "__cerb_continue2" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#3"
      ]> $
      <[ "__cerb_continue3" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (i2v 1 u64) ;
        Goto "#7"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_grabrec_atom]. *)
  Definition impl_rocq_grabrec_atom (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("block", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 4 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_grabrec_accu]. *)
  Definition impl_rocq_grabrec_accu (global_accumulate global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small global_rocq_pop_frame : loc): function := {|
    f_args := [
      ("s", void*);
      ("sz", it_layout u64)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("block", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (use{IntOp u64} ("sz")) ≤{IntOp u64, IntOp u64, i32} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 256 i32))
        then
        Goto "#2"
        else
        Goto "#6"
      ]> $
      <[ "#1" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) (use{PtrOp} (global_accumulate)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ("block") ;
        expr: (Call (global_rocq_pop_frame) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          use{IntOp u64} ("sz") ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32) ;
        Goto "#3"
      ]> $
      <[ "#3" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("sz"))
        then
        Goto "#4"
        else
        Goto "#5"
      ]> $
      <[ "#4" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i")) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue4"
      ]> $
      <[ "#5" :=
        Goto "#1"
      ]> $
      <[ "#6" :=
        "block" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} use{IntOp u64} ("sz") ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]) ;
        "i" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32) ;
        Goto "#7"
      ]> $
      <[ "#7" :=
        if{IntOp i32, None}: (use{IntOp u64} ("i")) <{IntOp u64, IntOp u64, i32} (use{IntOp u64} ("sz"))
        then
        Goto "#8"
        else
        Goto "#9"
      ]> $
      <[ "#8" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp u64} (use{IntOp u64} ("i"))) ;
        use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue5"
      ]> $
      <[ "#9" :=
        Goto "#1"
      ]> $
      <[ "__cerb_continue4" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Goto "#3"
      ]> $
      <[ "__cerb_continue5" :=
        "i" <-{ IntOp u64 }
          (use{IntOp u64} ("i")) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) ;
        Goto "#7"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_grabrec_env]. *)
  Definition impl_rocq_grabrec_env : function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "env" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((UnOp (CastOp $ IntOp i32) (IntOp i64) (IfE
          (IntOp i32)
          ((use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32))) ≥{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))
          ((use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))
          (UnOp NotIntOp (IntOp i64) ((UnOp NotIntOp (IntOp i64) (use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "env"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)))) >>{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))))) -{IntOp i32, IntOp i32} (i2v 2 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_grabrec_accumulator]. *)
  Definition impl_rocq_grabrec_accumulator (global_rocq_grabrec_accu global_rocq_grabrec_atom global_rocq_grabrec_closure : loc): function := {|
    f_args := [
      ("s", void*);
      ("rec_pos", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout u64);
      ("sz", it_layout u64);
      ("block", it_layout i64);
      ("num_args", it_layout u64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        expr: (Call (global_rocq_grabrec_closure) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("rec_pos") ]) ;
        expr: (Call (global_rocq_grabrec_atom) [@{expr} use{PtrOp} ("s") ]) ;
        "num_args" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i64) ((use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args")) -{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (use{IntOp i32} ("rec_pos")))) ;
        "sz" <-{ IntOp u64 }
          (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32)) +{IntOp u64, IntOp u64} (use{IntOp u64} ("num_args")) ;
        expr: (Call (global_rocq_grabrec_accu) [@{expr} use{PtrOp} ("s") ;
        use{IntOp u64} ("sz") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_GRABREC]. *)
  Definition impl_step_GRABREC (global_rocq_grabrec_accumulator global_rocq_grabrec_env global_rocq_grabrec_partial global_rocq_is_accu : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("rec_pos", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "rec_pos" <-{ IntOp i32 }
          use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        if{IntOp i32, None}: ((UnOp (CastOp $ IntOp i64) (IntOp i32) (use{IntOp i32} ("rec_pos"))) ≤{IntOp i64, IntOp i64, i32} (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args"))) &&{IntOp i32, IntOp i32, i32} ((i2v 0 i32) ={IntOp i32, IntOp i32, i32} (Call (global_rocq_is_accu) [@{expr} use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("rec_pos"))) ]))
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_grabrec_env) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "extra_args")) <{IntOp i64, IntOp i64, i32} (UnOp (CastOp $ IntOp i64) (IntOp i32) (use{IntOp i32} ("rec_pos")))
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_grabrec_partial) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        expr: (Call (global_rocq_grabrec_accumulator) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("rec_pos") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurerec_types]. *)
  Definition impl_rocq_closurerec_types (global_caml_alloc_shr global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfuncs", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (use{IntOp i32} ("nfuncs")) ≤{IntOp i32, IntOp i32, i32} (i2v 256 i32)
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#1" :=
        "i" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#2"
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("i")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nfuncs"))
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("i")) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ("i"))))) ;
        Goto "__cerb_continue6"
      ]> $
      <[ "#4" :=
        Return (VOID)
      ]> $
      <[ "#5" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("nfuncs")) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 251 i32) ] ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("nfuncs")) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 251 i32) ] ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue6" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#2"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurerec_alloc]. *)
  Definition impl_rocq_closurerec_alloc (global_caml_alloc_shr global_caml_initialize global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfuncs", it_layout i32);
      ("nvars", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (((use{IntOp i32} ("nfuncs")) ×{IntOp i32, IntOp i32} (i2v 3 i32)) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) ≤{IntOp i32, IntOp i32, i32} (i2v 256 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (((use{IntOp i32} ("nfuncs")) ×{IntOp i32, IntOp i32} (i2v 3 i32)) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((((use{IntOp i32} ("nfuncs")) ×{IntOp i32, IntOp i32} (i2v 3 i32)) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) -{IntOp i32, IntOp i32} (i2v 1 i32)) <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} UnOp (CastOp $ IntOp u64) (IntOp i32) (((use{IntOp i32} ("nfuncs")) ×{IntOp i32, IntOp i32} (i2v 3 i32)) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((((use{IntOp i32} ("nfuncs")) ×{IntOp i32, IntOp i32} (i2v 3 i32)) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) -{IntOp i32, IntOp i32} (i2v 1 i32))) ;
        use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurerec_funs]. *)
  Definition impl_rocq_closurerec_funs : function := {|
    f_args := [
      ("s", void*);
      ("nfuncs", it_layout i32);
      ("nvars", it_layout i32);
      ("p", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        !{PtrOp} ("p") <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 0 i32)))) ;
        "p" <-{ PtrOp }
          (use{PtrOp} ("p")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ("p") <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (((use{IntOp i32} ("nfuncs")) ×{IntOp i32, IntOp i32} (i2v 3 i32)) -{IntOp i32, IntOp i32} (i2v 1 i32))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        "p" <-{ PtrOp }
          (use{PtrOp} ("p")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        "i" <-{ IntOp i32 } i2v 1 i32 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp i32} ("i")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nfuncs"))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        !{PtrOp} ("p") <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (IntOp u64) (UnOp (CastOp $ IntOp u64) (IntOp u64) ((((UnOp (CastOp $ IntOp u64) (IntOp i32) ((use{IntOp i32} ("i")) ×{IntOp i32, IntOp i32} (i2v 3 i32))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 10 i32))) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 0 i32))) +{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp u32) (UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 249 i32))))) ;
        "p" <-{ PtrOp }
          (use{PtrOp} ("p")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ("p") <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ("i"))))) ;
        "p" <-{ PtrOp }
          (use{PtrOp} ("p")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ("p") <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) ((((use{IntOp i32} ("nfuncs")) -{IntOp i32, IntOp i32} (use{IntOp i32} ("i"))) ×{IntOp i32, IntOp i32} (i2v 3 i32)) -{IntOp i32, IntOp i32} (i2v 1 i32))) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        "p" <-{ PtrOp }
          (use{PtrOp} ("p")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue7"
      ]> $
      <[ "#3" :=
        Return (use{PtrOp} ("p"))
      ]> $
      <[ "__cerb_continue7" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurerec_fvs]. *)
  Definition impl_rocq_closurerec_fvs (global_caml_initialize : loc): function := {|
    f_args := [
      ("s", void*);
      ("p", void*);
      ("nfuncs", it_layout i32);
      ("nvars", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (((use{IntOp i32} ("nfuncs")) ×{IntOp i32, IntOp i32} (i2v 3 i32)) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) ≤{IntOp i32, IntOp i32, i32} (i2v 256 i32)
        then
        Goto "#1"
        else
        Goto "#5"
      ]> $
      <[ "#1" :=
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
        !{PtrOp} ("p") <-{ IntOp i64 }
          use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ;
        "p" <-{ PtrOp }
          (use{PtrOp} ("p")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue8"
      ]> $
      <[ "#4" :=
        Return (VOID)
      ]> $
      <[ "#5" :=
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
        expr: (Call (global_caml_initialize) [@{expr} use{PtrOp} ("p") ;
        use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        "p" <-{ PtrOp }
          (use{PtrOp} ("p")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        Goto "__cerb_continue9"
      ]> $
      <[ "#8" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue8" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#2"
      ]> $
      <[ "__cerb_continue9" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#6"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurerec_block]. *)
  Definition impl_rocq_closurerec_block (global_rocq_closurerec_alloc global_rocq_closurerec_funs global_rocq_closurerec_fvs : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfuncs", it_layout i32);
      ("nvars", it_layout i32);
      ("start", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        expr: (Call (global_rocq_closurerec_alloc) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfuncs") ;
        use{IntOp i32} ("nvars") ]) ;
        "p" <-{ PtrOp }
          UnOp (CastOp $ PtrOp) (PtrOp) (&((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32))) ;
        "p" <-{ PtrOp }
          Call (global_rocq_closurerec_funs) [@{expr} use{PtrOp} ("s") ;
          use{IntOp i32} ("nfuncs") ; use{IntOp i32} ("nvars") ;
          use{PtrOp} ("p") ] ;
        expr: (Call (global_rocq_closurerec_fvs) [@{expr} use{PtrOp} ("s") ;
        use{PtrOp} ("p") ;
        use{IntOp i32} ("nfuncs") ;
        use{IntOp i32} ("nvars") ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ("nfuncs")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("start")) ×{IntOp i32, IntOp i32} (i2v 3 i32))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurerec_rest]. *)
  Definition impl_rocq_closurerec_rest (global_rocq_closurerec_block global_rocq_closurerec_types : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfuncs", it_layout i32);
      ("nvars", it_layout i32);
      ("start", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        expr: (Call (global_rocq_closurerec_types) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfuncs") ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ("nfuncs")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        expr: (Call (global_rocq_closurerec_block) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfuncs") ;
        use{IntOp i32} ("nvars") ;
        use{IntOp i32} ("start") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CLOSUREREC]. *)
  Definition impl_step_CLOSUREREC (global_rocq_closurerec_rest : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("nfuncs", it_layout i32);
      ("start", it_layout i32);
      ("nvars", it_layout i32);
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "nfuncs" <-{ IntOp i32 }
          use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "nvars" <-{ IntOp i32 }
          use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "start" <-{ IntOp i32 }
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
        expr: (Call (global_rocq_closurerec_rest) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfuncs") ;
        use{IntOp i32} ("nvars") ;
        use{IntOp i32} ("start") ]) ;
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
End code.
