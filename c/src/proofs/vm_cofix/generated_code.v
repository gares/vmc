From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_cofix.c]. *)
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

  (* Definition of function [step_SETFIELD]. *)
  Definition impl_step_SETFIELD (global_caml_modify : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        expr: (Call (global_caml_modify) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")))) ;
        use{IntOp i64} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_accu]. *)
  Definition impl_rocq_closurecofix_accu (global_accumulate global_rocq_alloc_small : loc): function := {|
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
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 3 i32) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) (use{PtrOp} (global_accumulate)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_accus]. *)
  Definition impl_rocq_closurecofix_accus (global_rocq_closurecofix_accu : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp i32} ("i")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nfunc"))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        expr: (Call (global_rocq_closurecofix_accu) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue0" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_small]. *)
  Definition impl_rocq_closurecofix_small (global_rocq_alloc_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32)
    ];
    f_local_vars := [
      ("j", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("size")) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        "j" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp i32} ("j")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nfunc"))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 2 i32)) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("j"))) ;
        Goto "__cerb_continue1"
      ]> $
      <[ "#3" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("size")) -{IntOp i32, IntOp i32} (i2v 1 i32)) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("nfunc"))) ;
        "j" <-{ IntOp i32 }
          (use{IntOp i32} ("nfunc")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        if{IntOp i32, None}: (use{IntOp i32} ("j")) ≤{IntOp i32, IntOp i32, i32} ((use{IntOp i32} ("nfunc")) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars")))
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 1 i32)) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("j"))) ;
        Goto "__cerb_continue2"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue1" :=
        "j" <-{ IntOp i32 }
          (use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue2" :=
        "j" <-{ IntOp i32 }
          (use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_shr]. *)
  Definition impl_rocq_closurecofix_shr (global_caml_alloc_shr global_caml_initialize : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32)
    ];
    f_local_vars := [
      ("j", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          Call (global_caml_alloc_shr) [@{expr} UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} ("size")) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 247 i32) ] ;
        "j" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp i32} ("j")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nfunc"))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 2 i32))) ;
        use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("j"))) ]) ;
        Goto "__cerb_continue3"
      ]> $
      <[ "#3" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("size")) -{IntOp i32, IntOp i32} (i2v 1 i32))) ;
        use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("nfunc"))) ]) ;
        "j" <-{ IntOp i32 }
          (use{IntOp i32} ("nfunc")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#4"
      ]> $
      <[ "#4" :=
        if{IntOp i32, None}: (use{IntOp i32} ("j")) ≤{IntOp i32, IntOp i32, i32} ((use{IntOp i32} ("nfunc")) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars")))
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        expr: (Call (global_caml_initialize) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} ((use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 1 i32))) ;
        use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("j"))) ]) ;
        Goto "__cerb_continue4"
      ]> $
      <[ "#6" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue3" :=
        "j" <-{ IntOp i32 }
          (use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue4" :=
        "j" <-{ IntOp i32 }
          (use{IntOp i32} ("j")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#4"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_clos]. *)
  Definition impl_rocq_closurecofix_clos (global_rocq_closurecofix_shr global_rocq_closurecofix_small : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32);
      ("i", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, Some "#1"}: (use{IntOp i32} ("size")) ≤{IntOp i32, IntOp i32, i32} (i2v 256 i32)
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#1" :=
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          UnOp (CastOp $ IntOp i64) (PtrOp) ((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ("i"))))) ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) <-{ IntOp i64 }
          (UnOp (CastOp $ IntOp i64) (IntOp u64) ((UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 2 i32)) <<{IntOp u64, IntOp u64} (UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32)))) +{IntOp i64, IntOp i64} (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_rocq_closurecofix_small) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ;
        use{IntOp i32} ("nvars") ;
        use{IntOp i32} ("size") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_closurecofix_shr) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ;
        use{IntOp i32} ("nvars") ;
        use{IntOp i32} ("size") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_fun]. *)
  Definition impl_rocq_closurecofix_fun (global_caml_modify global_rocq_alloc_small global_rocq_closurecofix_clos : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32);
      ("i", it_layout i32)
    ];
    f_local_vars := [
      ("block", it_layout i64)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        expr: (Call (global_rocq_closurecofix_clos) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ;
        use{IntOp i32} ("nvars") ;
        use{IntOp i32} ("size") ;
        use{IntOp i32} ("i") ]) ;
        "block" <-{ IntOp i64 }
          Call (global_rocq_alloc_small) [@{expr} use{PtrOp} ("s") ;
          UnOp (CastOp $ IntOp u64) (IntOp i32) (i2v 1 i32) ;
          UnOp (CastOp $ IntOp u32) (IntOp i32) (i2v 6 i32) ] ;
        (UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ("block"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 0 i32) <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        expr: (Call (global_caml_modify) [@{expr} &((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("i"))))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        use{IntOp i64} ("block") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_funs]. *)
  Definition impl_rocq_closurecofix_funs (global_rocq_closurecofix_fun : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("size", it_layout i32)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "i" <-{ IntOp i32 } i2v 0 i32 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: (use{IntOp i32} ("i")) <{IntOp i32, IntOp i32, i32} (use{IntOp i32} ("nfunc"))
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        expr: (Call (global_rocq_closurecofix_fun) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ;
        use{IntOp i32} ("nvars") ;
        use{IntOp i32} ("size") ;
        use{IntOp i32} ("i") ]) ;
        Goto "__cerb_continue5"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "__cerb_continue5" :=
        "i" <-{ IntOp i32 }
          (use{IntOp i32} ("i")) +{IntOp i32, IntOp i32} (i2v 1 i32) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_closurecofix_rest]. *)
  Definition impl_rocq_closurecofix_rest (global_rocq_closurecofix_accus global_rocq_closurecofix_funs global_rocq_closurerec_types : loc): function := {|
    f_args := [
      ("s", void*);
      ("nfunc", it_layout i32);
      ("nvars", it_layout i32);
      ("start", it_layout i32)
    ];
    f_local_vars := [
      ("size", it_layout i32);
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        expr: (Call (global_rocq_closurerec_types) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ("nfunc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        expr: (Call (global_rocq_closurecofix_accus) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ]) ;
        "size" <-{ IntOp i32 }
          ((use{IntOp i32} ("nfunc")) +{IntOp i32, IntOp i32} (use{IntOp i32} ("nvars"))) +{IntOp i32, IntOp i32} (i2v 3 i32) ;
        expr: (Call (global_rocq_closurecofix_funs) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ;
        use{IntOp i32} ("nvars") ;
        use{IntOp i32} ("size") ]) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} ("nfunc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("start"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (((use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("nfunc"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32)) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("nvars")) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_CLOSURECOFIX]. *)
  Definition impl_step_CLOSURECOFIX (global_rocq_closurecofix_rest : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("size", it_layout i32);
      ("start", it_layout i32);
      ("nvars", it_layout i32);
      ("j", it_layout i32);
      ("p", void*);
      ("nfunc", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "nfunc" <-{ IntOp i32 }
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
        expr: (Call (global_rocq_closurecofix_rest) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("nfunc") ;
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
