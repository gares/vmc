From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_force.c]. *)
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

  (* Definition of function [step_MAKESWITCHBLOCK]. *)
  Definition impl_step_MAKESWITCHBLOCK (global_rocq_makeswitchblock_accu global_rocq_makeswitchblock_cofix global_rocq_makeswitchblock_save global_rocq_makeswitchblock_wrappers : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("annot", it_layout i32);
      ("sz", it_layout u64);
      ("block", it_layout i64);
      ("typlbl", void*);
      ("swlbl", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ;
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        Switch u8
          (use{IntOp u8} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout u8, PtrOp, IntOp i64} (UnOp NegOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp size_t) (i2v (it_layout i64).(ly_size) size_t)))))
          (
            <[ 6 := 0%nat ]> $
            <[ 7 := 1%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") :: []
          )
          (Goto "#4")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        Goto "#3"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_makeswitchblock_cofix) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        "typlbl" <-{ PtrOp }
          (UnOp (CastOp $ PtrOp) (PtrOp) (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "swlbl" <-{ PtrOp }
          (UnOp (CastOp $ PtrOp) (PtrOp) (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) at_offset{it_layout i32, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "annot" <-{ IntOp i32 }
          use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        "sz" <-{ IntOp u64 }
          UnOp (CastOp $ IntOp u64) (IntOp i32) (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc"))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "sp" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp")) at_neg_offset{it_layout i64, PtrOp, IntOp i32} (i2v 1 i32) ;
        !{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "sp") <-{ IntOp i64 }
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "global_data"))) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} ("annot"))) ;
        expr: (Call (global_rocq_makeswitchblock_save) [@{expr} use{PtrOp} ("s") ;
        use{IntOp u64} ("sz") ]) ;
        expr: (Call (global_rocq_makeswitchblock_wrappers) [@{expr} use{PtrOp} ("s") ;
        use{PtrOp} ("typlbl") ;
        use{PtrOp} ("swlbl") ]) ;
        expr: (Call (global_rocq_makeswitchblock_accu) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_proj_accu]. *)
  Definition impl_rocq_proj_accu (global_rocq_proj_cofix global_rocq_proj_default : loc): function := {|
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
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (i2v 2 i32)) ;
        Switch u8
          (use{IntOp u8} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout u8, PtrOp, IntOp i64} (UnOp NegOp (IntOp i64) (UnOp (CastOp $ IntOp i64) (IntOp size_t) (i2v (it_layout i64).(ly_size) size_t)))))
          (
            <[ 6 := 0%nat ]> $
            <[ 7 := 1%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") :: []
          )
          (Goto "#4")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        Goto "#3"
      ]> $
      <[ "#3" :=
        expr: (Call (global_rocq_proj_cofix) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_rocq_proj_default) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [step_PROJ]. *)
  Definition impl_step_PROJ (global_rocq_is_accu global_rocq_proj_accu : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: Call (global_rocq_is_accu) [@{expr} use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu") ]
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_rocq_proj_accu) [@{expr} use{PtrOp} ("s") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        (!{PtrOp} ("s")) at{struct_vm_state} "accu" <-{ IntOp i64 }
          use{IntOp i64} ((UnOp (CastOp $ PtrOp) (IntOp i64) (use{IntOp i64} ((!{PtrOp} ("s")) at{struct_vm_state} "accu"))) at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")))) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.
End code.
