From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [c/src/vm_loop.c]. *)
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

  (* Definition of function [dispatch_1]. *)
  Definition impl_dispatch_1 (global_rocq_bad_opcode global_step_ACC0 global_step_ACC1 global_step_ACC2 global_step_ACC3 global_step_ACC4 global_step_ACC5 global_step_ACC6 global_step_ACC7 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 0 := 0%nat ]> $
            <[ 1 := 1%nat ]> $
            <[ 2 := 2%nat ]> $
            <[ 3 := 3%nat ]> $
            <[ 4 := 4%nat ]> $
            <[ 5 := 5%nat ]> $
            <[ 6 := 6%nat ]> $
            <[ 7 := 7%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") :: []
          )
          (Goto "#10")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_ACC0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_ACC1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_ACC2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_ACC3) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_ACC4) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_ACC5) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_ACC6) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_ACC7) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_2]. *)
  Definition impl_dispatch_2 (global_rocq_bad_opcode global_step_ACC global_step_PUSH global_step_PUSHACC1 global_step_PUSHACC2 global_step_PUSHACC3 global_step_PUSHACC4 global_step_PUSHACC5 global_step_PUSHACC6 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 8 := 0%nat ]> $
            <[ 9 := 1%nat ]> $
            <[ 10 := 2%nat ]> $
            <[ 11 := 3%nat ]> $
            <[ 12 := 4%nat ]> $
            <[ 13 := 5%nat ]> $
            <[ 14 := 6%nat ]> $
            <[ 15 := 7%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") :: []
          )
          (Goto "#10")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_ACC) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_PUSH) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_PUSHACC1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_PUSHACC2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_PUSHACC3) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_PUSHACC4) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_PUSHACC5) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_PUSHACC6) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_3]. *)
  Definition impl_dispatch_3 (global_rocq_bad_opcode global_step_ENVACC0 global_step_ENVACC1 global_step_ENVACC2 global_step_ENVACC3 global_step_POP global_step_PUSHACC global_step_PUSHACC7 global_step_PUSHACCMANY : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 16 := 0%nat ]> $
            <[ 17 := 1%nat ]> $
            <[ 18 := 2%nat ]> $
            <[ 19 := 3%nat ]> $
            <[ 20 := 4%nat ]> $
            <[ 21 := 5%nat ]> $
            <[ 22 := 6%nat ]> $
            <[ 23 := 7%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") :: []
          )
          (Goto "#10")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_PUSHACC7) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_PUSHACC) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_PUSHACCMANY) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_POP) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_ENVACC0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_ENVACC1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_ENVACC2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_ENVACC3) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_4]. *)
  Definition impl_dispatch_4 (global_rocq_bad_opcode global_rocq_check_stack global_step_APPLY global_step_ENVACC global_step_PUSHENVACC global_step_PUSHENVACC0 global_step_PUSHENVACC1 global_step_PUSHENVACC2 global_step_PUSHENVACC3 global_step_PUSHENVACCMANY global_step_PUSH_RETADDR : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 24 := 0%nat ]> $
            <[ 25 := 1%nat ]> $
            <[ 26 := 2%nat ]> $
            <[ 27 := 3%nat ]> $
            <[ 28 := 4%nat ]> $
            <[ 29 := 5%nat ]> $
            <[ 30 := 6%nat ]> $
            <[ 31 := 7%nat ]> $
            <[ 32 := 8%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") ::
            (Goto "#10") :: []
          )
          (Goto "#11")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_step_APPLY) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#12" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_ENVACC) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_PUSHENVACC0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_PUSHENVACC1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_PUSHENVACC2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_PUSHENVACC3) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_PUSHENVACC) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_PUSHENVACCMANY) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_PUSH_RETADDR) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_5]. *)
  Definition impl_dispatch_5 (global_rocq_bad_opcode global_rocq_check_stack global_step_APPLY1 global_step_APPLY2 global_step_APPLY3 global_step_APPLY4 global_step_APPTERM global_step_APPTERM1 global_step_APPTERM2 global_step_APPTERM3 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 33 := 0%nat ]> $
            <[ 34 := 1%nat ]> $
            <[ 35 := 2%nat ]> $
            <[ 36 := 3%nat ]> $
            <[ 37 := 4%nat ]> $
            <[ 38 := 5%nat ]> $
            <[ 39 := 6%nat ]> $
            <[ 40 := 7%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") :: []
          )
          (Goto "#10")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_APPLY1) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_APPLY2) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_APPLY3) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_APPLY4) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_APPTERM) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_APPTERM1) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_APPTERM2) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_APPTERM3) [@{expr} use{PtrOp} ("s") ]) ;
        expr: (Call (global_rocq_check_stack) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_6]. *)
  Definition impl_dispatch_6 (global_rocq_bad_opcode global_step_CLOSURE global_step_CLOSURECOFIX global_step_CLOSUREREC global_step_GRAB global_step_GRABREC global_step_RESTART global_step_RETURN : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 41 := 0%nat ]> $
            <[ 42 := 1%nat ]> $
            <[ 43 := 2%nat ]> $
            <[ 44 := 3%nat ]> $
            <[ 45 := 4%nat ]> $
            <[ 46 := 5%nat ]> $
            <[ 47 := 6%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") :: []
          )
          (Goto "#9")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_RETURN) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_RESTART) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_GRAB) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_GRABREC) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_CLOSURE) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_CLOSUREREC) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_CLOSURECOFIX) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_6b]. *)
  Definition impl_dispatch_6b (global_rocq_bad_opcode global_step_GETGLOBAL global_step_MAKEBLOCK global_step_MAKEBLOCK1 global_step_MAKEBLOCK2 global_step_MAKEBLOCK3 global_step_OFFSETCLOSURE global_step_OFFSETCLOSURE0 global_step_OFFSETCLOSURE1 global_step_PUSHGETGLOBAL global_step_PUSHOFFSETCLOSURE global_step_PUSHOFFSETCLOSURE0 global_step_PUSHOFFSETCLOSURE1 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 48 := 0%nat ]> $
            <[ 49 := 1%nat ]> $
            <[ 50 := 2%nat ]> $
            <[ 51 := 3%nat ]> $
            <[ 52 := 4%nat ]> $
            <[ 53 := 5%nat ]> $
            <[ 54 := 6%nat ]> $
            <[ 55 := 7%nat ]> $
            <[ 56 := 8%nat ]> $
            <[ 57 := 9%nat ]> $
            <[ 58 := 10%nat ]> $
            <[ 59 := 11%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") ::
            (Goto "#10") ::
            (Goto "#11") ::
            (Goto "#12") ::
            (Goto "#13") :: []
          )
          (Goto "#14")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_step_MAKEBLOCK) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        expr: (Call (global_step_MAKEBLOCK1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#12" :=
        expr: (Call (global_step_MAKEBLOCK2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#13" :=
        expr: (Call (global_step_MAKEBLOCK3) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#14" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#15" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_OFFSETCLOSURE0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_OFFSETCLOSURE1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_OFFSETCLOSURE) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_PUSHOFFSETCLOSURE0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_PUSHOFFSETCLOSURE1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_PUSHOFFSETCLOSURE) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_GETGLOBAL) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_PUSHGETGLOBAL) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_7]. *)
  Definition impl_dispatch_7 (global_rocq_bad_opcode global_step_CONST0 global_step_CONST1 global_step_ENSURESTACKCAPACITY global_step_GETFIELD global_step_GETFIELD0 global_step_GETFIELD1 global_step_MAKEBLOCK4 global_step_PROJ global_step_PUSHFIELDS global_step_SETFIELD global_step_SWITCH : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 60 := 0%nat ]> $
            <[ 61 := 1%nat ]> $
            <[ 62 := 2%nat ]> $
            <[ 63 := 3%nat ]> $
            <[ 64 := 4%nat ]> $
            <[ 65 := 5%nat ]> $
            <[ 66 := 6%nat ]> $
            <[ 67 := 7%nat ]> $
            <[ 68 := 8%nat ]> $
            <[ 69 := 9%nat ]> $
            <[ 70 := 10%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") ::
            (Goto "#10") ::
            (Goto "#11") ::
            (Goto "#12") :: []
          )
          (Goto "#13")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_step_ENSURESTACKCAPACITY) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        expr: (Call (global_step_CONST0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#12" :=
        expr: (Call (global_step_CONST1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#13" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#14" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_MAKEBLOCK4) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_SWITCH) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_PUSHFIELDS) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_GETFIELD0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_GETFIELD1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_GETFIELD) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_SETFIELD) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_PROJ) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_8]. *)
  Definition impl_dispatch_8 (global_rocq_bad_opcode global_step_CONST2 global_step_CONST3 global_step_CONSTINT global_step_PUSHCONST0 global_step_PUSHCONST1 global_step_PUSHCONST2 global_step_PUSHCONST3 global_step_PUSHCONSTINT : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 71 := 0%nat ]> $
            <[ 72 := 1%nat ]> $
            <[ 73 := 2%nat ]> $
            <[ 74 := 3%nat ]> $
            <[ 75 := 4%nat ]> $
            <[ 76 := 5%nat ]> $
            <[ 77 := 6%nat ]> $
            <[ 78 := 7%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") ::
            (Goto "#9") :: []
          )
          (Goto "#10")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#11" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_CONST2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CONST3) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_CONSTINT) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_PUSHCONST0) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_PUSHCONST1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_PUSHCONST2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_PUSHCONST3) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_step_PUSHCONSTINT) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_9]. *)
  Definition impl_dispatch_9 (global_rocq_bad_opcode global_step_ACCUMULATE global_step_BRANCH global_step_MAKEACCU global_step_MAKESWITCHBLOCK global_step_SUBSTINSTANCE : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 79 := 0%nat ]> $
            <[ 80 := 1%nat ]> $
            <[ 81 := 2%nat ]> $
            <[ 83 := 3%nat ]> $
            <[ 82 := 4%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") :: []
          )
          (Goto "#7")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_ACCUMULATE) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_MAKESWITCHBLOCK) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_MAKEACCU) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_BRANCH) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_SUBSTINSTANCE) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_a]. *)
  Definition impl_dispatch_a (global_dispatch_1 global_dispatch_2 global_dispatch_3 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 7 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_1) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 15 i32)
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        expr: (Call (global_dispatch_2) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        expr: (Call (global_dispatch_3) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_b]. *)
  Definition impl_dispatch_b (global_dispatch_4 global_dispatch_5 global_dispatch_6 global_dispatch_6b : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 32 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_4) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 40 i32)
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        expr: (Call (global_dispatch_5) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 47 i32)
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        expr: (Call (global_dispatch_6) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#6" :=
        expr: (Call (global_dispatch_6b) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_1]. *)
  Definition impl_dispatch_int63_1 (global_rocq_bad_opcode global_step_CHECKADDCARRYCINT63 global_step_CHECKADDCINT63 global_step_CHECKADDINT63 global_step_CHECKSUBCARRYCINT63 global_step_CHECKSUBCINT63 global_step_CHECKSUBINT63 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 84 := 0%nat ]> $
            <[ 85 := 1%nat ]> $
            <[ 86 := 2%nat ]> $
            <[ 87 := 3%nat ]> $
            <[ 88 := 4%nat ]> $
            <[ 89 := 5%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") :: []
          )
          (Goto "#8")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_CHECKADDINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CHECKADDCINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_CHECKADDCARRYCINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_CHECKSUBINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_CHECKSUBCINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_CHECKSUBCARRYCINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_2]. *)
  Definition impl_dispatch_int63_2 (global_rocq_bad_opcode global_step_CHECKDIVINT63 global_step_CHECKDIVSINT63 global_step_CHECKMODINT63 global_step_CHECKMODSINT63 global_step_CHECKMULCINT63 global_step_CHECKMULINT63 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 90 := 0%nat ]> $
            <[ 91 := 1%nat ]> $
            <[ 92 := 2%nat ]> $
            <[ 93 := 3%nat ]> $
            <[ 94 := 4%nat ]> $
            <[ 95 := 5%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") :: []
          )
          (Goto "#8")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_CHECKMULINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CHECKMULCINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_CHECKDIVINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_CHECKMODINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_CHECKDIVSINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_CHECKMODSINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_3]. *)
  Definition impl_dispatch_int63_3 (global_rocq_bad_opcode global_step_CHECKDIV21INT63 global_step_CHECKDIVEUCLINT63 global_step_CHECKLANDINT63 global_step_CHECKLORINT63 global_step_CHECKLXORINT63 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 96 := 0%nat ]> $
            <[ 97 := 1%nat ]> $
            <[ 98 := 2%nat ]> $
            <[ 99 := 3%nat ]> $
            <[ 100 := 4%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") :: []
          )
          (Goto "#7")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_CHECKDIVEUCLINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CHECKDIV21INT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_CHECKLXORINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_CHECKLORINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_CHECKLANDINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_4]. *)
  Definition impl_dispatch_int63_4 (global_rocq_bad_opcode global_step_CHECKADDMULDIVINT63 global_step_CHECKASRINT63 global_step_CHECKLSLINT63 global_step_CHECKLSRINT63 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 101 := 0%nat ]> $
            <[ 102 := 1%nat ]> $
            <[ 103 := 2%nat ]> $
            <[ 104 := 3%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") :: []
          )
          (Goto "#6")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_CHECKLSLINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CHECKLSRINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_CHECKASRINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_CHECKADDMULDIVINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_5]. *)
  Definition impl_dispatch_int63_5 (global_rocq_bad_opcode global_step_CHECKCOMPAREINT63 global_step_CHECKCOMPARESINT63 global_step_CHECKEQINT63 global_step_CHECKLEINT63 global_step_CHECKLESINT63 global_step_CHECKLTINT63 global_step_CHECKLTSINT63 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 105 := 0%nat ]> $
            <[ 106 := 1%nat ]> $
            <[ 107 := 2%nat ]> $
            <[ 108 := 3%nat ]> $
            <[ 109 := 4%nat ]> $
            <[ 110 := 5%nat ]> $
            <[ 111 := 6%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") ::
            (Goto "#6") ::
            (Goto "#7") ::
            (Goto "#8") :: []
          )
          (Goto "#9")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#10" :=
        Goto "#1"
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_CHECKEQINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CHECKLTINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_CHECKLEINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_CHECKLTSINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_step_CHECKLESINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        expr: (Call (global_step_CHECKCOMPAREINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#8" :=
        expr: (Call (global_step_CHECKCOMPARESINT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#9" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_6]. *)
  Definition impl_dispatch_int63_6 (global_rocq_bad_opcode global_step_CHECKHEAD0INT63 global_step_CHECKTAIL0INT63 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 112 := 0%nat ]> $
            <[ 113 := 1%nat ]> ∅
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
        expr: (Call (global_step_CHECKHEAD0INT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CHECKTAIL0INT63) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_parray]. *)
  Definition impl_dispatch_parray (global_rocq_bad_opcode global_step_CHECKCAMLCALL1 global_step_CHECKCAMLCALL2 global_step_CHECKCAMLCALL2_1 global_step_CHECKCAMLCALL3_1 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Switch i32
          (use{IntOp i32} ("op"))
          (
            <[ 135 := 0%nat ]> $
            <[ 136 := 1%nat ]> $
            <[ 137 := 2%nat ]> $
            <[ 139 := 3%nat ]> ∅
          )
          (
            (Goto "#2") ::
            (Goto "#3") ::
            (Goto "#4") ::
            (Goto "#5") :: []
          )
          (Goto "#6")
      ]> $
      <[ "#1" :=
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_step_CHECKCAMLCALL2_1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        expr: (Call (global_step_CHECKCAMLCALL1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#4" :=
        expr: (Call (global_step_CHECKCAMLCALL2) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        expr: (Call (global_step_CHECKCAMLCALL3_1) [@{expr} use{PtrOp} ("s") ]) ;
        Goto "#1"
      ]> $
      <[ "#6" :=
        expr: (Call (global_rocq_bad_opcode) [@{expr}  ]) ;
        Goto "#1"
      ]> $
      <[ "#7" :=
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_a]. *)
  Definition impl_dispatch_int63_a (global_dispatch_int63_1 global_dispatch_int63_2 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 89 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_int63_1) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_dispatch_int63_2) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_b]. *)
  Definition impl_dispatch_int63_b (global_dispatch_int63_3 global_dispatch_int63_4 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 100 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_int63_3) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        expr: (Call (global_dispatch_int63_4) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63_c]. *)
  Definition impl_dispatch_int63_c (global_dispatch_int63_5 global_dispatch_int63_6 global_dispatch_parray : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 111 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_int63_5) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 113 i32)
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        expr: (Call (global_dispatch_int63_6) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        expr: (Call (global_dispatch_parray) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_int63]. *)
  Definition impl_dispatch_int63 (global_dispatch_int63_a global_dispatch_int63_b global_dispatch_int63_c : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 95 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_int63_a) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 104 i32)
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        expr: (Call (global_dispatch_int63_b) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        expr: (Call (global_dispatch_int63_c) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch_c]. *)
  Definition impl_dispatch_c (global_dispatch_7 global_dispatch_8 global_dispatch_9 global_dispatch_int63 : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 70 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_7) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 78 i32)
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        expr: (Call (global_dispatch_8) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 83 i32)
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#5" :=
        expr: (Call (global_dispatch_9) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#6" :=
        expr: (Call (global_dispatch_int63) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [dispatch]. *)
  Definition impl_dispatch (global_dispatch_a global_dispatch_b global_dispatch_c : loc): function := {|
    f_args := [
      ("s", void*);
      ("op", it_layout i32)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 23 i32)
        then
        Goto "#1"
        else
        Goto "#2"
      ]> $
      <[ "#1" :=
        expr: (Call (global_dispatch_a) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        if{IntOp i32, None}: (use{IntOp i32} ("op")) ≤{IntOp i32, IntOp i32, i32} (i2v 59 i32)
        then
        Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        expr: (Call (global_dispatch_b) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $
      <[ "#4" :=
        expr: (Call (global_dispatch_c) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("op") ]) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [rocq_interprete_slice]. *)
  Definition impl_rocq_interprete_slice (global_dispatch global_step_STOP : loc): function := {|
    f_args := [
      ("s", void*)
    ];
    f_local_vars := [
      ("curr_instr", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        Goto "#1"
      ]> $
      <[ "#1" :=
        if{IntOp i32, None}: i2v 1 i32
        then
        Goto "#2"
        else
        Goto "#3"
      ]> $
      <[ "#2" :=
        "curr_instr" <-{ IntOp i32 }
          use{IntOp i32} (!{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) ;
        (!{PtrOp} ("s")) at{struct_vm_state} "pc" <-{ PtrOp }
          (use{PtrOp} ((!{PtrOp} ("s")) at{struct_vm_state} "pc")) at_offset{it_layout i32, PtrOp, IntOp i32} (i2v 1 i32) ;
        if{IntOp i32, Some "#4"}: (use{IntOp i32} ("curr_instr")) ={IntOp i32, IntOp i32, i32} (i2v 140 i32)
        then
        Goto "#5"
        else
        Goto "#6"
      ]> $
      <[ "#3" :=
        Return (VOID)
      ]> $
      <[ "#4" :=
        expr: (Call (global_dispatch) [@{expr} use{PtrOp} ("s") ;
        use{IntOp i32} ("curr_instr") ]) ;
        Goto "#1"
      ]> $
      <[ "#5" :=
        Return (Call (global_step_STOP) [@{expr} use{PtrOp} ("s") ])
      ]> $
      <[ "#6" :=
        Goto "#4"
      ]> $∅
    )%E
  |}.
End code.
