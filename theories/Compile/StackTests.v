(** * The stack checks on compiled programs

    [StackCheck.stack_ok] accepts the programs of the compiler tests
    (Tests.v), and a function whose body needs more than
    [stack_threshold - stack_safety_margin] stack words, for which the
    compiler emits ENSURESTACKCAPACITY (Bytegen.v, [ensure_stack_capacity]).
    So does the check of Machine/Pending.v ([depth_ok]: the pending
    arguments are on the stack). *)
From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst.
From VMC.Lambda Require Import Syntax.
From VMC.Machine Require Import Opcodes Values Machine StackCheck Pending.
From VMC.Compile Require Import Bytecodes Bytegen Emit Tests.
From Stdlib Require Import ssreflect.
Import ListNotations.

Definition ok (l : lambda) : bool :=
  let P := compile_program ge l in stack_ok (pg_code P) (pg_globals P) && depth_ok (pg_code P) (pg_globals P).

Example tests_ok :
  forallb ok [t1; t2; t3; Lapp t3 [Lrel 0; int 5]; t4; Lapp t4 [blk 2 [int 7; int 8]]; t5; t6; t7;
              Lapp t7 [int 0; int 1; int 2; int 3; int 4]; t8; t9; t10; t12_match; t13; t14;
              t15; t16; t18; t21] = true.
Proof. by vm_compute. Qed.

(** [fun x => C1 x ... x] with [n] arguments: a block of [n] fields, whose
    arguments are pushed first. *)
Definition wide (n : nat) : lambda := Llam [x] (blk 1 (repeat (Lrel 0) n)).

Example wide_ensure :
  firstn 4 (nth 1 (cp_segments (compile ge (wide 300))) []) =
  [Klabel 0; Kensurestackcapacity 315; Kacc 0; Kpush]%nat.
Proof. by vm_compute. Qed.

Example wide_ok : forallb ok [wide 300; Lapp (wide 300) [int 1]; wide 240; wide 242] = true.
Proof. by vm_compute. Qed.

(** Fixpoints (Tests.v, section 19): CLOSUREREC, GRABREC (each of its
    three cases is run by one of these programs), OFFSETCLOSURE. *)
Example fix_ok :
  forallb ok [t19; t19_partial; Lapp add [nat_l 2]; t19_accu; Lapp add [nat_l 2; blk 1 [Lrel 0]];
              Lapp (evenodd 0) [nat_l 2]; Lapp (evenodd 1) [nat_l 3]; evenodd 0] = true.
Proof. by vm_compute. Qed.
