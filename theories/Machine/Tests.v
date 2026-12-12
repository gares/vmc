(** * Hand-assembled examples for the abstract machine

    Each program is laid out as [vmbytegen.ml] and [vmemitcodes.ml] would lay
    it out: the main code first, function bodies after it, labels as offsets
    relative to the word holding them. Since CONST*, ENVACC* and PUSHFIELDS
    are outside the M1 slice, the inputs (integers, accumulators) are given
    in the initial [accu] and stack, as the OCaml side does when it enters
    the interpreter. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List.
From VMC.Machine Require Import Opcodes Values Machine.
Import ListNotations.

Open Scope Z_scope.

Definition op (o : opcode) : Z := Z.of_nat (opcode_number o).

(** Entering the interpreter with [accu] and stack [sp], [rocq_env] unit and
    no extra arguments. *)
Definition init (accu : value) (sp : list value) : state :=
  mkState (Cpos 0) (map SVal sp) accu (Vint 0) 0.

Definition halted (pc : Z) (sp : list value) (accu : value) : option outcome :=
  Some (Halt (mkState (Cpos pc) (map SVal sp) accu (Vint 0) 0)).

(** ** 1. The identity applied to a block: [(fun x => x) (C1 3 4)] *)

Definition code_id : code :=
  [ op MAKEBLOCK2; 1        (* 0: accu = [1| accu; sp[0]]      *)
  ; op PUSH                 (* 2                               *)
  ; op CLOSURE; 0; 3        (* 3: fun x => x, label 5+3 = 8    *)
  ; op APPLY1               (* 6                               *)
  ; op STOP                 (* 7                               *)
  ; op ACC0                 (* 8: body                         *)
  ; op RETURN; 1 ].         (* 9                               *)

Example id_block :
  run 100 code_id (init (Vint 3) [Vint 4])
  = halted 7 [] (Vblock 1 [Vint 3; Vint 4]).
Proof. by vm_compute. Qed.

(** ** 2. A 2-argument function partially applied, then completed:
    [let g := f a in g b] with [f := fun x y => C1 x y]. *)

Definition code_partial : code :=
  [ op ACC0                 (* 0: accu = a                     *)
  ; op PUSH                 (* 1                               *)
  ; op CLOSURE; 0; 9        (* 2: f, label 4+9 = 13            *)
  ; op APPLY1               (* 5: f a: GRAB fails              *)
  ; op PUSH                 (* 6: let g                        *)
  ; op ACC2                 (* 7: accu = b                     *)
  ; op PUSH                 (* 8                               *)
  ; op ACC1                 (* 9: accu = g                     *)
  ; op APPLY1               (* 10: g b: RESTART then GRAB      *)
  ; op STOP                 (* 11                              *)
  ; op RESTART              (* 12                              *)
  ; op GRAB; 1              (* 13: f's code pointer            *)
  ; op ACC1                 (* 15: accu = y                    *)
  ; op PUSH                 (* 16                              *)
  ; op ACC1                 (* 17: accu = x                    *)
  ; op MAKEBLOCK2; 1        (* 18: [1| x; y]                   *)
  ; op RETURN; 2 ].         (* 20                              *)

Definition clos_f : value := Vclos (Cpos 13) closure_info [].

(** After [f a], [accu] is the RESTART closure [12 | 2 | f | a]. *)
Example partial_app :
  run 5 code_partial (init (Vint 0) [Vint 10; Vint 20])
  = Some (Continue (mkState (Cpos 6) (map SVal [Vint 10; Vint 20])
                      (Vclos (Cpos 12) closure_info [clos_f; Vint 10])
                      (Vint 0) 0)).
Proof. by vm_compute. Qed.

Example partial_then_complete :
  run 100 code_partial (init (Vint 0) [Vint 10; Vint 20])
  = halted 11
      [Vclos (Cpos 12) closure_info [clos_f; Vint 10]; Vint 10; Vint 20]
      (Vblock 1 [Vint 10; Vint 20]).
Proof. by vm_compute. Qed.

(** ** 2b. Over-application, RETURN with [extra_args > 0]:
    [(fun x => fun y => y) a b] *)

Definition code_over : code :=
  [ op ACC1                 (* 0: accu = b                     *)
  ; op PUSH                 (* 1                               *)
  ; op ACC1                 (* 2: accu = a                     *)
  ; op PUSH                 (* 3                               *)
  ; op CLOSURE; 0; 3        (* 4: label 6+3 = 9                *)
  ; op APPLY2               (* 7: extra_args = 1               *)
  ; op STOP                 (* 8                               *)
  ; op CLOSURE; 0; 3        (* 9: fun y => y, label 11+3 = 14  *)
  ; op RETURN; 1            (* 12: re-applies to b             *)
  ; op ACC0                 (* 14                              *)
  ; op RETURN; 1 ].         (* 15                              *)

Example over_app :
  run 100 code_over (init (Vint 0) [Vint 10; Vint 20])
  = halted 8 [Vint 10; Vint 20] (Vint 20).
Proof. by vm_compute. Qed.

(** ** 3. A non-tail match (vmbytegen.ml:704-797) on an inductive with one
    constant constructor and two non-constant ones (tags 1 and 2; block
    entry 0 is for accumulators). Branch [i] returns the value [100 + i]
    found below the return frame. *)

Definition code_match : code :=
  [ op PUSH_RETADDR; 17     (* 0: return to 1+17 = 18          *)
  ; op SWITCH; 1 * 256 + 3  (* 2: 1 constant, 3 block entries  *)
  ; 4                       (* 4: constant 0 -> 8              *)
  ; 13                      (* 5: accumulator -> 17            *)
  ; 7                       (* 6: tag 1 -> 11                  *)
  ; 10                      (* 7: tag 2 -> 14                  *)
  ; op ACC3; op RETURN; 0   (* 8                               *)
  ; op ACC4; op RETURN; 0   (* 11                              *)
  ; op ACC5; op RETURN; 0   (* 14                              *)
  ; op STOP                 (* 17: accumulator branch          *)
  ; op STOP ].              (* 18                              *)

Definition run_match (v : value) : option outcome :=
  run 100 code_match (init v [Vint 100; Vint 101; Vint 102]).

Definition stack_match : list value := [Vint 100; Vint 101; Vint 102].

Example match_const : run_match (Vint 0) = halted 18 stack_match (Vint 100).
Proof. by vm_compute. Qed.

Example match_block1 :
  run_match (Vblock 1 [Vint 7]) = halted 18 stack_match (Vint 101).
Proof. by vm_compute. Qed.

Example match_block2 :
  run_match (Vblock 2 [Vint 7; Vint 8]) = halted 18 stack_match (Vint 102).
Proof. by vm_compute. Qed.

(** An accumulator takes block entry 0 (MAKESWITCHBLOCK in real code). *)
Example match_accu :
  let a := accu_of (atom_id 0) [] in
  run_match a
  = Some (Halt (mkState (Cpos 17)
                  (frame (Cpos 18) (Vint 0) 0 ++ map SVal stack_match)
                  a (Vint 0) 0)).
Proof. by vm_compute. Qed.

(** Out of the table: the C code would read past it. *)
Example match_out_of_range : run_match (Vint 1) = None.
Proof. by vm_compute. Qed.

(** ** 4. Application of an accumulator *)

Definition acc0 : value := accu_of (atom_id 0) [].

(** [x a b], then [(x a b) c] *)
Definition code_accu : code :=
  [ op APPLY2               (* 0                               *)
  ; op APPLY1               (* 1                               *)
  ; op STOP ].              (* 2                               *)

Example accu_app :
  run 100 code_accu (init acc0 [Vint 1; Vint 2; Vint 3])
  = halted 2 [] (accu_of (atom_id 0) [Vint 1; Vint 2; Vint 3]).
Proof. by vm_compute. Qed.

(** [x a1 .. a5] through PUSH_RETADDR and the general APPLY, pushing the
    arguments with PUSHACCMANY or with the equivalent PUSH; ACC sequence. *)
Definition code_accu5 : code :=
  [ op PUSH_RETADDR; 8      (* 0: return to 1+8 = 9            *)
  ; op ACC; 8               (* 2: accu = a5                    *)
  ; op PUSHACCMANY; 8; 5    (* 4: push a5..a2, accu = x        *)
  ; op APPLY; 5             (* 7                               *)
  ; op STOP ].              (* 9                               *)

Definition code_accu5' : code :=
  [ op PUSH_RETADDR; 20; op ACC; 8 ]
  ++ concat (repeat [op PUSH; op ACC; 8] 5)
  ++ [ op APPLY; 5; op STOP ].

Definition args5 : list value := [Vint 1; Vint 2; Vint 3; Vint 4; Vint 5].

Example accu_app5 :
  run 100 code_accu5 (init (Vint 0) (acc0 :: args5))
  = halted 9 (acc0 :: args5) (accu_of (atom_id 0) args5).
Proof. by vm_compute. Qed.

Example accu_app5' :
  run 100 code_accu5' (init (Vint 0) (acc0 :: args5))
  = halted 21 (acc0 :: args5) (accu_of (atom_id 0) args5).
Proof. by vm_compute. Qed.

(** ** 5. Opcodes outside the slice are undefined *)

Example pop_undefined :
  step [op POP; 1; op STOP] (init (Vint 0) [Vint 1]) = None.
Proof. by vm_compute. Qed.
