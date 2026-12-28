(** * Hand-assembled examples for the abstract machine

    Each program is laid out as [vmbytegen.ml] and [vmemitcodes.ml] would lay
    it out: the main code first, function bodies after it, labels as offsets
    relative to the word holding them. The inputs (integers, accumulators)
    are given in the initial [accu] and stack, as the OCaml side does when
    it enters the interpreter. The global data is empty ([[]]) except for
    the MAKESWITCHBLOCK and GETGLOBAL tests. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List.
From VMC.Machine Require Import Opcodes Values Machine.
Import ListNotations.

Open Scope Z_scope.

Definition op (o : opcode) : Z := Z.of_nat (opcode_number o).

(** Entering the interpreter with [accu] and stack [sp], [rocq_env] unit and
    no extra arguments. *)
Definition init (accu : value) (sp : list value) : state :=
  mkState (Cpos 0) (map SVal sp) accu (Vint 0) 0 [].

Definition halted (pc : Z) (sp : list value) (accu : value) : option outcome :=
  Some (Halt (mkState (Cpos pc) (map SVal sp) accu (Vint 0) 0 [])).

(** ** 1. The identity applied to a block: [(fun x => x) (C1 3 4)] *)

Definition code_id : code := plain_code
  [ op MAKEBLOCK2; 1        (* 0: accu = [1| accu; sp[0]]      *)
  ; op PUSH                 (* 2                               *)
  ; op CLOSURE; 0; 3        (* 3: fun x => x, label 5+3 = 8    *)
  ; op APPLY1               (* 6                               *)
  ; op STOP                 (* 7                               *)
  ; op ACC0                 (* 8: body                         *)
  ; op RETURN; 1 ].         (* 9                               *)

Example id_block :
  run 100 code_id [] (init (Vint 3) [Vint 4])
  = halted 7 [] (Vblock 1 [Vint 3; Vint 4]).
Proof. by vm_compute. Qed.

(** ** 2. A 2-argument function partially applied, then completed:
    [let g := f a in g b] with [f := fun x y => C1 x y]. *)

Definition code_partial : code := plain_code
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
  run 5 code_partial [] (init (Vint 0) [Vint 10; Vint 20])
  = Some (Continue (mkState (Cpos 6) (map SVal [Vint 10; Vint 20])
                      (Vclos (Cpos 12) closure_info [clos_f; Vint 10])
                      (Vint 0) 0 [])).
Proof. by vm_compute. Qed.

Example partial_then_complete :
  run 100 code_partial [] (init (Vint 0) [Vint 10; Vint 20])
  = halted 11
      [Vclos (Cpos 12) closure_info [clos_f; Vint 10]; Vint 10; Vint 20]
      (Vblock 1 [Vint 10; Vint 20]).
Proof. by vm_compute. Qed.

(** ** 2b. Over-application, RETURN with [extra_args > 0]:
    [(fun x => fun y => y) a b] *)

Definition code_over : code := plain_code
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
  run 100 code_over [] (init (Vint 0) [Vint 10; Vint 20])
  = halted 8 [Vint 10; Vint 20] (Vint 20).
Proof. by vm_compute. Qed.

(** ** 3. A non-tail match (vmbytegen.ml:704-797) on an inductive with one
    constant constructor and two non-constant ones (tags 1 and 2; block
    entry 0 is for accumulators). Branch [i] returns the value [100 + i]
    found below the return frame. *)

Definition code_match : code := plain_code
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
  run 100 code_match [] (init v [Vint 100; Vint 101; Vint 102]).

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
                  a (Vint 0) 0 [])).
Proof. by vm_compute. Qed.

(** Out of the table: the C code would read past it. *)
Example match_out_of_range : run_match (Vint 1) = None.
Proof. by vm_compute. Qed.

(** ** 4. Application of an accumulator *)

Definition acc0 : value := accu_of (atom_id 0) [].

(** [x a b], then [(x a b) c] *)
Definition code_accu : code := plain_code
  [ op APPLY2               (* 0                               *)
  ; op APPLY1               (* 1                               *)
  ; op STOP ].              (* 2                               *)

Example accu_app :
  run 100 code_accu [] (init acc0 [Vint 1; Vint 2; Vint 3])
  = halted 2 [] (accu_of (atom_id 0) [Vint 1; Vint 2; Vint 3]).
Proof. by vm_compute. Qed.

(** [x a1 .. a5] through PUSH_RETADDR and the general APPLY, pushing the
    arguments with PUSHACCMANY or with the equivalent PUSH; ACC sequence. *)
Definition code_accu5 : code := plain_code
  [ op PUSH_RETADDR; 8      (* 0: return to 1+8 = 9            *)
  ; op ACC; 8               (* 2: accu = a5                    *)
  ; op PUSHACCMANY; 8; 5    (* 4: push a5..a2, accu = x        *)
  ; op APPLY; 5             (* 7                               *)
  ; op STOP ].              (* 9                               *)

Definition code_accu5' : code := plain_code
  ([ op PUSH_RETADDR; 20; op ACC; 8 ]
   ++ concat (repeat [op PUSH; op ACC; 8] 5)
   ++ [ op APPLY; 5; op STOP ]).

Definition args5 : list value := [Vint 1; Vint 2; Vint 3; Vint 4; Vint 5].

Example accu_app5 :
  run 100 code_accu5 [] (init (Vint 0) (acc0 :: args5))
  = halted 9 (acc0 :: args5) (accu_of (atom_id 0) args5).
Proof. by vm_compute. Qed.

Example accu_app5' :
  run 100 code_accu5' [] (init (Vint 0) (acc0 :: args5))
  = halted 21 (acc0 :: args5) (accu_of (atom_id 0) args5).
Proof. by vm_compute. Qed.

(** ** 5. PUSHACCMANY (rocq_interp.c:421-431, with the upstream fix) is
    [size] times [PUSH; ACC first], for any [first] and [size >= 1]. *)

(** The stack and accumulator of a halted run. *)
Definition result (o : option outcome) : option (stack * value) :=
  if o is Some (Halt s) then Some (st_sp s, st_accu s) else None.

Definition xs : list value := [Vint 10; Vint 11; Vint 12; Vint 13; Vint 14].

Example pushaccmany_first_size_1 :
  let o1 := run 100 (plain_code [op PUSHACCMANY; 2; 3; op STOP]) [] (init (Vint 0) xs) in
  let o2 := run 100 (plain_code (concat (repeat [op PUSH; op ACC; 2] 3) ++ [op STOP])) []
              (init (Vint 0) xs) in
  result o1 = result o2
  /\ result o1 = Some (map SVal ([Vint 10; Vint 11; Vint 0] ++ xs), Vint 0).
Proof. by vm_compute. Qed.

Example pushaccmany_first_ge_size :
  let o1 := run 100 (plain_code [op PUSHACCMANY; 4; 2; op STOP]) [] (init (Vint 0) xs) in
  let o2 := run 100 (plain_code (concat (repeat [op PUSH; op ACC; 4] 2) ++ [op STOP])) []
              (init (Vint 0) xs) in
  result o1 = result o2
  /\ result o1 = Some (map SVal ([Vint 13; Vint 0] ++ xs), Vint 12).
Proof. by vm_compute. Qed.

(** [first <= size - 2]: with the upstream fix (rocq-prover/rocq PR #22931)
    the loop copies downwards and reads only slots it has written (Rocq
    9.3.0 read reserved, unwritten slots here). *)
Example pushaccmany_first_lt_size_1 :
  let o1 := run 100 (plain_code [op PUSHACCMANY; 0; 3; op STOP]) [] (init (Vint 0) xs) in
  let o2 := run 100 (plain_code (concat (repeat [op PUSH; op ACC; 0] 3) ++ [op STOP])) []
              (init (Vint 0) xs) in
  result o1 = result o2
  /\ result o1 = Some (map SVal ([Vint 0; Vint 0; Vint 0] ++ xs), Vint 0).
Proof. by vm_compute. Qed.

Example pushaccmany_first_lt_size_2 :
  let o1 := run 100 (plain_code [op PUSHACCMANY; 1; 4; op STOP]) [] (init (Vint 0) xs) in
  let o2 := run 100 (plain_code (concat (repeat [op PUSH; op ACC; 1] 4) ++ [op STOP])) []
              (init (Vint 0) xs) in
  result o1 = result o2
  /\ result o1 = Some (map SVal ([Vint 10; Vint 0; Vint 10; Vint 0] ++ xs), Vint 0).
Proof. by vm_compute. Qed.

(** [size = 0] writes [sp[-1]]. *)
Example pushaccmany_undefined :
  step (plain_code [op PUSHACCMANY; 0; 0; op STOP]) [] (init (Vint 0) xs) = None.
Proof. by vm_compute. Qed.

(** ** 6. Environment access: ENVACC0..3, ENVACC, PUSHENVACC0..3,
    PUSHENVACC (rocq_interp.c:440-494), POP (433-437). [rocq_env] is a
    closure whose free variables start at field 2. *)

Definition env6 : value :=
  Vclos (Cpos 0) closure_info [Vint 20; Vint 21; Vint 22; Vint 23; Vint 24; Vint 25].

Definition init_env (accu : value) (sp : list value) (env : value) : state :=
  mkState (Cpos 0) (map SVal sp) accu env 0 [].

Definition code_env : code := plain_code
  [ op ENVACC0              (* 0: accu = 20                    *)
  ; op PUSHENVACC1          (* 1: push 20, accu = 21           *)
  ; op PUSHENVACC2          (* 2: push 21, accu = 22           *)
  ; op PUSHENVACC3          (* 3: push 22, accu = 23           *)
  ; op ENVACC1              (* 4: accu = 21                    *)
  ; op ENVACC2              (* 5: accu = 22                    *)
  ; op ENVACC3              (* 6: accu = 23                    *)
  ; op PUSHENVACC; 4        (* 7: push 23, accu = 24           *)
  ; op ENVACC; 5            (* 9: accu = 25                    *)
  ; op POP; 2               (* 11: pop 23, 22                  *)
  ; op STOP ].              (* 13                              *)

Example env_access :
  run 100 code_env [] (init_env (Vint 0) [Vint 1] env6)
  = Some (Halt (mkState (Cpos 13) (map SVal [Vint 21; Vint 20; Vint 1])
                  (Vint 25) env6 0 [])).
Proof. by vm_compute. Qed.

(** Past the end of the environment, or in a non-block environment. *)
Example envacc_out_of_range :
  step (plain_code [op ENVACC; 6; op STOP]) [] (init_env (Vint 0) [] env6) = None.
Proof. by vm_compute. Qed.

Example envacc_not_a_block :
  step (plain_code [op ENVACC0; op STOP]) [] (init (Vint 0) []) = None.
Proof. by vm_compute. Qed.

(** POP past the bottom of the stack. *)
Example pop_underflow :
  step (plain_code [op POP; 2; op STOP]) [] (init (Vint 0) [Vint 1]) = None.
Proof. by vm_compute. Qed.

(** PUSHENVACCMANY (rocq_interp.c:496-507) is [size] times [PUSH; ENVACC]
    (the peephole of vmemitcodes.ml:578-583). *)
Example pushenvaccmany :
  let o1 := run 100 (plain_code [op PUSHENVACCMANY; 1; 3; op STOP]) []
              (init_env (Vint 0) [Vint 1] env6) in
  let o2 := run 100 (plain_code [op PUSH; op ENVACC; 3; op PUSH; op ENVACC; 2;
                     op PUSH; op ENVACC; 1; op STOP]) []
              (init_env (Vint 0) [Vint 1] env6) in
  result o1 = result o2
  /\ result o1 = Some (map SVal [Vint 22; Vint 23; Vint 0; Vint 1], Vint 21).
Proof. by vm_compute. Qed.

(** [size = 0] writes [sp[-1]]. *)
Example pushenvaccmany_undefined :
  step (plain_code [op PUSHENVACCMANY; 1; 0; op STOP]) [] (init_env (Vint 0) [] env6) = None.
Proof. by vm_compute. Qed.

(** ** 7. Integer constants: CONST0..3, CONSTINT (rocq_interp.c:1159-1170,
    1194-1200), PUSHCONST0..3, PUSHCONSTINT (1172-1192) *)

Definition code_const : code := plain_code
  [ op CONST0               (* 0: accu = 0                     *)
  ; op PUSHCONST1           (* 1: push 0, accu = 1             *)
  ; op PUSHCONST2           (* 2: push 1, accu = 2             *)
  ; op PUSHCONST3           (* 3: push 2, accu = 3             *)
  ; op PUSHCONSTINT; 42     (* 4: push 3, accu = 42            *)
  ; op PUSH                 (* 6: push 42                      *)
  ; op CONST1               (* 7                               *)
  ; op PUSH                 (* 8: push 1                       *)
  ; op CONST2               (* 9                               *)
  ; op PUSH                 (* 10: push 2                      *)
  ; op CONST3               (* 11                              *)
  ; op PUSH                 (* 12: push 3                      *)
  ; op CONSTINT; -5         (* 13: accu = -5                   *)
  ; op STOP ].              (* 15                              *)

Example constants :
  run 100 code_const [] (init (Vint 7) [])
  = halted 15 [Vint 3; Vint 2; Vint 1; Vint 42; Vint 3; Vint 2; Vint 1; Vint 0]
      (Vint (int_of_imm (-5))).
Proof. by vm_compute. Qed.

(** ** 8. Fields: PUSHFIELDS (rocq_interp.c:1065-1072), GETFIELD0,
    GETFIELD1, GETFIELD (1074-1091); ENSURESTACKCAPACITY (645-653) and
    BRANCH (1365-1371) *)

Definition blk2 : value := Vblock 2 [Vint 5; Vint 6; Vint 7].
Definition blk0 : value := Vblock 0 [Vint 1; blk2; Vint 3].

Definition code_fields : code := plain_code
  [ op PUSHFIELDS; 3        (* 0: push 3, blk2, 1 (1 on top)   *)
  ; op ACC1                 (* 2: accu = blk2                  *)
  ; op GETFIELD; 2          (* 3: accu = 7                     *)
  ; op ACC1                 (* 5: accu = blk2                  *)
  ; op GETFIELD1            (* 6: accu = 6                     *)
  ; op PUSH                 (* 7                               *)
  ; op ACC2                 (* 8: accu = blk2                  *)
  ; op GETFIELD0            (* 9: accu = 5                     *)
  ; op ENSURESTACKCAPACITY; 10 (* 10                           *)
  ; op BRANCH; 3            (* 12: to 13+3 = 16                *)
  ; op CONST0               (* 14: skipped                     *)
  ; op STOP                 (* 15: skipped                     *)
  ; op STOP ].              (* 16                              *)

Example fields :
  run 100 code_fields [] (init blk0 [])
  = halted 16 [Vint 6; Vint 1; blk2; Vint 3] (Vint 5).
Proof. by vm_compute. Qed.

(** A closure: field 0 is a raw code pointer, field 1 the info word. *)
Example getfield_closure :
  run 100 (plain_code [op GETFIELD1; op STOP]) [] (init env6 []) = halted 1 [] (Vint 2)
  /\ step (plain_code [op GETFIELD0; op STOP]) [] (init env6 []) = None.
Proof. by vm_compute. Qed.

Example pushfields_too_many :
  step (plain_code [op PUSHFIELDS; 4; op STOP]) [] (init blk0 []) = None.
Proof. by vm_compute. Qed.

(** ** 9. Tail application: APPTERM (rocq_interp.c:655-670),
    APPTERM1..APPTERM3 (671-705). The [nargs] arguments slide over the
    [slotsize] words of the frame; the callee becomes [rocq_env]. *)

Definition clos_g : value := Vclos (Cpos 5) closure_info [].
Definition abcde : list value := [Vint 1; Vint 2; Vint 3; Vint 4; Vint 5].

Definition after_appterm (sp : list value) (extra : nat) : option outcome :=
  Some (Continue (mkState (Cpos 5) (map SVal sp) clos_g clos_g extra [])).

Example appterm :
  step (plain_code [op APPTERM; 2; 3]) [] (init clos_g abcde)
  = after_appterm [Vint 1; Vint 2; Vint 4; Vint 5] 1.
Proof. by vm_compute. Qed.

Example appterm1 :
  step (plain_code [op APPTERM1; 2]) [] (init clos_g abcde)
  = after_appterm [Vint 1; Vint 3; Vint 4; Vint 5] 0.
Proof. by vm_compute. Qed.

Example appterm2 :
  step (plain_code [op APPTERM2; 2]) [] (init clos_g abcde) = after_appterm abcde 1.
Proof. by vm_compute. Qed.

Example appterm3 :
  step (plain_code [op APPTERM3; 4]) [] (init clos_g abcde)
  = after_appterm [Vint 1; Vint 2; Vint 3; Vint 5] 2.
Proof. by vm_compute. Qed.

(** [slotsize < nargs]: the C loop overwrites arguments before reading
    them. *)
Example appterm_undefined :
  step (plain_code [op APPTERM; 3; 2]) [] (init clos_g abcde) = None.
Proof. by vm_compute. Qed.

(** A whole program: [f a] with [f := fun x => g x 3] and
    [g := fun x y => C1 x y], the call to [g] being a tail call. *)
Definition code_tail : code := plain_code
  [ op ACC0                 (* 0: accu = a                     *)
  ; op PUSH                 (* 1                               *)
  ; op CLOSURE; 0; 3        (* 2: f, label 4+3 = 7             *)
  ; op APPLY1               (* 5                               *)
  ; op STOP                 (* 6                               *)
  ; op CONST3               (* 7: f's body                     *)
  ; op PUSHACC1             (* 8: push 3, accu = x             *)
  ; op PUSH                 (* 9                               *)
  ; op CLOSURE; 0; 4        (* 10: g, label 12+4 = 16          *)
  ; op APPTERM2; 3          (* 13: g x 3, frame of 3 words     *)
  ; op RESTART              (* 15                              *)
  ; op GRAB; 1              (* 16: g's code pointer            *)
  ; op ACC1                 (* 18: accu = y                    *)
  ; op PUSH                 (* 19                              *)
  ; op ACC1                 (* 20: accu = x                    *)
  ; op MAKEBLOCK2; 1        (* 21: [1| x; y]                   *)
  ; op RETURN; 2 ].         (* 23                              *)

Example tail_call :
  run 100 code_tail [] (init (Vint 0) [Vint 9])
  = halted 6 [Vint 9] (Vblock 1 [Vint 9; Vint 3]).
Proof. by vm_compute. Qed.

(** ** 10. MAKESWITCHBLOCK (rocq_interp.c:1227-1326): a match on an
    accumulator (vmbytegen.ml:704-797). The accumulator takes block entry 0
    of the SWITCH, whose code is [MAKESWITCHBLOCK typlbl swlbl annot sz]
    followed by the branch ending ([RETURN 0] for a non-tail match, which
    returns to the frame pushed by PUSH_RETADDR; [RETURN sz] for a tail
    one). The annotation (an [annot_switch] record [{rtbl; tailcall;
    max_stack_size}], vmvalues.ml) is in the global data; its field 1 says
    whether the match is a tail one. *)

Definition annot_nontail : value := Vblock 0 [Vforeign 0; Vint 0; Vint 4].
Definition annot_tail : value := Vblock 0 [Vforeign 0; Vint 1; Vint 0].

(** Non-tail match, with [sz = 2] local variables on the stack. *)
Definition code_sw_nontail : code := plain_code
  [ op PUSH_RETADDR; 17     (* 0: return to 1+17 = 18          *)
  ; op SWITCH; 1 * 256 + 2  (* 2: 1 constant, 2 block entries  *)
  ; 3                       (* 4: constant 0 -> 7              *)
  ; 6                       (* 5: accumulator -> 10            *)
  ; 3                       (* 6: tag 1 -> 7                   *)
  ; op CONST0; op RETURN; 0 (* 7                               *)
  ; op MAKESWITCHBLOCK      (* 10                              *)
  ; 6                       (* 11: typlbl 11+6 = 17            *)
  ; -10                     (* 12: swlbl 12-10 = 2, the SWITCH *)
  ; 0                       (* 13: annot = global data slot 0  *)
  ; 2                       (* 14: sz                          *)
  ; op RETURN; 0            (* 15                              *)
  ; op STOP                 (* 17: code of the return type     *)
  ; op STOP ].              (* 18                              *)

Example makeswitchblock_nontail :
  run 100 code_sw_nontail [annot_nontail] (init acc0 [Vint 100; Vint 101])
  = halted 18 [Vint 100; Vint 101]
      (accu_of (Vblock atom_switch_tag
                  [acc0; Vblock 0 [Vcode (Cpos 17); Vcode (Cpos 2); annot_nontail;
                                   Vblock 0 [Vint 100; Vint 101]; Vint 0]]) []).
Proof. by vm_compute. Qed.

(** Tail match, as the [match] inside a branch of an outer non-tail match:
    the local variables ([sz = 4]) are one variable and the return frame
    pushed for the outer match, which is copied into the saved stack
    (return address as [Vretaddr], saved count as [Vextra]). The global
    data slot is 1. *)
Definition code_sw_tail : code := plain_code
  [ op SWITCH; 1 * 256 + 2  (* 0: 1 constant, 2 block entries  *)
  ; 3                       (* 2: constant 0 -> 5              *)
  ; 6                       (* 3: accumulator -> 8             *)
  ; 3                       (* 4: tag 1 -> 5                   *)
  ; op CONST0; op RETURN; 4 (* 5                               *)
  ; op MAKESWITCHBLOCK      (* 8                               *)
  ; 6                       (* 9: typlbl 9+6 = 15              *)
  ; -10                     (* 10: swlbl 10-10 = 0, the SWITCH *)
  ; 1                       (* 11: annot = global data slot 1  *)
  ; 4                       (* 12: sz                          *)
  ; op RETURN; 4            (* 13                              *)
  ; op STOP                 (* 15: code of the return type     *)
  ; op STOP ].              (* 16: return address              *)

Definition sp_tail : stack :=
  SVal (Vint 100) :: frame (Cpos 16) (Vint 7) 0 ++ frame (Cpos 16) (Vint 0) 0.

Example makeswitchblock_tail :
  run 100 code_sw_tail [Vint 0; annot_tail] (mkState (Cpos 0) sp_tail acc0 (Vint 0) 0 [])
  = halted 16 []
      (accu_of (Vblock atom_switch_tag
                  [acc0; Vblock 0 [Vcode (Cpos 15); Vcode (Cpos 0); annot_tail;
                                   Vblock 0 [Vint 100; Vretaddr (Cpos 16);
                                             Vint 7; Vextra 0];
                                   Vint 0]]) []).
Proof. by vm_compute. Qed.

(** [sz = 0] gives [Atom(0)] without inspecting the annotation
    (rocq_interp.c:1280). *)
Example makeswitchblock_empty :
  step (plain_code [op MAKESWITCHBLOCK; 0; 0; 0; 0]) [Vint 0] (init acc0 [])
  = Some (Continue (mkState (Cpos 5) [] (switch_accu acc0 1 2 (Vint 0)
                                         (Vblock 0 []) (Vint 0)) (Vint 0) 0 [])).
Proof. by vm_compute. Qed.

(** A cofix atom whose field 0 is not a closure is stuck (forcing calls
    that closure, rocq_interp.c:1280-1303); an evaluated one gives its
    memoised result to the SWITCH at [swlbl] (1304-1312). A missing global
    data slot is stuck. *)
Example makeswitchblock_cofix :
  let a := accu_of (Vblock atom_cofix_tag [Vforeign 0; Vint 0]) [] in
  step code_sw_nontail [annot_nontail] (mkState (Cpos 10) [] a (Vint 0) 0 []) = None.
Proof. by vm_compute. Qed.

Example makeswitchblock_cofixevaluated :
  let a := accu_of (Vblock atom_cofixevaluated_tag [Vforeign 0; Vint 0]) [] in
  step code_sw_nontail [annot_nontail] (mkState (Cpos 10) [] a (Vint 0) 0 [])
  = Some (Continue (mkState (Cpos 2) [] (Vint 0) (Vint 0) 0 [])).
Proof. by vm_compute. Qed.

Example makeswitchblock_no_annot :
  run 100 code_sw_nontail [] (init acc0 [Vint 100; Vint 101]) = None.
Proof. by vm_compute. Qed.

(** ** 11. OFFSETCLOSURE needs [rocq_env] to point into a block of
    closures (see section 13) *)

Example offsetclosure_undefined :
  step (plain_code [op OFFSETCLOSURE0; op STOP]) [] (init (Vint 0) [Vint 1]) = None.
Proof. by vm_compute. Qed.

(** ** 12. GETGLOBAL, PUSHGETGLOBAL (rocq_interp.c:956-967): the structured
    constants of the global data, e.g. the accumulators of a sort and of
    an inductive type ([Const_sort], [Const_ind], vmvalues.ml); here
    combined into a product block [0_[dom | codom]] as vmbytegen.ml
    compiles [Lprod] (codomain first, pushed, then the domain, then
    [MAKEBLOCK2 0]). *)

Definition sort_v : value := accu_of (atom_sort 0) [].
Definition ind_v : value := accu_of (atom_ind 1) [].

Definition code_globals : code := plain_code
  [ op GETGLOBAL; 1         (* 0: accu = gd[1]                 *)
  ; op PUSHGETGLOBAL; 0     (* 2: push; accu = gd[0]           *)
  ; op MAKEBLOCK2; 0        (* 4: accu = [0| gd[0]; gd[1]]     *)
  ; op STOP ].              (* 6                               *)

Example getglobal_prod :
  run 100 code_globals [sort_v; ind_v] (init (Vint 7) [])
  = halted 6 [] (Vblock 0 [sort_v; ind_v]).
Proof. by vm_compute. Qed.

(** PUSHGETGLOBAL pushes the old [accu]. *)
Example pushgetglobal_push :
  step code_globals [sort_v; ind_v] (init (Vint 7) [])
  = Some (Continue (mkState (Cpos 2) [] ind_v (Vint 0) 0 []))
  /\ step (plain_code [op PUSHGETGLOBAL; 0]) [sort_v] (init (Vint 7) [])
  = Some (Continue (mkState (Cpos 2) [SVal (Vint 7)] sort_v (Vint 0) 0 [])).
Proof. by split; vm_compute. Qed.

(** A slot outside the global data is an out-of-bounds read. *)
Example getglobal_out_of_bounds :
  step (plain_code [op GETGLOBAL; 2; op STOP]) [sort_v; ind_v] (init (Vint 0) []) = None.
Proof. by vm_compute. Qed.

(** ** 13. Fixpoints: CLOSUREREC (rocq_interp.c:846-875), GRABREC
    (rocq_interp.c:766-826), OFFSETCLOSURE and PUSHOFFSETCLOSURE
    (rocq_interp.c:930-952), laid out as [vmbytegen.ml] does ([add_grabrec]:
    [GRABREC r; RESTART] at the label of a unary function, [RESTART; GRABREC
    r; RESTART; GRAB (n-1)] otherwise). Natural numbers are [0] and blocks
    [1_[n]]; a match is a SWITCH with block entry 0 for accumulators. *)

Definition nO : value := Vint 0.
Definition nS (v : value) : value := Vblock 1 [v].

(** Mutual recursion: [even O = z], [even (S n) = odd n], [odd O = 0],
    [odd (S n) = even n], with [z] (the initial [accu]) the free variable
    of the block. GRABREC points [rocq_env] to the last function (odd),
    from which OFFSETCLOSURE0 is odd and OFFSETCLOSURE1 is even; the free
    variable is ENVACC0 there. *)
Definition code_evenodd : code := plain_code
  [ op CLOSUREREC; 2; 1; 0  (* 0: 2 functions, 1 free variable, start 0 *)
  ; 6; 6                    (* 4: types, from 4: 10, 10        *)
  ; 5; 22                   (* 6: bodies, from 6: 11, 28       *)
  ; op APPLY1               (* 8                               *)
  ; op STOP                 (* 9                               *)
  ; op STOP                 (* 10: code of the types           *)
  ; op GRABREC; 0           (* 11: even                        *)
  ; op RESTART              (* 13                              *)
  ; op ACC0                 (* 14                              *)
  ; op SWITCH; 2 + 256 * 1  (* 15                              *)
  ; 3; 10; 6                (* 17: O -> 20, accu -> 27, S -> 23 *)
  ; op ENVACC0              (* 20: z                           *)
  ; op RETURN; 1            (* 21                              *)
  ; op GETFIELD0            (* 23                              *)
  ; op PUSHOFFSETCLOSURE0   (* 24: push n; accu = odd          *)
  ; op APPTERM1; 2          (* 25                              *)
  ; op STOP                 (* 27                              *)
  ; op GRABREC; 0           (* 28: odd                         *)
  ; op RESTART              (* 30                              *)
  ; op ACC0                 (* 31                              *)
  ; op SWITCH; 2 + 256 * 1  (* 32                              *)
  ; 3; 11; 6                (* 34: O -> 37, accu -> 45, S -> 40 *)
  ; op CONST0               (* 37                              *)
  ; op RETURN; 1            (* 38                              *)
  ; op GETFIELD0            (* 40                              *)
  ; op PUSH                 (* 41                              *)
  ; op OFFSETCLOSURE1       (* 42: even                        *)
  ; op APPTERM1; 2          (* 43                              *)
  ; op STOP ].              (* 45                              *)

Definition evenodd (env : list value) (i : nat) : value :=
  Vinfix [Cpos 11; Cpos 28] (env ++ [Vcodes [Cpos 10; Cpos 10]]) i.

(** CLOSUREREC: [accu] points to function [start] of the block. *)
Example closurerec :
  run 1 code_evenodd [] (init (Vint 42) [nS (nS nO)])
  = Some (Continue (mkState (Cpos 8) [SVal (nS (nS nO))] (evenodd [Vint 42] 0) (Vint 0) 0 [])).
Proof. by vm_compute. Qed.

(** GRABREC on a constructor: [rocq_env] moves to the last function and
    the next RESTART is skipped. *)
Example grabrec_env :
  run 3 code_evenodd [] (init (Vint 42) [nS (nS nO)])
  = Some (Continue (mkState (Cpos 14)
                      (SVal (nS (nS nO)) :: frame (Cpos 9) (Vint 0) 0)
                      (evenodd [Vint 42] 0) (evenodd [Vint 42] 1) 0 [])).
Proof. by vm_compute. Qed.

Example even_2 :
  run 100 code_evenodd [] (init (Vint 42) [nS (nS nO)]) = halted 9 [] (Vint 42).
Proof. by vm_compute. Qed.

Example even_3 :
  run 100 code_evenodd [] (init (Vint 42) [nS (nS (nS nO))]) = halted 9 [] (Vint 0).
Proof. by vm_compute. Qed.

(** A binary function, recursive on its second argument:
    [f x O = x], [f x (S n) = f x n], applied to [x] then to [n]. *)
Definition code_rec2 : code := plain_code
  [ op CLOSUREREC; 1; 0; 0  (* 0                               *)
  ; 5                       (* 4: type, 4+5 = 9                *)
  ; 6                       (* 5: body, 5+6 = 11               *)
  ; op APPLY1               (* 6: f x                          *)
  ; op APPLY1               (* 7: (f x) n                      *)
  ; op STOP                 (* 8                               *)
  ; op STOP                 (* 9: code of the type             *)
  ; op RESTART              (* 10                              *)
  ; op GRABREC; 1           (* 11: f                           *)
  ; op RESTART              (* 13                              *)
  ; op GRAB; 1              (* 14                              *)
  ; op ACC1                 (* 16: n                           *)
  ; op SWITCH; 2 + 256 * 1  (* 17                              *)
  ; 3; 13; 6                (* 19: O -> 22, accu -> 32, S -> 25 *)
  ; op ACC0                 (* 22: x                           *)
  ; op RETURN; 2            (* 23                              *)
  ; op GETFIELD0            (* 25                              *)
  ; op PUSH                 (* 26                              *)
  ; op ACC1                 (* 27: x                           *)
  ; op PUSH                 (* 28                              *)
  ; op OFFSETCLOSURE0       (* 29: f                           *)
  ; op APPTERM2; 4          (* 30                              *)
  ; op STOP ].              (* 32                              *)

Definition fix_f : value := Vinfix [Cpos 11] [Vcodes [Cpos 9]] 0.

(** GRABREC with fewer arguments than the recursive one: the closure of
    the partial application, whose code is the RESTART before GRABREC. *)
Example grabrec_partial :
  run 3 code_rec2 [] (init (Vint 0) [Vint 5; nS (nS nO)])
  = Some (Continue (mkState (Cpos 7) [SVal (nS (nS nO))]
                      (Vclos (Cpos 10) closure_info [fix_f; Vint 5]) (Vint 0) 0 [])).
Proof. by vm_compute. Qed.

(** ... completed by the second application (RESTART, then GRABREC on
    a constructor, then GRAB). *)
Example grabrec_complete :
  run 100 code_rec2 [] (init (Vint 0) [Vint 5; nS (nS nO)]) = halted 8 [] (Vint 5).
Proof. by vm_compute. Qed.

(** GRABREC on an accumulator: the accumulator of the fixpoint atom
    [4_[arg | closure of f applied to the arguments before it]], whose
    code is the RESTART after GRABREC; also after one recursive call. *)
Example grabrec_accu :
  run 100 code_rec2 [] (init (Vint 0) [Vint 5; acc0])
  = halted 8 [] (accu_of (Vblock atom_fix_tag
                            [acc0; Vclos (Cpos 13) closure_info [fix_f; Vint 5]]) []).
Proof. by vm_compute. Qed.

Example grabrec_accu_rec :
  run 100 code_rec2 [] (init (Vint 0) [Vint 5; nS acc0])
  = halted 8 [] (accu_of (Vblock atom_fix_tag
                            [acc0; Vclos (Cpos 13) closure_info [fix_f; Vint 5]]) []).
Proof. by vm_compute. Qed.

(** OFFSETCLOSURE n and PUSHOFFSETCLOSURE n from the function [i] of a
    block of three: function [i - n], if in the block. *)
Definition fix3 (i : nat) : value :=
  Vinfix [Cpos 7; Cpos 8; Cpos 9] [Vint 1; Vcodes [Cpos 6; Cpos 6; Cpos 6]] i.

Definition at_fix3 (i : nat) : state := mkState (Cpos 0) [] (Vint 0) (fix3 i) 0 [].

Example offsetclosure :
  step (plain_code [op OFFSETCLOSURE; 2; op STOP]) [] (at_fix3 2)
  = Some (Continue (mkState (Cpos 2) [] (fix3 0) (fix3 2) 0 []))
  /\ step (plain_code [op OFFSETCLOSURE0; op STOP]) [] (at_fix3 1)
  = Some (Continue (mkState (Cpos 1) [] (fix3 1) (fix3 1) 0 []))
  /\ step (plain_code [op PUSHOFFSETCLOSURE; 2; op STOP]) [] (at_fix3 2)
  = Some (Continue (mkState (Cpos 2) [SVal (Vint 0)] (fix3 0) (fix3 2) 0 []))
  /\ step (plain_code [op PUSHOFFSETCLOSURE1; op STOP]) [] (at_fix3 2)
  = Some (Continue (mkState (Cpos 1) [SVal (Vint 0)] (fix3 1) (fix3 2) 0 [])).
Proof. by vm_compute. Qed.

Example offsetclosure_out_of_block :
  step (plain_code [op OFFSETCLOSURE; 3; op STOP]) [] (at_fix3 2) = None.
Proof. by vm_compute. Qed.

(** ** 14. SUBSTINSTANCE: [Var 1; g; Var 0] by the instance [a; b] is
    [b; g; a]; a variable out of range is stuck. *)
Definition lvl_a : value := glob_level (Vint 3) (Vforeign 10).
Definition lvl_b : value := set_level (Vint 4).
Definition lvl_g : value := glob_level (Vint 5) (Vforeign 12).
Definition lvl_var (i : nat) : value := var_level (Vint 6) i.

Example substinstance :
  step (plain_code [op SUBSTINSTANCE; 0; op STOP]) [inst_block [lvl_var 1; lvl_g; lvl_var 0]]
    (mkState (Cpos 0) [] (inst_block [lvl_a; lvl_b]) (Vint 0) 0 [])
  = Some (Continue (mkState (Cpos 2) [] (inst_block [lvl_b; lvl_g; lvl_a]) (Vint 0) 0 [])).
Proof. by vm_compute. Qed.

Example substinstance_out_of_range :
  step (plain_code [op SUBSTINSTANCE; 0; op STOP]) [inst_block [lvl_var 2]]
    (mkState (Cpos 0) [] (inst_block [lvl_a; lvl_b]) (Vint 0) 0 []) = None.
Proof. by vm_compute. Qed.
