(** * Tests of the compiler port

    Each test compiles a term of the lambda IR and compares the result with
    code assembled by hand from vmbytegen.ml and vmemitcodes.ml; most tests
    also run the code on the abstract machine (theories/Machine/Machine.v).
    The layout is the OCaml one: the main code at position 0, then the
    function codes, the most recently compiled first; labels are offsets
    from the word holding them (from the start of the table for SWITCH). *)

From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From VMC.Spec Require Import ArrOps.
From VMC.Lambda Require Import Syntax Optimize.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit.
From VMC.Compile Require SimCompile.
From Stdlib Require Import ssreflect.
Import ListNotations.

Open Scope Z_scope.

(** The expected programs are written without the code that ends every
    code image ([Emit.static_code]), for the largest size operand [N] of
    their MAKESWITCHBLOCKs: 0 in [mk_program], and without MAKEACCU fragments. *)
Definition mk_program_sw (N : nat) (fv : list fv_elem) (code : list Z) (gd : list value) : program :=
  Emit.mk_program fv (plain_code (code ++ static_code N 0)) gd N 0.
Definition mk_program := mk_program_sw 0.
(** With the table of the literal handles [lits]. *)
Definition mk_program_lit (lits : list Z) (fv : list fv_elem) (code : list Z) (gd : list value) : program :=
  Emit.mk_program fv (mkCode (code ++ static_code 0 0) lits) gd 0 0.

(** An inductive type with one constant constructor (tag 0) and two
    constructors with arguments (tags 1 and 2, arities 1 and 2). *)
Definition ind0 : inductive := {| inductive_mind := (MPfile [], "t"); inductive_ind := 0 |}.
Definition ci0 : case_info := {| ci_ind := ind0; ci_npar := 0; ci_relevance := Relevant |}.
Definition rtbl0 : reloc_table := [(0, 0); (1, 1); (2, 2)]%nat.
(** The foreign names of sorts and inductive types: [ind0] is named 1,
    every sort 0; every constant is named 2 and linked as the integer 7
    (section 21). *)
Definition ge : glob_env :=
  mk_glob_env (fun _ => rtbl0) (fun _ => 0%nat) (fun _ => 1%nat) (fun _ => 2%nat) (fun _ => Vint 7) [] 0
    (fun _ => 3%nat) Global.
Definition x := anonR.
Definition int (n : nat) : lambda := Lint n.
Definition blk (tag : nat) (args : list lambda) : lambda := Lmakeblock tag args.

(** The annotation of a switch on [ind0] in the global data. *)
Definition annot_v (tailcall : bool) (mss : Z) : value :=
  Vblock 0 [Vblock 0 [Vblock 0 [Vint 0; Vint 0]; Vblock 0 [Vint 1; Vint 1];
                      Vblock 0 [Vint 2; Vint 2]];
            Vint (if tailcall then 1%uint63 else 0%uint63); Vint (int_of_imm mss)].

(** Runs a compiled program with [rocq_env] holding [fvs]. *)
Definition run_prog (p : program) (fvs : list value) : option outcome :=
  run 1000 (pg_code p) (pg_globals p)
    (mkState (Cpos 0) [] (Vint 0) (Vclos (Cpos 0) closure_info fvs) 0 []).

Definition result (p : program) (fvs : list value) : option value :=
  match run_prog p fvs with Some (Halt s) => Some (st_accu s) | _ => None end.

(** Free variables as accumulators. *)
Definition acc (k : nat) : value := accu_of (atom_id k) [].

(** ** 1. [(fun x => x) (C1 3 4)]: CONSTINT, PUSHCONST, MAKEBLOCK2,
    CLOSURE, APPLY1 *)

Definition t1 := Lapp (Llam [x] (Lrel 0)) [blk 1 [int 3; int 4]].

Example t1_instructions :
  compile ge t1 =
  mk_compiled []
    [[Kconst (Const_b0 4); Kpush; Kconst (Const_b0 3); Kmakeblock 2 1; Kpush;
      Kclosure 0 0; Kshort_apply 1; Kstop];
     [Klabel 0; Kacc 0; Kreturn 1]]%nat.
Proof. by vm_compute. Qed.

Example t1_code :
  compile_program ge t1 =
  mk_program []
    [ op CONSTINT; 4        (* 0                               *)
    ; op PUSHCONST3         (* 2: Kpush; Kconst 3              *)
    ; op MAKEBLOCK2; 1      (* 3                               *)
    ; op PUSH               (* 5                               *)
    ; op CLOSURE; 0; 3      (* 6: label 8 + 3 = 11             *)
    ; op APPLY1             (* 9                               *)
    ; op STOP               (* 10                              *)
    ; op ACC0               (* 11: fun x => x                  *)
    ; op RETURN; 1 ]        (* 12                              *)
    [].
Proof. by vm_compute. Qed.

Example t1_run : result (compile_program ge t1) [] = Some (Vblock 1 [Vint 3; Vint 4]).
Proof. by vm_compute. Qed.

(** ** 2. [fun x y => x y]: RESTART/GRAB layout, tail call APPTERM1 *)

Definition t2 := Llam [x; x] (Lapp (Lrel 1) [Lrel 0]).

Example t2_code :
  compile_program ge t2 =
  mk_program []
    [ op CLOSURE; 0; 3      (* 0: label 2 + 3 = 5              *)
    ; op STOP               (* 3                               *)
    ; op RESTART            (* 4                               *)
    ; op GRAB; 1            (* 5: code pointer of the closure  *)
    ; op ACC1               (* 7: y                            *)
    ; op PUSHACC1           (* 8: Kpush; Kacc 1 (x)            *)
    ; op APPTERM1; 3 ]      (* 9: slot size 2 + 1              *)
    [].
Proof. by vm_compute. Qed.

(** ** 3. Free variables: [fun x => fun y => x y z], [z] free.
    The inner function's environment is [x; z] (the order in which its
    body meets them); the toplevel environment holds [z]. *)

Definition t3 := Llam [x] (Llam [x] (Lapp (Lrel 1) [Lrel 0; Lrel 2])).

Example t3_instructions :
  compile ge t3 =
  mk_compiled [FVrel 1]
    [[Kenvacc 0; Kclosure 0 1; Kstop];
     [Klabel 0; Kenvacc 0; Kpush; Kacc 1; Kclosure 1 2; Kreturn 1];
     [Klabel 1; Kenvacc 1; Kpush; Kacc 1; Kpush; Kenvacc 0; Kappterm 2 3]]%nat.
Proof. by vm_compute. Qed.

Example t3_code :
  compile_program ge t3 =
  mk_program [FVrel 1]
    [ op ENVACC0            (* 0: z                            *)
    ; op CLOSURE; 1; 2      (* 1: label 3 + 2 = 5              *)
    ; op STOP               (* 4                               *)
    ; op ENVACC0            (* 5: z                            *)
    ; op PUSHACC1           (* 6: x                            *)
    ; op CLOSURE; 2; 3      (* 7: env [x; z], label 9 + 3 = 12 *)
    ; op RETURN; 1          (* 10                              *)
    ; op ENVACC1            (* 12: z                           *)
    ; op PUSHACC1           (* 13: y                           *)
    ; op PUSHENVACC0        (* 14: x                           *)
    ; op APPTERM2; 3 ]      (* 15                              *)
    [].
Proof. by vm_compute. Qed.

Example t3_run :
  result (compile_program ge (Lapp t3 [Lrel 0; int 5])) [acc 0]
  = Some (accu_of (atom_id 0) [Vint 5; acc 0]).
Proof. by vm_compute. Qed.

(** ** 4. A match in tail position: [fun x => match x with C0 => C0 | C1 y
    => y | C2 y z => y end]. Block entry 0 is the accumulator branch
    (MAKESWITCHBLOCK, then RETURN); the branch with one field uses the
    [Kpushfields 1] peephole rule (GETFIELD0; PUSH). The return type is
    [fun _ => ind0]: its code (a function code of its own, ending with
    [POP 1; STOP]) builds the closure of the predicate, whose body loads
    the inductive type from the global data (GETGLOBAL). *)

Definition brs4 : lam_branches :=
  mk_lam_branches [int 0] [([x], Lrel 0); ([x; x], Lrel 1)].
Definition pt0 : lambda := Llam [x] (Lind ind0 []).
Definition t4 := Llam [x] (Lcase ci0 pt0 (Lrel 0) brs4).

Example t4_instructions :
  compile ge t4 =
  mk_compiled []
    [[Kclosure 0 0; Kstop];
     [Klabel 0; Kacc 0; Klabel 3; Kswitch [4] [7; 6; 5]; Klabel 7;
      Kmakeswitchblock 2 3 (mk_annot_switch rtbl0 true 2) 1; Kreturn 1;
      Klabel 6; Kpushfields 1; Kacc 0; Kreturn 2;
      Klabel 5; Kpushfields 2; Kacc 0; Kreturn 3;
      Klabel 4; Kconst (Const_b0 0); Kreturn 1];
     [Klabel 2; Kclosure 1 0; Kpop 1; Kstop];
     [Klabel 1; Kconst (Const_ind ind0); Kreturn 1]]%nat.
Proof. by vm_compute. Qed.

Example t4_code :
  compile_program ge t4 =
  mk_program_sw 1 []
    [ op CLOSURE; 0; 2      (* 0: label 2 + 2 = 4              *)
    ; op STOP               (* 3                               *)
    ; op ACC0               (* 4                               *)
    ; op SWITCH; 3 + 256 * 1 (* 5: 1 constant, 3 block entries *)
    ; 20                    (* 7: C0 -> 27                     *)
    ; 4                     (* 8: accumulator -> 11            *)
    ; 11                    (* 9: C1 -> 18                     *)
    ; 15                    (* 10: C2 -> 22                    *)
    ; op MAKESWITCHBLOCK; 18; -8; 0; 1
                            (* 11: type code 12 + 18 = 30, switch 13 - 8 = 5,
                               annotation slot 0, 1 word of stack *)
    ; op RETURN; 1          (* 16                              *)
    ; op GETFIELD0; op PUSH (* 18: Kpushfields 1; Kacc 0       *)
    ; op RETURN; 2          (* 20                              *)
    ; op PUSHFIELDS; 2      (* 22                              *)
    ; op ACC0               (* 24                              *)
    ; op RETURN; 3          (* 25                              *)
    ; op CONST0             (* 27                              *)
    ; op RETURN; 1          (* 28                              *)
    ; op CLOSURE; 0; 4      (* 30: return-type code, the closure
                               of the predicate, label 32 + 4 = 36 *)
    ; op POP; 1; op STOP    (* 33                              *)
    ; op GETGLOBAL; 1       (* 36: body of the predicate: ind0,
                               global data slot 1              *)
    ; op RETURN; 1 ]        (* 38                              *)
    [annot_v true 2; accu_of (atom_ind 1) []].
Proof. by vm_compute. Qed.

Example t4_run_block :
  result (compile_program ge (Lapp t4 [blk 2 [int 7; int 8]])) [] = Some (Vint 7).
Proof. by vm_compute. Qed.

Example t4_run_const :
  result (compile_program ge (Lapp t4 [int 0])) [] = Some (Vint 0).
Proof. by vm_compute. Qed.

(** On an accumulator, the result is a new accumulator whose atom is the
    switch: [[ATOM_SWITCH_TAG | accu | zipper]], the zipper holding the
    type code, the switch code, the annotation, the saved stack (here the
    argument [x], tail-recursive switch) and the environment. *)
Example t4_run_accu :
  result (compile_program ge (Lapp t4 [Lrel 0])) [acc 0] =
  Some (accu_of (Vblock atom_switch_tag
                   [acc 0; Vblock 0 [Vcode (Cpos 33); Vcode (Cpos 8);
                                     annot_v true 2; Vblock 0 [acc 0];
                                     Vclos (Cpos 7) closure_info []]]) []).
Proof. by vm_compute. Qed.

(** ** 5. A match in non-tail position: [C1 (match x with ...)], [x]
    free. PUSH_RETADDR to the continuation; branches end with RETURN n
    ([Kpop n; Kjump]); the accumulator branch saves no stack word. *)

Definition t5 := blk 1 [Lcase ci0 pt0 (Lrel 0) brs4].

Example t5_code :
  compile_program ge t5 =
  mk_program [FVrel 1]
    [ op ENVACC0            (* 0                               *)
    ; op PUSH_RETADDR; 26   (* 1: return to 2 + 26 = 28        *)
    ; op SWITCH; 3 + 256 * 1 (* 3                              *)
    ; 20; 4; 11; 15         (* 5: -> 25, 9, 16, 20             *)
    ; op MAKESWITCHBLOCK; 21; -8; 0; 0
                            (* 9: type code 31, switch 3       *)
    ; op RETURN; 0          (* 14: Kjump                       *)
    ; op GETFIELD0; op PUSH (* 16                              *)
    ; op RETURN; 1          (* 18: Kpop 1; Kjump               *)
    ; op PUSHFIELDS; 2      (* 20                              *)
    ; op ACC0               (* 22                              *)
    ; op RETURN; 2          (* 23                              *)
    ; op CONST0             (* 25                              *)
    ; op RETURN; 0          (* 26                              *)
    ; op MAKEBLOCK1; 1      (* 28: the continuation            *)
    ; op STOP               (* 30                              *)
    ; op CLOSURE; 0; 4      (* 31: return-type code, label 37  *)
    ; op POP; 0; op STOP    (* 34                              *)
    ; op GETGLOBAL; 1       (* 37: ind0                        *)
    ; op RETURN; 1 ]        (* 39                              *)
    [annot_v false 5; accu_of (atom_ind 1) []].
Proof. by vm_compute. Qed.

Example t5_run_block :
  result (compile_program ge t5) [Vblock 2 [Vint 7; Vint 8]] = Some (Vblock 1 [Vint 7]).
Proof. by vm_compute. Qed.

Example t5_run_accu :
  result (compile_program ge t5) [acc 0] =
  Some (Vblock 1 [accu_of (Vblock atom_switch_tag
                    [acc 0; Vblock 0 [Vcode (Cpos 31); Vcode (Cpos 3);
                                      annot_v false 5; Vblock 0 [];
                                      Vclos (Cpos 0) closure_info [acc 0]]]) []]).
Proof. by vm_compute. Qed.

(** ** 6. Five arguments in non-tail position: PUSH_RETADDR, APPLY 5;
    five consecutive environment accesses: PUSHENVACCMANY. *)

Definition t6 := blk 1 [Lapp (Lrel 0) [Lrel 1; Lrel 2; Lrel 3; Lrel 4; Lrel 5]].

Example t6_code :
  compile_program ge t6 =
  mk_program [FVrel 1; FVrel 2; FVrel 3; FVrel 4; FVrel 5; FVrel 6]
    [ op PUSH_RETADDR; 8    (* 0: return to 1 + 8 = 9          *)
    ; op ENVACC; 5          (* 2: the last argument            *)
    ; op PUSHENVACCMANY; 0; 5 (* 4: Kpush; Kenvacc 4 .. Kpush; Kenvacc 0 *)
    ; op APPLY; 5           (* 7                               *)
    ; op MAKEBLOCK1; 1      (* 9                               *)
    ; op STOP ]             (* 11                              *)
    [].
Proof. by vm_compute. Qed.

Example t6_run :
  result (compile_program ge t6) [acc 0; Vint 1; Vint 2; Vint 3; Vint 4; Vint 5]
  = Some (Vblock 1 [accu_of (atom_id 0) [Vint 1; Vint 2; Vint 3; Vint 4; Vint 5]]).
Proof. by vm_compute. Qed.

(** ** 7. A closure capturing four consecutive stack variables:
    PUSHACCMANY 3 3; MAKEBLOCK with 4 fields. *)

Definition t7 := Llam [x; x; x; x] (Llam [x] (blk 1 [Lrel 4; Lrel 3; Lrel 2; Lrel 1])).

Example t7_code :
  compile_program ge t7 =
  mk_program []
    [ op CLOSURE; 0; 3      (* 0: label 2 + 3 = 5              *)
    ; op STOP               (* 3                               *)
    ; op RESTART            (* 4                               *)
    ; op GRAB; 3            (* 5                               *)
    ; op ACC3               (* 7                               *)
    ; op PUSHACCMANY; 3; 3  (* 8: three times Kpush; Kacc 3    *)
    ; op CLOSURE; 4; 3      (* 11: label 13 + 3 = 16           *)
    ; op RETURN; 4          (* 14                              *)
    ; op ENVACC3            (* 16                              *)
    ; op PUSHENVACCMANY; 0; 3 (* 17                            *)
    ; op MAKEBLOCK; 4; 1    (* 20                              *)
    ; op RETURN; 1 ]        (* 23                              *)
    [].
Proof. by vm_compute. Qed.

Example t7_run :
  result (compile_program ge (Lapp t7 [int 0; int 1; int 2; int 3; int 4])) []
  = Some (Vblock 1 [Vint 0; Vint 1; Vint 2; Vint 3]).
Proof. by vm_compute. Qed.

(** ** 8. [Kpushfields 1] followed by a chain [Kacc 2; Kpush; Kacc 2; Kpush;
    Kacc 2]: the peephole emits GETFIELD0 then PUSHACCMANY 2 3, whose last
    read is the field just pushed ([first = size - 1], see Machine.v). *)

Definition t8 :=
  Llam [x; x] (Lcase ci0 pt0 (Lrel 0)
    (mk_lam_branches [int 0] [([x], Llam [x] (blk 1 [Lrel 1; Lrel 3; Lrel 2]));
                              ([x; x], int 0)])).

Example t8_instructions :
  option_map (fun c => firstn 10 (skipn 10 c))
    (nth_error (cp_segments (compile ge t8)) 1) =
  Some [Kpushfields 1; Kacc 2; Kpush; Kacc 2; Kpush; Kacc 2; Kclosure 6 3; Kreturn 3;
        Klabel 5; Kpushfields 2]%nat.
Proof. by vm_compute. Qed.

Example t8_code :
  firstn 6 (skipn 21 (pg_code (compile_program ge t8))) =
  [op GETFIELD0; op PUSHACCMANY; 2; 3; op CLOSURE; 3].
Proof. by vm_compute. Qed.

Example t8_run :
  result (compile_program ge (Lapp t8 [int 5; blk 1 [int 9]; int 0])) []
  = Some (Vblock 1 [Vint 9; Vint 5; Vblock 1 [Vint 9]]).
Proof. by vm_compute. Qed.

(** ** 9. Partial application then completion: [let g := f 1 in C2 (g 2)
    (g 3)] with [f := fun x y => C1 x y]; RESTART closures. *)

Definition f2 := Llam [x; x] (blk 1 [Lrel 1; Lrel 0]).
Definition t9 :=
  Lapp (Llam [x] (blk 2 [Lapp (Lrel 0) [int 2]; Lapp (Lrel 0) [int 3]]))
    [Lapp f2 [int 1]].

Example t9_code :
  compile_program ge t9 =
  mk_program []
    [ op CONST1; op PUSH    (* 0                               *)
    ; op CLOSURE; 0; 9      (* 2: f, label 4 + 9 = 13          *)
    ; op APPLY1             (* 5: f 1, GRAB fails              *)
    ; op PUSH               (* 6                               *)
    ; op CLOSURE; 0; 12     (* 7: fun g => .., label 21        *)
    ; op APPLY1             (* 10                              *)
    ; op STOP               (* 11                              *)
    ; op RESTART            (* 12                              *)
    ; op GRAB; 1            (* 13                              *)
    ; op ACC1; op PUSHACC1  (* 15                              *)
    ; op MAKEBLOCK2; 1      (* 17                              *)
    ; op RETURN; 2          (* 19                              *)
    ; op CONST3; op PUSHACC1; op APPLY1 (* 21: g 3             *)
    ; op PUSHCONST2; op PUSHACC2; op APPLY1 (* 24: g 2         *)
    ; op MAKEBLOCK2; 2      (* 27                              *)
    ; op RETURN; 1 ]        (* 29                              *)
    [].
Proof. by vm_compute. Qed.

Example t9_run :
  result (compile_program ge t9) []
  = Some (Vblock 2 [Vblock 1 [Vint 1; Vint 2]; Vblock 1 [Vint 1; Vint 3]]).
Proof. by vm_compute. Qed.

(** ** 10. Applications of an accumulator are merged by ACCUMULATE:
    [(fun g => g 3) (z 1 2)] *)

Definition t10 := Lapp (Llam [x] (Lapp (Lrel 0) [int 3])) [Lapp (Lrel 0) [int 1; int 2]].

Example t10_code :
  compile_program ge t10 =
  mk_program [FVrel 1]
    [ op CONST2; op PUSHCONST1; op PUSHENVACC0 (* 0            *)
    ; op APPLY2             (* 3: z 1 2                        *)
    ; op PUSH               (* 4                               *)
    ; op CLOSURE; 0; 3      (* 5: label 7 + 3 = 10             *)
    ; op APPLY1             (* 8                               *)
    ; op STOP               (* 9                               *)
    ; op CONST3; op PUSHACC1 (* 10                             *)
    ; op APPTERM1; 2 ]      (* 12                              *)
    [].
Proof. by vm_compute. Qed.

Example t10_run :
  result (compile_program ge t10) [acc 7]
  = Some (accu_of (atom_id 7) [Vint 1; Vint 2; Vint 3]).
Proof. by vm_compute. Qed.

(** ** 11. Constants: CONSTINT and PUSHCONSTINT above 3 *)

Example t11_code :
  compile_program ge (blk 1 [int 4; int 300]) =
  mk_program [] [op CONSTINT; 300; op PUSHCONSTINT; 4; op MAKEBLOCK2; 1; op STOP] [].
Proof. by vm_compute. Qed.

(** ** 12. More than 245 constructors with arguments
    (vmbytegen.ml:466-479, 742-783): MAKEBLOCK with tag 245 and the real tag
    in field 0, a second SWITCH on field 0. *)

Example t12_makeblock :
  compile_program ge (blk 250 [int 1]) =
  mk_program [] [op CONST1; op PUSHCONSTINT; 5; op MAKEBLOCK2; 245; op STOP] [].
Proof. by vm_compute. Qed.

(** A match on such a type: block entry 245 does [PUSH; GETFIELD0] and
    switches on the nested tag, whose branches drop it ([ACC0; POP 1;
    PUSHFIELDS (n+1); POP 1]). *)
Definition brs_many : lam_branches :=
  mk_lam_branches [] (repeat ([x], Lrel 0) 246).
Definition t12_match := Llam [x] (Lcase ci0 pt0 (Lrel 0) brs_many).

Example t12_run_low :
  result (compile_program ge (Lapp t12_match [blk 244 [int 3]])) [] = Some (Vint 3).
Proof. by vm_compute. Qed.

Example t12_run_nested :
  result (compile_program ge (Lapp t12_match [blk 246 [int 3]])) [] = Some (Vint 3).
Proof. by vm_compute. Qed.

Example t12_nested_makeblock :
  compile_program ge (blk 246 [int 3]) =
  mk_program [] [op CONST3; op PUSHCONST1; op MAKEBLOCK2; 245; op STOP] [].
Proof. by vm_compute. Qed.

(** The code of block entry 245: [Kpush; Kfield 0; Kswitch lbl_eblocks []]
    (two constant entries, no block entry), and the nested branches. *)
Fixpoint is_infix (w c : list Z) : bool :=
  match c with
  | [] => match w with [] => true | _ => false end
  | _ :: c' => forallb2 Z.eqb (firstn #|w| c) w && (#|firstn #|w| c| =? #|w|)%nat || is_infix w c'
  end.

Example t12_nested_switch :
  is_infix [op PUSH; op GETFIELD0; op SWITCH; 256 * 2]
    (pg_code (compile_program ge t12_match))
  && is_infix [op ACC0; op POP; 1; op PUSHFIELDS; 2; op POP; 1]
       (pg_code (compile_program ge t12_match)).
Proof. by vm_compute. Qed.

(** ** 13. Sorts, inductive types and products (vmbytegen.ml:595-623):
    [forall A : Prop, A -> ind0]. A product is the block [0_[dom | codom]]
    (MAKEBLOCK2 0) of the value of its domain and of the closure of its
    codomain, compiled first; sorts and inductive types are accumulators
    in the global data (GETGLOBAL, PUSHGETGLOBAL after a push). *)

Definition t13 :=
  Lprod (Lsort sProp) (Llam [x] (Lprod (Lrel 0) (Llam [x] (Lind ind0 [])))).

Example t13_instructions :
  compile ge t13 =
  mk_compiled []
    [[Kclosure 0 0; Kpush; Kconst (Const_sort sProp); Kmakeblock 2 0; Kstop];
     [Klabel 0; Kclosure 1 0; Kpush; Kacc 1; Kmakeblock 2 0; Kreturn 1];
     [Klabel 1; Kconst (Const_ind ind0); Kreturn 1]]%nat.
Proof. by vm_compute. Qed.

Example t13_code :
  compile_program ge t13 =
  mk_program []
    [ op CLOSURE; 0; 6      (* 0: codomain, label 2 + 6 = 8    *)
    ; op PUSHGETGLOBAL; 0   (* 3: Kpush; Kconst (Prop), slot 0 *)
    ; op MAKEBLOCK2; 0      (* 5: [0| Prop; codomain]          *)
    ; op STOP               (* 7                               *)
    ; op CLOSURE; 0; 6      (* 8: fun A => A -> ind0, label 16 *)
    ; op PUSHACC1           (* 11: Kpush; Kacc 1 (A)           *)
    ; op MAKEBLOCK2; 0      (* 12                              *)
    ; op RETURN; 1          (* 14                              *)
    ; op GETGLOBAL; 1       (* 16: ind0, slot 1                *)
    ; op RETURN; 1 ]        (* 18                              *)
    [accu_of (atom_sort 0) []; accu_of (atom_ind 1) []].
Proof. by vm_compute. Qed.

Example t13_run :
  result (compile_program ge t13) []
  = Some (Vblock 0 [accu_of (atom_sort 0) []; Vclos (Cpos 8) closure_info []]).
Proof. by vm_compute. Qed.

(** ** 14. The free variables of a return type are free variables of the
    enclosing function ([ret_env] shares [in_env] with [cenv]): in
    [fun x => match x return (fun _ => C1 x z) with ...], [z] free, the
    function captures [z] although only the return type uses it. *)

Definition t14 := Llam [x] (Lcase ci0 (Llam [x] (blk 1 [Lrel 1; Lrel 2])) (Lrel 0) brs4).

Example t14_instructions :
  compile ge t14 =
  mk_compiled [FVrel 1]
    [[Kenvacc 0; Kclosure 0 1; Kstop];
     [Klabel 0; Kacc 0; Klabel 3; Kswitch [4] [7; 6; 5]; Klabel 7;
      Kmakeswitchblock 2 3 (mk_annot_switch rtbl0 true 2) 1; Kreturn 1;
      Klabel 6; Kpushfields 1; Kacc 0; Kreturn 2;
      Klabel 5; Kpushfields 2; Kacc 0; Kreturn 3;
      Klabel 4; Kconst (Const_b0 0); Kreturn 1];
     [Klabel 2; Kenvacc 0; Kpush; Kacc 1; Kclosure 1 2; Kpop 1; Kstop];
     [Klabel 1; Kenvacc 1; Kpush; Kenvacc 0; Kmakeblock 2 1; Kreturn 1]]%nat.
Proof. by vm_compute. Qed.

(** The stuck match saves the environment of the function, holding [z]. *)
Example t14_run_accu :
  result (compile_program ge (Lapp t14 [Lrel 0])) [acc 0] =
  Some (accu_of (Vblock atom_switch_tag
                   [acc 0; Vblock 0 [Vcode (Cpos 33); Vcode (Cpos 8);
                                     annot_v true 2; Vblock 0 [acc 0];
                                     Vclos (Cpos 7) closure_info [acc 0]]]) []).
Proof. by vm_compute. Qed.

(** ** 15. A local definition: [let y := (fun x => x) 2 in C1 y y].
    The body is compiled first, in [push_local 0], with continuation
    [add_pop 1 [Kstop]]; the definition's code ends with the push. *)

Definition t15 := Llet x (Lapp (Llam [x] (Lrel 0)) [int 2]) (blk 1 [Lrel 0; Lrel 0]).

Example t15_instructions :
  compile ge t15 =
  mk_compiled []
    [[Kconst (Const_b0 2); Kpush; Kclosure 0 0; Kshort_apply 1; Kpush;
      Kacc 0; Kpush; Kacc 1; Kmakeblock 2 1; Kpop 1; Kstop];
     [Klabel 0; Kacc 0; Kreturn 1]]%nat.
Proof. by vm_compute. Qed.

Example t15_run : result (compile_program ge t15) [] = Some (Vblock 1 [Vint 2; Vint 2]).
Proof. by vm_compute. Qed.

(** ** 16. A pre-built value [C1 3 4]: GETGLOBAL of its block. *)

Definition t16 := Lval (SCblock 1 [SCint 3; SCint 4]).

Example t16_code :
  compile_program ge t16 =
  mk_program [] [op GETGLOBAL; 0; op STOP] [Vblock 1 [Vint 3; Vint 4]].
Proof. by vm_compute. Qed.

Example t16_run : result (compile_program ge t16) [] = Some (Vblock 1 [Vint 3; Vint 4]).
Proof. by vm_compute. Qed.

(** ** 17. The optimisation passes ([vm_lambda], Optimize.v) *)

(** [(fun x => x) (C1 3 4)]: the block is pre-built, then substituted. *)
Example t17_vm : vm_lambda t1 = t16.
Proof. by vm_compute. Qed.

(** An argument that cannot be substituted becomes a [let]... *)
Example t17_let :
  vm_lambda (Lapp (Llam [x; x] (Lrel 1)) [Lapp (Lrel 0) [Lrel 0]]) =
  Llet x (Lapp (Lrel 0) [Lrel 0]) (Llam [x] (Lrel 1)).
Proof. by vm_compute. Qed.

(** ... which [remove_let] removes when its body is the variable. *)
Example t17_remove_let :
  vm_lambda (Lapp (Llam [x] (Lrel 0)) [Lapp (Lrel 0) [Lrel 0]]) = Lapp (Lrel 0) [Lrel 0].
Proof. by vm_compute. Qed.

(** A partially applied eta-expanded constructor under an abstraction:
    the variable is substituted and the abstractions are merged. *)
Example t17_merge :
  vm_lambda (Llam [x] (Lapp (Llam [x; x] (blk 1 [Lrel 1; Lrel 0])) [Lrel 0])) =
  Llam [x; x] (blk 1 [Lrel 1; Lrel 0]).
Proof. by vm_compute. Qed.

(** A [let] whose definition can be substituted is reduced. *)
Example t17_subst_let :
  vm_lambda (Llet x (Lrel 3) (Lapp (Lrel 0) [Lrel 0])) = Lapp (Lrel 3) [Lrel 3].
Proof. by vm_compute. Qed.

(** ** 18. Lets whose definition is a variable (Rocq 9.3.0's PUSHACCMANY
    bug, rocq-prover/rocq#22930): the code starts with CONST0;
    PUSHACCMANY 0 3, which the machine (with the upstream fix of PUSHACCMANY, PR #22931)
    runs as three times PUSH; ACC 0. [wf_lam] no longer excludes it. *)

Definition t18 := Llet x (int 0) (Llet x (Lrel 0) (Llet x (Lrel 0) (blk 1 [Lrel 2; Lrel 1; Lrel 0]))).

Example t18_wf : SimCompile.wf_lam 0 t18 = true.
Proof. by vm_compute. Qed.

Example t18_code :
  compile_program ge t18 =
  mk_program []
    [op CONST0; op PUSHACCMANY; 0; 3; op PUSHACC2; op PUSHACC4; op MAKEBLOCK3; 1; op POP; 3; op STOP] [].
Proof. by vm_compute. Qed.

Example t18_run : result (compile_program ge t18) [] = Some (Vblock 1 [Vint 0; Vint 0; Vint 0]).
Proof. by vm_compute. Qed.

(** ** 19. Fixpoints (vmbytegen.ml, [Lfix]; Rocq 9.3.1's [add_grabrec]):
    natural numbers are [ind0]'s constant constructor [0] and its
    constructor [1] (tag 1, one argument). The types of the block and its
    bodies share one table of free variables; each body is a function code
    with the [add_grabrec] header, and accesses the functions of the block
    by OFFSETCLOSURE (the function [n - 1 - k] for de Bruijn index
    [#|ids| + k]). *)

Fixpoint nat_l (n : nat) : lambda := match n with O => int 0 | S n => blk 1 [nat_l n] end.
Fixpoint nat_v (n : nat) : value := match n with O => Vint 0 | S n => Vblock 1 [nat_v n] end.

(** [add m n], recursive on [n] (argument 1): [add m O = m],
    [add m (S p) = S (add m p)]. In the body, [n] is [Lrel 0], [m] is
    [Lrel 1], [add] is [Lrel 2]. *)
Definition add_body : lambda :=
  Lcase ci0 pt0 (Lrel 0)
    (mk_lam_branches [Lrel 1] [([x], blk 1 [Lapp (Lrel 3) [Lrel 2; Lrel 0]]); ([x; x], Lrel 3)]).
Definition add : lambda := Lfix 0 [mk_lfixdef 1 (Lind ind0 []) (Llam [x; x] add_body)].

Definition t19 := Lapp add [nat_l 2; nat_l 3].

Example t19_wf : SimCompile.wf_lam 0 t19 = true.
Proof. by vm_compute. Qed.

Example t19_instructions :
  compile ge t19 =
  mk_compiled []
    [[Kconst (Const_b0 0); Kmakeblock 1 1; Kmakeblock 1 1; Kmakeblock 1 1; Kpush;
      Kconst (Const_b0 0); Kmakeblock 1 1; Kmakeblock 1 1; Kpush;
      Kclosurerec 0 0 [0] [8]; Kshort_apply 2; Kstop];
     [Krestart; Klabel 8; Kgrabrec 1; Krestart; Kgrab 1;
      Kacc 1; Klabel 3; Kswitch [4] [7; 6; 5]; Klabel 7;
      Kmakeswitchblock 2 3 (mk_annot_switch rtbl0 true 3) 2; Kreturn 2;
      Klabel 6; Kpushfields 1; Kacc 0; Kpush; Kacc 2; Kpush; Koffsetclosure 0;
      Kshort_apply 2; Kmakeblock 1 1; Kreturn 3;
      Klabel 5; Kpushfields 2; Kacc 2; Kreturn 4;
      Klabel 4; Kacc 0; Kreturn 2];
     [Klabel 2; Kclosure 1 0; Kpop 2; Kstop];
     [Klabel 1; Kconst (Const_ind ind0); Kreturn 1];
     [Klabel 0; Kconst (Const_ind ind0); Kstop]]%nat.
Proof. by vm_compute. Qed.

Example t19_run : result (compile_program ge t19) [] = Some (nat_v 5).
Proof. by vm_compute. Qed.

(** Partial application (GRABREC with too few arguments): the closure of
    the RESTART before GRABREC, applied later. *)
Definition t19_partial := Llet x (Lapp add [nat_l 2]) (Lapp (Lrel 0) [nat_l 3]).

Example t19_partial_wf : SimCompile.wf_lam 0 t19_partial = true.
Proof. by vm_compute. Qed.

Example t19_partial_run : result (compile_program ge t19_partial) [] = Some (nat_v 5).
Proof. by vm_compute. Qed.

Example t19_partial_value :
  result (compile_program ge (Lapp add [nat_l 2])) []
  = Some (Vclos (Cpos 14) closure_info [Vinfix [Cpos 15] [Vcodes [Cpos 61]] 0; nat_v 2]).
Proof. by vm_compute. Qed.

(** An accumulator as recursive argument (a free variable): the
    accumulator of the fixpoint atom; also after a recursive call. *)
Definition t19_accu := Lapp add [nat_l 2; Lrel 0].

Example t19_accu_wf : SimCompile.wf_lam 1 t19_accu = true.
Proof. by vm_compute. Qed.

Example t19_accu_run :
  result (compile_program ge t19_accu) [acc 0]
  = Some (accu_of (Vblock atom_fix_tag
                     [acc 0; Vclos (Cpos 18) closure_info
                               [Vinfix [Cpos 16] [Vcodes [Cpos 62]] 0; nat_v 2]]) []).
Proof. by vm_compute. Qed.

Example t19_accu_rec_run :
  result (compile_program ge (Lapp add [nat_l 2; blk 1 [Lrel 0]])) [acc 0]
  = Some (Vblock 1 [accu_of (Vblock atom_fix_tag
                               [acc 0; Vclos (Cpos 20) closure_info
                                         [Vinfix [Cpos 18] [Vcodes [Cpos 64]] 0; nat_v 2]]) []]).
Proof. by vm_compute. Qed.

(** Mutual recursion with a free variable [z] of the block (the toplevel
    free variable 0): [even O = z], [even (S p) = odd p], [odd O = 0],
    [odd (S p) = even p]. In the bodies (one argument), [odd] is
    [Lrel 1] (OFFSETCLOSURE 0), [even] is [Lrel 2] (OFFSETCLOSURE 1),
    [z] is [Lrel 3] (the block's free variable, ENVACC 0). *)
Definition even_b : lambda :=
  Llam [x] (Lcase ci0 pt0 (Lrel 0)
              (mk_lam_branches [Lrel 3] [([x], Lapp (Lrel 2) [Lrel 0]); ([x; x], int 0)])).
Definition odd_b : lambda :=
  Llam [x] (Lcase ci0 pt0 (Lrel 0)
              (mk_lam_branches [int 0] [([x], Lapp (Lrel 3) [Lrel 0]); ([x; x], int 0)])).
Definition evenodd (i : nat) : lambda :=
  Lfix i [mk_lfixdef 0 (Lind ind0 []) even_b; mk_lfixdef 0 (Lsort sProp) odd_b].

Example t19_evenodd_wf : SimCompile.wf_lam 1 (evenodd 0) && SimCompile.wf_lam 1 (evenodd 1).
Proof. by vm_compute. Qed.

Example t19_even_2 :
  result (compile_program ge (Lapp (evenodd 0) [nat_l 2])) [Vint 42] = Some (Vint 42).
Proof. by vm_compute. Qed.

Example t19_even_3 :
  result (compile_program ge (Lapp (evenodd 0) [nat_l 3])) [Vint 42] = Some (Vint 0).
Proof. by vm_compute. Qed.

Example t19_odd_3 :
  result (compile_program ge (Lapp (evenodd 1) [nat_l 3])) [Vint 42] = Some (Vint 42).
Proof. by vm_compute. Qed.

(** ** 20. Fixpoint bodies with a let-in before or between their lambdas
    (Rocq 9.3.x [add_grabrec]): with no leading lambda the code is
    GRABREC, RESTART, GRAB -1, then the body, whose value (a closure) is
    applied by its RETURN 0 to all the arguments; with a let-in between
    the lambdas and the recursive argument after it, GRAB 0 follows
    GRABREC and the body is always over-applied. *)

(** [add] with [let t := 0] before its lambdas: in the body [n] is
    [Lrel 0], [m] is [Lrel 1], [t] is [Lrel 2], [add] is [Lrel 3]. *)
Definition addl_body : lambda :=
  Lcase ci0 pt0 (Lrel 0)
    (mk_lam_branches [Lrel 1] [([x], blk 1 [Lapp (Lrel 4) [Lrel 2; Lrel 0]]); ([x; x], Lrel 3)]).
Definition addl : lambda :=
  Lfix 0 [mk_lfixdef 1 (Lind ind0 []) (Llet x (int 0) (Llam [x; x] addl_body))].

Example t20_wf : SimCompile.wf_lam 0 (Lapp addl [nat_l 2; nat_l 3]) = true.
Proof. by vm_compute. Qed.

Example t20_code :
  nth_error (cp_segments (compile ge (Lapp addl [nat_l 2; nat_l 3]))) 1 =
  Some [Krestart; Klabel 9%nat; Kgrabrec 1; Krestart; Kgrab (-1);
        Kconst (Const_b0 0); Kpush; Koffsetclosure 0; Kclosure 1%nat 1; Kreturn 1].
Proof. by vm_compute. Qed.

Example t20_run : result (compile_program ge (Lapp addl [nat_l 2; nat_l 3])) [] = Some (nat_v 5).
Proof. by vm_compute. Qed.

Example t20_partial_run :
  result (compile_program ge (Llet x (Lapp addl [nat_l 2]) (Lapp (Lrel 0) [nat_l 3]))) []
  = Some (nat_v 5).
Proof. by vm_compute. Qed.

Example t20_accu_run :
  exists v, result (compile_program ge (Lapp addl [nat_l 2; Lrel 0])) [acc 0] = Some v.
Proof. by eexists; vm_compute. Qed.

(** [add] with its recursive argument after a let-in:
    [fun m => let t := S m in fun n => ...], recursive argument 1. In the
    body, [n] is [Lrel 0], [t] is [Lrel 1], [m] is [Lrel 2], [add] is
    [Lrel 3]: [add m O = S m], [add m (S p) = S (add m p)]. *)
Definition addb_body : lambda :=
  Lcase ci0 pt0 (Lrel 0)
    (mk_lam_branches [Lrel 1] [([x], blk 1 [Lapp (Lrel 4) [Lrel 3; Lrel 0]]); ([x; x], Lrel 3)]).
Definition addb : lambda :=
  Lfix 0 [mk_lfixdef 1 (Lind ind0 []) (Llam [x] (Llet x (blk 1 [Lrel 0]) (Llam [x] addb_body)))].

Example t20_between_wf : SimCompile.wf_lam 0 (Lapp addb [nat_l 2; nat_l 3]) = true.
Proof. by vm_compute. Qed.

Example t20_between_run :
  result (compile_program ge (Lapp addb [nat_l 2; nat_l 3])) [] = Some (nat_v 6).
Proof. by vm_compute. Qed.

(** ** 21. Global constants (vmbytegen.ml:846-871): [C1 c d c], [c] and
    [d] constants. GETGLOBAL, PUSHGETGLOBAL after a push; one relocation
    (one global data slot) per constant ([Reloc_getglobal], shared). *)

Definition kc : kername := (MPfile [], "c").
Definition kd : kername := (MPfile [], "d").
Definition t21 := blk 1 [Lconst kc []; Lconst kd []; Lconst kc []].

Example t21_instructions :
  compile ge t21 =
  mk_compiled []
    [[Kgetglobal kc; Kpush; Kgetglobal kd; Kpush; Kgetglobal kc; Kmakeblock 3 1; Kstop]].
Proof. by vm_compute. Qed.

Example t21_code :
  compile_program ge t21 =
  mk_program []
    [ op GETGLOBAL; 0       (* 0: c, slot 0                    *)
    ; op PUSHGETGLOBAL; 1   (* 2: Kpush; Kgetglobal d, slot 1  *)
    ; op PUSHGETGLOBAL; 0   (* 4: Kpush; Kgetglobal c, slot 0  *)
    ; op MAKEBLOCK3; 1      (* 6                               *)
    ; op STOP ]             (* 8                               *)
    [Vint 7; Vint 7].
Proof. by vm_compute. Qed.

Example t21_run : result (compile_program ge t21) [] = Some (Vblock 1 [Vint 7; Vint 7; Vint 7]).
Proof. by vm_compute. Qed.

(** ** 22. Array literals (vmbytegen.ml:805-818). A literal of values is
    one global block of tag 0 (the blob), put in the kind block with the
    default and the handle, then copied by CHECKCAMLCALL1 on a label to
    itself (offset -1 from the label word). *)

Definition t22 := Lparray [int 1; int 2] (int 0).

Example t22_instructions :
  compile ge t22 =
  mk_compiled []
    [[Kconst (Const_b0 0); Kpush; Kconst (Const_blob [SCint 1; SCint 2]);
      Kmakeblock 2 0; Kmakeblock 1 0; Klabel 0; Kcamlprim Arraycopy 0; Kstop]]%nat.
Proof. by vm_compute. Qed.

Example t22_code :
  compile_program ge t22 =
  mk_program []
    [ op CONST0             (* 0: the default                  *)
    ; op PUSHGETGLOBAL; 0   (* 1: Kpush; the blob, slot 0      *)
    ; op MAKEBLOCK2; 0      (* 3: the kind block               *)
    ; op MAKEBLOCK1; 0      (* 5: the handle                   *)
    ; op CHECKCAMLCALL1; -1; 1 (* 7: copy, label 7, slot 1     *)
    ; op STOP ]             (* 10                              *)
    [Vblock 0 [Vint 1; Vint 2]; Vcamlprim Arraycopy].
Proof. by vm_compute. Qed.

(** A literal with an element that is not a value: the three blocks are
    built in line, the handle by the ghost [Kmkparray] (MAKEBLOCK1 0, at
    position 10 in the table of literals). *)

Definition t23 := Lparray [blk 1 [int 3]; int 4] (int 0).

Example t23_instructions :
  compile ge t23 =
  mk_compiled []
    [[Kconst (Const_b0 0); Kpush; Kconst (Const_b0 4); Kpush; Kconst (Const_b0 3);
      Kmakeblock 1 1; Kmakeblock 2 0; Kmakeblock 2 0; Kmkparray; Kstop]]%nat.
Proof. by vm_compute. Qed.

Example t23_code :
  compile_program ge t23 =
  mk_program_lit [10] []
    [ op CONST0             (* 0: the default                  *)
    ; op PUSHCONSTINT; 4    (* 1                               *)
    ; op PUSHCONST3         (* 3                               *)
    ; op MAKEBLOCK1; 1      (* 4: C1 3                         *)
    ; op MAKEBLOCK2; 0      (* 6: the elements                 *)
    ; op MAKEBLOCK2; 0      (* 8: the kind block               *)
    ; op MAKEBLOCK1; 0      (* 10: the handle                  *)
    ; op STOP ]             (* 12                              *)
    [].
Proof. by vm_compute. Qed.

Example t23_lits : lit_table (cp_segments (compile ge t23)) = [10].
Proof. by vm_compute. Qed.

(** ** 23. An operation on arrays (vmbytegen.ml:820-841): [get] on [t23]
    and [1]. The main code evaluates the real arguments and calls
    CHECKCAMLCALL2, whose label leads to the out-of-line fallback: the
    type parameter and the arguments are pushed, then the constant [kc]
    applied to its (closed) instance is applied to them, and BRANCH jumps
    back to the label after the call. *)

Definition t24 := Lcamlprim kc [Level.lzero] Arrayget [Lind ind0 []; t23; int 1].

Example t24_instructions :
  compile ge t24 =
  mk_compiled []
    [[Kconst (Const_b0 1); Kpush;
      Kconst (Const_b0 0); Kpush; Kconst (Const_b0 4); Kpush; Kconst (Const_b0 3);
      Kmakeblock 1 1; Kmakeblock 2 0; Kmakeblock 2 0; Kmkparray;
      Kcamlprim Arrayget 1; Klabel 0; Kstop];
     [Klabel 1; Kpush; Kconst (Const_ind ind0); Kpush;
      Kconst (Const_univ_instance [Level.lzero]); Kpush; Kgetglobal kc; Kshort_apply 1;
      Kshort_apply 3; Kbranch 0]]%nat.
Proof. by vm_compute. Qed.

Example t24_code :
  cwords (pg_code (compile_program ge t24)) =
    [ op CONST1             (* 0: the index                    *)
    ; op PUSHCONST0         (* 1: Kpush; the default of t23    *)
    ; op PUSHCONSTINT; 4    (* 2                               *)
    ; op PUSHCONST3         (* 4                               *)
    ; op MAKEBLOCK1; 1      (* 5                               *)
    ; op MAKEBLOCK2; 0      (* 7                               *)
    ; op MAKEBLOCK2; 0      (* 9                               *)
    ; op MAKEBLOCK1; 0      (* 11: the handle                  *)
    ; op CHECKCAMLCALL2; 3; 0 (* 13: label 17, slot 0          *)
    ; op STOP               (* 16: label 0                     *)
    ; op PUSHGETGLOBAL; 1   (* 17: label 1; the parameter      *)
    ; op PUSHGETGLOBAL; 2   (* 19: the instance                *)
    ; op PUSHGETGLOBAL; 3   (* 21: kc                          *)
    ; op APPLY1             (* 23                              *)
    ; op APPLY3             (* 24                              *)
    ; op BRANCH; -10 ]      (* 25: label 0                     *)
    ++ static_code 0 0.
Proof. by vm_compute. Qed.

Example t24_lits : pg_lit (compile_program ge t24) = [11].
Proof. by vm_compute. Qed.
