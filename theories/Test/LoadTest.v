(** * The loading theorem on compiled programs

    [Load.load_run] (Refine/Load.v) applied to programs that call the
    constant [c] of Compile/Tests.v, whose body is the fixpoint [add] of
    its section 19. The body of [c] is linked after the code of the
    program, and the global datum of [c] is the value of that body: a
    pointer [Vinfix] into a block of recursive closures. The hypotheses of
    [load_run] are two computations ([load_check], [run_check]).

    The last section computes the code fragment [popstop_code n] that the
    re-entry on the branches of a stuck match returns to. *)
From Stdlib Require Import ZArith List.
From stdpp Require Import base relations.
From VMC.Machine Require Import Opcodes Values Machine StackCheck.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytegen Emit Tests.
From VMC.Repr Require Model ModelInt63 ModelParrayStep.
From VMC.Refine Require Import Repr SimSwitch Load.
From VMC.Main Require Import Reentry.
From Stdlib Require Import ssreflect.
Import ListNotations.
Open Scope Z_scope.

(** [c] is linked, with [add] as its body: [CLOSUREREC] is at [p], the
    function 8 words after it, the code of its type 54 words after it. *)
Definition fix_val (p : Z) : value := Vinfix [Cpos (p + 8)] [Vcodes [Cpos (p + 54)]] 0.
Definition ge_add_accu (M : nat) (p : Z) : glob_env :=
  mk_glob_env (fun _ => rtbl0) (fun _ => 0%nat) (fun _ => 1%nat) (fun _ => 2%nat)
    (fun _ => fix_val p) [(kc, Global, add)] M (fun _ => 3%nat) Global.
Definition ge_add : Z -> glob_env := ge_add_accu 0.

(** Foreign values are integers. *)
Definition fw_nat (k : nat) : Model.word := Model.WInt (Z.of_nat k).

Definition env_of (fvs : list value) : value := Vclos (Cpos 0) closure_info fvs.
Definition init_state (fvs : list value) : state := mkState (Cpos 0) [] (Vint 0) (env_of fvs) 0 [].

(** The program [P], loaded with the free variables [fvs], has a run of
    the memory-level machine that returns a word representing [v]. *)
Definition returns (P : program) (fvs : list value) (v : value) : Prop :=
  let acc := accumulate_pos P in
  exists gdp σ0 σ1 r m,
    repr_state acc fw_nat no_cells σ0 (init_state fvs) /\
    repr_gd (pg_globals P) acc fw_nat gdp no_cells (Model.st_heap σ0) /\
    rtc (ModelParrayStep.vm_step_pa (pg_code P) (clit (pg_code P)) acc gdp) σ0 σ1 /\
    Model.final (pg_code P) σ1 r /\ repr_val acc fw_nat m (Model.st_heap σ1) v r.

(** The two computations, for [load_run]. *)
Definition returnsb (fuel : nat) (P : program) (fvs : list value) : option value :=
  if load_check fw_nat (pg_code P) (pg_globals P) (accumulate_pos P) (env_of fvs) &&
     (if clit (pg_code P) is [] then true else false)
  then option_map st_accu (run_check fuel (pg_code P) (pg_globals P) (init_state fvs))
  else None.

Lemma returnsb_ok fuel P fvs v : returnsb fuel P fvs = Some v -> returns P fvs v.
Proof.
rw /returnsb. case Hl: load_check => //. case Hc: (clit (pg_code P)) => [|? ?] //=.
case Hr: run_check => [s|] //= [<-].
have [gdp [σ0 [σ1 [r [m [[Hs0 [Hgd _]] [Hrun [Hfin [Hv _]]]]]]]]] :=
  load_run _ _ _ fw_nat 0 _ _ _ Hc Hl Hr.
by exists gdp, σ0, σ1, r, m.
Qed.

(** ** A closed program: [c 2 3] *)

Definition p_add : program := compile_program (ge_add 16) (Lapp (Lconst kc []) [nat_l 2; nat_l 3]).

(** The global datum of [c] is the value of its linked body, whose code
    ([CLOSUREREC]) is at 16. *)
Example p_add_slot :
  nth_error (pg_globals p_add) 0 = Some (fix_val 16) /\
  option_map (fun o => match o with Halt s | Continue s => st_accu s end)
    (run 2 (pg_code p_add) (pg_globals p_add) (mkState (Cpos 16) [] (Vint 0) (env_of []) 0 []))
  = Some (fix_val 16).
Proof. by vm_compute. Qed.

Example p_add_returns : returns p_add [] (nat_v 5).
Proof. by apply: (returnsb_ok 200); vm_compute. Qed.

(** ** A free variable: [c 2 (C1 x)] *)

(** The run ends on the accumulator [x]: [C1 (c 2 x)], with [c 2 x] the
    accumulator of a blocked fixpoint. The names of the atoms are foreign
    values. *)
Definition p_accu : program :=
  compile_program (ge_add 12) (Lapp (Lconst kc []) [nat_l 2; blk 1 [Lrel 0]]).

Example p_accu_returns :
  returns p_accu [acc 0]
    (Vblock 1 [accu_of (Vblock atom_fix_tag
                 [acc 0; Vclos (Cpos 22) closure_info [fix_val 12; nat_v 2]]) []]).
Proof. by apply: (returnsb_ok 200); vm_compute. Qed.

(** ** A longer code image: 2068 words, 1000 recursive calls *)

Definition p_long : program :=
  compile_program (ge_add 2010) (Lapp (Lconst kc []) [nat_l 2; nat_l 1000]).

Example p_long_returns : returns p_long [] (nat_v 1002).
Proof. by apply: (returnsb_ok (2 ^ 14)); vm_compute. Qed.

(** ** A stuck match not in tail position, and its [popstop_code] *)

(** [fun y => C1 (match x with C0 => y | C1 z => z | C2 z w => z end)] on
    the argument 5, with [x] free: the match is not in tail position, and
    saves the argument [y]. The image has [M] fragments MAKEACCU. *)
Definition p_switch_accu (M : nat) : program :=
  compile_program (ge_add_accu M 0)
    (Lapp (Llam [x] (blk 1 [Lcase ci0 pt0 (Lrel 1)
       (mk_lam_branches [Lrel 0] [([x], Lrel 0); ([x; x], Lrel 1)])])) [nat_l 5]).

Definition p_switch : program := p_switch_accu 0.

(** The zipper of the stuck match that the run returns, as [vm.ml]'s
    [vswitch]. *)
Definition p_switch_sw : option vswitch :=
  if returnsb 200 p_switch [acc 0]
    is Some (Vblock 1 [Vclos Caccumulate _ [Vblock _ [_; z]]]) then vswitch_of z else None.

(** The match saved one word; the image has [popstop_code 1], the words
    POP 1; STOP, and the run of the branches ends there: on the constructor
    [C0] it returns [y]. *)
Example p_switch_popstop :
  if p_switch_sw is Some sw then
    if popstop_pos p_switch (length (sw_stk sw)) is Some ps then
      is_tailrec_switch (sw_annot sw) = Some false /\ sw_stk sw = [nat_v 5] /\
      firstn 3 (skipn (Z.to_nat ps) (pg_code p_switch)) = [op POP; 1; op STOP] /\
      run 100 (pg_code p_switch) (pg_globals p_switch)
        (branch_state (stop_pos p_switch) (fun _ => ps) sw false (Vint 0) [] []) =
      Some (Halt (mkState (Cpos (ps + 2)) [] (nat_v 5) val_unit 0 []))
    else False
  else False.
Proof. by vm_compute. Qed.

(** The stack check accepts the code after the program, with and without
    MAKEACCU fragments: it reads each word of the code as an instruction,
    the operands of the fragments too. *)
Example p_switch_stack :
  forallb (fun M => let P := p_switch_accu M in
    stack_ok (pg_code P) (pg_globals P)) [0; 1; 40; 200]%nat = true.
Proof. by vm_compute. Qed.
