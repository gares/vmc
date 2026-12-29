(** * The computed checks of the main theorems on programs with arrays

    Terms with primitive arrays, quoted from Rocq by MetaRocq, translated
    by the model ([vm_lambda_of_term], with a table of primitive
    operations whose six operations on arrays are those of
    [Corelib.Array.PrimArray]), compiled ([compile_program_fast]) and
    linked as in UnivApplicable.v. On each program the checks that the
    main theorems take as computed hypotheses are run ([checks]):
    [lit_check] (the ghost table of the literal handles, Refine/ProgCheck.v),
    [load_check] (Refine/Load.v), [link_check_on] (Compile/Link.v) and the
    two halves of [code_check] ([prog_smallb], [stack_ok_fast]).

    The literals cover each way the compiler builds one: elements built
    by MAKEBLOCK1, MAKEBLOCK2, MAKEBLOCK3 and MAKEBLOCK n ([l_mk1],
    [l_mk2], [l_mk3], [l_mk5]), nested ([l_nest]) and under a binder
    ([l_fun]); elements that are values, one blob then a copy ([l_blob],
    and the empty literal [l_empty]). The operations are applied in
    [l_ops], [d_len], [d_lenc] and [d_get].

    - [Lits]: an environment with the literals built by MAKEBLOCK only.
      Every check holds ([lits_ok]), and the machine runs them.
    - [All]: an environment with all of them. [lit_check], [prog_smallb]
      and [stack_ok_fast] hold; [load_check] and [link_check_on] do not
      ([all_checks]), and the machine computes the expected values
      ([all_runs]). [load_check] fails on the global data
      [Vcamlprim op] of the OCaml functions (every program has the one of
      [copy], through the linked body of [l_blob]) and on [Varray]
      values ([Load.plain] is [false] on both: the loader does not lay
      them out yet). [link_check_on] fails on [evals_fun] for the linked
      bodies that apply an operation ([EvalFun.eval_ok_fun] gives [None]
      on [Lcamlprim]). *)

(** The program, defined before the imports of MetaRocq and VMC, whose
    notations hide the syntax of array literals. *)
From Corelib Require Import PrimInt63 PrimArray.

Module ParrayProg.
Axiom ax : nat.
Definition l_mk1 : array nat := [| ax | O |].
Definition l_mk2 : array nat := [| ax; O | O |].
Definition l_mk3 : array nat := [| ax; O; ax | O |].
Definition l_mk5 : array nat := [| ax; ax; O; ax; ax | ax |].
Definition l_nest : array (array nat) := [| [| ax | O |]; [| O; ax | ax |] | [| O; ax | ax |] |].
Definition l_fun : nat -> array nat := fun x => [| x; O | x |].
Definition l_blob : array nat := [| O; 1; 2 | O |].
Definition l_empty : array nat := [| | ax |].
Definition l_ops : nat :=
  get (set (copy [| ax; O | O |]) 0%uint63 (default (make 3%uint63 ax)))
    (length [| O; ax | O |]).
Definition d_len : int := length [| O; ax | O |].
Definition d_lenc : int := length [| O; 1 | O |].
Definition d_get : nat := get [| ax; O | O |] 1.
End ParrayProg.

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICProgram.
From Stdlib Require Import ZArith List.
From VMC.Spec Require Import ArrOps PrimRed.
From VMC.Compile Require Import Emit FastEmit Bytegen Link.
From VMC.Lambda Require Import Syntax Translate Optimize Ctable Conv.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load ProgCheck.
From VMC.Main Require Import VmCheck.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations ParrayProg.

#[local] Existing Instance default_checker_flags.

Module ParrayCommon.

MetaRocq Quote Definition q_make := @PrimArray.make.
MetaRocq Quote Definition q_get := @PrimArray.get.
MetaRocq Quote Definition q_default := @PrimArray.default.
MetaRocq Quote Definition q_set := @PrimArray.set.
MetaRocq Quote Definition q_copy := @PrimArray.copy.
MetaRocq Quote Definition q_length := @PrimArray.length.
MetaRocq Quote Definition q_array := PrimArray.array.
MetaRocq Quote Definition q_int := PrimInt63.int.
MetaRocq Quote Definition q_nat := nat.

Definition kn_of (t : Ast.term) : kername := match t with Ast.tConst k _ => k | _ => (MPfile [], ""%bs) end.

Definition nat_ind : inductive := Eval vm_compute in
  match q_nat with Ast.tInd i _ => i | _ => {| inductive_mind := (MPfile [], ""%bs); inductive_ind := 0 |} end.

Definition arr_ops : list (kername * arr_op) := Eval vm_compute in
  [(kn_of q_make, Arraymake); (kn_of q_get, Arrayget); (kn_of q_default, Arraydefault);
   (kn_of q_set, Arrayset); (kn_of q_copy, Arraycopy); (kn_of q_length, Arraylength)].

(** The table: the six operations on arrays, no operation on integers
    (the bool, comparison, carry and pair slots are never read). *)
#[export] Instance PT : prim_table :=
  {| pt_op _ := None; pt_bool := nat_ind; pt_cmp := nat_ind; pt_int := kn_of q_int;
     pt_carry := nat_ind; pt_pair := nat_ind;
     pt_arr_op kn := option_map snd (find (fun '(kn', _) => eqb kn kn') arr_ops);
     pt_array := kn_of q_array;
     pt_op_arr_op _ H := False_ind _ (H eq_refl) |}.

Definition env_of (p : Ast.Env.program) : global_env_ext :=
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext p.1)) : global_env, Monomorphic_ctx).

Definition body_of (Σ : global_env_ext) (q : Ast.term) : term :=
  match lookup_env Σ (kn_of q) with Some (ConstantDecl {| cst_body := Some b |}) => b | _ => tRel 0 end.

Definition M : nat := 40.
Definition fuel : nat := 1000.

Section Checks.
Variable (Σ : global_env_ext) (tab : ctab).

Definition ge0 : glob_env := genv (List.map fst tab) [nat_ind] [] [] M Σ.
Definition lam_of (t : term) : option lambda := vm_lambda_of_term Σ (ctab_get tab) t.
Definition P_of (lam : lambda) vals : program := compile_program_fast (link_env ge0 tab vals) lam.

(** The checks on the program of [t], once translated: [lit_check],
    [load_check], [link_check_on], [prog_smallb], [stack_ok_fast]. *)
Definition checks (t : term) : option (list bool) :=
  match lam_of t with
  | None => None
  | Some lam =>
      let vals := load_vals fuel ge0 tab lam in
      let P := P_of lam vals in
      Some [ProgCheck.lit_check (pg_code P);
            Load.load_check fw (pg_code P) (pg_globals P) (accumulate_pos P) (Vint 0);
            link_check_on P 200 fuel ge0 tab vals 0 lam;
            ProgCheck.prog_smallb (pg_code P);
            ProgCheck.stack_ok_fast (pg_code P) (pg_globals P)]
  end.

(** The accumulator at the end of the run of the abstract machine on the
    program of [t]. *)
Definition run_of (t : term) : option value :=
  match lam_of t with
  | None => None
  | Some lam =>
      let P := P_of lam (load_vals fuel ge0 tab lam) in
      match run fuel (pg_code P) (pg_globals P) (mkState (Cpos 0) [] (Vint 0) (Vint 0) 0 []) with
      | Some (Halt s) => Some (st_accu s)
      | _ => None
      end
  end.

(** The literal handles of the program of [t]: those of the term and of
    the linked bodies. *)
Definition nlits (t : term) : nat :=
  match lam_of t with
  | None => 0
  | Some lam => List.length (clit (pg_code (P_of lam (load_vals fuel ge0 tab lam))))
  end.

End Checks.
End ParrayCommon.

Import ParrayCommon.

(** ** The literals built by MAKEBLOCK *)

Module Lits.

MetaRocq Quote Recursively Definition prog_q :=
  (let _ := l_mk1 in let _ := l_mk2 in let _ := l_mk3 in let _ := l_mk5 in
   let _ := l_nest in l_fun).
MetaRocq Quote Definition q_mk1 := l_mk1.
MetaRocq Quote Definition q_mk2 := l_mk2.
MetaRocq Quote Definition q_mk3 := l_mk3.
MetaRocq Quote Definition q_mk5 := l_mk5.
MetaRocq Quote Definition q_nest := l_nest.
MetaRocq Quote Definition q_fun := l_fun.

Definition Σ : global_env_ext := Eval vm_compute in env_of prog_q.
Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition ts : list term := Eval vm_compute in
  List.map (body_of Σ) [q_mk1; q_mk2; q_mk3; q_mk5; q_nest; q_fun].

Example lits_ok : List.map (checks Σ tab) ts = List.repeat (Some (List.repeat true 5%nat)) 6%nat.
Proof. vm_compute. reflexivity. Qed.

(** The handles of the term and of the linked bodies. *)
Example lits_handles : List.map (nlits Σ tab) ts = [10; 10; 10; 10; 13; 10]%nat.
Proof. vm_compute. reflexivity. Qed.

(** The machine builds the arrays ([ax] is an accumulator; [l_fun] is a
    closure). *)
Example lits_run :
  List.map (fun t => if run_of Σ tab t is Some (Varray es _) then List.length es else 0%nat) ts
  = [1; 2; 3; 5; 2; 0]%nat.
Proof. vm_compute. reflexivity. Qed.

End Lits.

(** ** All the terms *)

Module All.

MetaRocq Quote Recursively Definition prog_q :=
  (let _ := l_mk1 in let _ := l_mk2 in let _ := l_mk3 in let _ := l_mk5 in
   let _ := l_nest in let _ := l_fun in let _ := l_blob in let _ := l_empty in
   let _ := d_len in let _ := d_lenc in let _ := d_get in l_ops).
MetaRocq Quote Definition q_mk1 := l_mk1.
MetaRocq Quote Definition q_mk2 := l_mk2.
MetaRocq Quote Definition q_mk3 := l_mk3.
MetaRocq Quote Definition q_mk5 := l_mk5.
MetaRocq Quote Definition q_nest := l_nest.
MetaRocq Quote Definition q_fun := l_fun.
MetaRocq Quote Definition q_blob := l_blob.
MetaRocq Quote Definition q_empty := l_empty.
MetaRocq Quote Definition q_ops := l_ops.
MetaRocq Quote Definition q_len := d_len.
MetaRocq Quote Definition q_lenc := d_lenc.
MetaRocq Quote Definition q_dget := d_get.

Definition Σ : global_env_ext := Eval vm_compute in env_of prog_q.
Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition ts : list term := Eval vm_compute in
  List.map (body_of Σ) [q_mk1; q_mk2; q_mk3; q_mk5; q_nest; q_fun; q_blob; q_empty;
                        q_ops; q_len; q_lenc; q_dget].

(** [lit_check], [prog_smallb] and [stack_ok_fast] hold; [load_check] and
    [link_check_on] do not (see the header). *)
Example all_checks :
  List.map (checks Σ tab) ts = List.repeat (Some [true; false; false; true; true]) 12%nat.
Proof. vm_compute. reflexivity. Qed.

(** The machine computes the operations: [l_ops] and [d_get] are [O],
    [d_len] and [d_lenc] are [2]. *)
Example all_runs :
  List.map (run_of Σ tab) (List.skipn 8%nat ts) = [Some (Vint 0); Some (Vint 2); Some (Vint 2); Some (Vint 0)].
Proof. vm_compute. reflexivity. Qed.

End All.
