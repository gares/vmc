(** * Tests of the linker

    The table of compiled constants [tab], written by hand: addition of
    natural numbers (a fixpoint), a function that calls it, two constants
    whose bodies need evaluation (a partial application of the fixpoint
    and a full application), a constant without body and an alias; then
    universe-polymorphic constants ([ptab]). The
    loader of Link.v computes their values, and [link_check] accepts them,
    so that the hypotheses of the main theorems on the constants hold for
    the programs that use them. *)

From Stdlib Require Import List ZArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Machine Require CodeBound.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit Sim SimProgram Static EvalFun Link.
From Stdlib Require Import ssreflect.
Import ListNotations.

Open Scope nat_scope.

(** Natural numbers: the constant constructor 0, and the constructor of
    tag 1 with one argument. *)
Definition nat_ind0 : inductive := {| inductive_mind := (MPfile [], "nat"); inductive_ind := 0 |}.
Definition nat_ci : case_info :=
  {| ci_ind := nat_ind0; ci_npar := 0; ci_relevance := Relevant |}.

Fixpoint nat_s (n : nat) : sconst := match n with 0 => SCint 0 | S n => SCblock 1 [nat_s n] end.
Fixpoint nat_v (n : nat) : value := match n with 0 => Vint 0 | S n => Vblock 1 [nat_v n] end.

Definition ge0 : glob_env :=
  mk_glob_env (fun _ => [(0, 0); (1, 1)]) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => Vint 0) [] 0 (fun _ => 3) Global.

Definition x := anonR.
Definition kn (s : ident) : kername := (MPfile [], s).

(** [fix add n m := match m with 0 => n | S p => S (add n p) end]. *)
Definition add_lam : lambda :=
  Lfix 0 [mk_lfixdef 1 (Lind nat_ind0 [])
    (Llam [x; x] (Lcase nat_ci (Llam [x] (Lind nat_ind0 [])) (Lrel 0)
       (mk_lam_branches [Lrel 1] [([x], Lmakeblock 1 [Lapp (Lrel 3) [Lrel 2; Lrel 0]])])))].

(** The newest constant first, as [ctab_of] gives it. *)
Definition tab : ctab :=
  [ (kn "six", Some (BCdefined [] (Lapp (Lconst (kn "double") []) [Lval (nat_s 3)])));
    (kn "plus", Some (BCalias (kn "add")));
    (kn "add_two", Some (BCdefined [] (Lapp (Lconst (kn "add") []) [Lval (nat_s 2)])));
    (kn "double", Some (BCdefined [] (Llam [x] (Lapp (Lconst (kn "add") []) [Lrel 0; Lrel 0]))));
    (kn "axiom", Some BCconstant);
    (kn "add", Some (BCdefined [] add_lam));
    (kn "nat", None) ].

(** [add_two (double six)] *)
Definition prog : lambda :=
  Lapp (Lconst (kn "add_two") []) [Lapp (Lconst (kn "double") []) [Lconst (kn "six") []]].

Definition vals : list (kername * value) := Eval vm_compute in load_vals 100 ge0 tab prog.
Definition ge : glob_env := link_env ge0 tab vals.

Example six_val : ge_const_val ge (kn "six") = nat_v 6.
Proof. by vm_compute. Qed.

Example prog_check : link_check 100 100 ge0 tab vals 0 prog.
Proof. by vm_compute. Qed.

Example prog_run :
  let P := compile_program ge prog in
  body_val 1000 (pg_code P) (pg_globals P) 0 = Some (nat_v 14).
Proof. by vm_compute. Qed.

#[local] Instance tab_univs : ctable_univs_bounded (ctab_get tab).
Proof. by apply: ctab_univs_check_ok; vm_compute. Qed.

(** The hypotheses of the main theorems on the constants. *)
Example prog_slots ak :
  let P := compile_program ge prog in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge prog) ak noslot (ctab_get tab) [].
Proof. exact (link_check_slots _ _ _ _ _ _ _ prog_check ak). Qed.

Example prog_gd_ok k n : field (ge_const_val ge k) 1 <> Some (Vforeign n).
Proof. exact: link_check_gd_ok prog_check k n. Qed.

Example prog_vb k : CodeBound.vb (bset ge prog) (ge_const_val ge k).
Proof. exact: link_check_vb prog_check k. Qed.

Example prog_link_wf : link_wf ge.
Proof. exact: link_check_link_wf prog_check. Qed.

(** The same values serve another program whose code has the same size. *)
Definition prog2 : lambda :=
  Lapp (Lconst (kn "double") []) [Lapp (Lconst (kn "add_two") []) [Lconst (kn "six") []]].

Example prog2_check : link_check 100 100 ge0 tab vals 0 prog2.
Proof. by vm_compute. Qed.

(** A wrong value is rejected: the values of a program whose code has
    another size. *)
Example other_size : link_check 100 100 ge0 tab vals 0 (Lconst (kn "six") []) = false.
Proof. by vm_compute. Qed.

(** So is a body that uses a constant linked after it. *)
Example bad_order :
  let tab' := List.rev tab in
  link_check 100 100 ge0 tab' (load_vals 100 ge0 tab' prog) 0 prog = false.
Proof. by vm_compute. Qed.

(** Universe-polymorphic constants (one universe variable): the identity,
    and a function that applies it to its argument at its own instance.
    Their slots hold the closures of their bodies. *)
Definition ptab : ctab :=
  [ (kn "papp", Some (BCdefined_poly 1 []
       (Llam [x] (Lapp (Lconst (kn "pid") [Level.lvar 0]) [Lrel 0]))));
    (kn "pid", Some (BCdefined_poly 1 [] (Llam [x] (Lrel 0)))) ] ++ tab.

Definition pvals : list (kername * value) := Eval vm_compute in load_vals 100 ge0 ptab prog.

Example poly_check : link_check 100 100 ge0 ptab pvals 0 prog.
Proof. by vm_compute. Qed.

#[local] Instance ptab_univs : ctable_univs_bounded (ctab_get ptab).
Proof. by apply: ctab_univs_check_ok; vm_compute. Qed.

Example poly_slots ak :
  let ge := link_env ge0 ptab pvals in
  let P := compile_program ge prog in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge prog) ak noslot (ctab_get ptab) [].
Proof. exact (link_check_slots _ _ _ _ _ _ _ poly_check ak). Qed.

(** A body whose universe variables are not those of its constant is
    rejected. *)
Example poly_open :
  let ptab' := (kn "bad", Some (BCdefined_poly 1 [] (Llam [x] (Lconst (kn "pid") [Level.lvar 1])))) :: ptab in
  link_check 100 100 ge0 ptab' (load_vals 100 ge0 ptab' prog) 0 prog = false.
Proof. by vm_compute. Qed.
