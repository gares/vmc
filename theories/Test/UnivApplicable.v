(** * The main theorems on a program with universe-polymorphic constants

    The program of [Univ] is quoted from Rocq by MetaRocq: polymorphic
    constants over monomorphic data, [pid@{u}], [twice@{u}], and
    [swap@{u v}], whose body calls [twice@{v}] and [pid@{v}]: their instance
    [[Var 1]] is neither closed nor that of [swap], so its code runs
    SUBSTINSTANCE. The term [val_term] applies them at the instances [Set],
    [w] and [Set, w] of a global level [w], and computes [4]. Also
    [pT@{u} := Type@{u}] (an open sort in a body) and an axiom [pA@{u}].

    The hypotheses of [Top.vm_conv_sound_same_type] that do not depend on
    the term hold by computation ([env_checks]), and the linker accepts the
    polymorphic bodies ([links_ok]). The abstract machine computes [4]
    ([l2_value]), running SUBSTINSTANCE. The theorem does not apply,
    however:
    - [wf_lam] (Compile/SimCompile.v), which [vm_ran] and the linker
      require of the term and of every monomorphic body, admits a constant
      in the universe mode [Global] only with the empty instance. Every
      occurrence of a polymorphic constant outside a polymorphic body is
      rejected ([top_not_wf]), so no term that the theorems cover reaches a
      polymorphic body, and neither do [pT@{Set}] or [pA@{Set}]
      ([types_not_wf]);
    - the checked run of the abstract machine ([Load.run_check], for
      [VmCheck.vm_ran_check]) refuses SUBSTINSTANCE ([Load.l2_statb]), and
      the memory-level machine as a function ([Exec.exec_run], for
      [VmCheck.vm_ran_exec]) has no case for it: both stop there
      ([checked_run_stops], [exec_stops]).
    For a test of sorts and instances in the conversion test, the decoder
    [VmCheck.dec] reads no level ([dec_level] is [None]), and
    [VmCheck.genv] names all levels by the same key, so a global level
    cannot be read back; the checker of ConvL3Check.v has no case for a
    sort applied to an instance nor for the instances of two constants. *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateToPCUIC.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From Stdlib Require Import ZArith List.
From VMC.Spec Require Import PrimRed.
From VMC.Compile Require Import Emit FastEmit Bytegen SimCompile Link.
From VMC.Lambda Require Import Syntax Translate Optimize Ctable.
From VMC.Machine Require Import Values Machine.
From VMC.Refine Require Load Repr Exec.
From VMC.Main Require Import VmCheck.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Set Warnings "already-declared-rewrite-hint-db".
Import ListNotations.

#[local] Existing Instance default_checker_flags.
#[local] Existing Instance no_prims.

Module Univ.

(** ** The program *)

Polymorphic Definition pid@{u} (A : Type@{u}) (x : A) : A := x.
Polymorphic Definition twice@{u} (A : Type@{u}) (f : A -> A) (x : A) : A := f (f x).
Polymorphic Definition swap@{u v} (A : Type@{v}) (f : A -> A) (x : A) : A :=
  twice@{v} A (pid@{v} (A -> A) f) x.
Polymorphic Definition pT@{u} : Type@{u+1} := Type@{u}.
Polymorphic Axiom pA@{u} : Type@{u}.

Universe w.
Definition val_test : nat := twice@{w} nat S (swap@{Set w} nat S (pid@{Set} nat O)).
Definition ty_T : Type@{Set+1} := pT@{Set}.
Definition ty_A : Type@{Set} := pA@{Set}.

MetaRocq Quote Recursively Definition prog_q := (val_test, ty_T, ty_A).
MetaRocq Quote Definition val_q := val_test.
MetaRocq Quote Definition ty_T_q := ty_T.
MetaRocq Quote Definition ty_A_q := ty_A.
MetaRocq Quote Definition nat_q := nat.

Definition Σ : global_env_ext := Eval vm_compute in
  (PCUICProgram.global_env_ext_map_global_env_ext
     (TemplateToPCUIC.trans_global (Ast.Env.empty_ext prog_q.1)) : global_env, Monomorphic_ctx).

Definition kn_of (t : Ast.term) : kername := match t with Ast.tConst k _ => k | _ => (MPfile [], ""%bs) end.
Definition body_of (kn : kername) : term :=
  match lookup_env Σ kn with
  | Some (ConstantDecl {| cst_body := Some b |}) => b
  | _ => tRel 0
  end.
Definition val_term : term := Eval vm_compute in body_of (kn_of val_q).
Definition ty_T_term : term := Eval vm_compute in body_of (kn_of ty_T_q).
Definition ty_A_term : term := Eval vm_compute in body_of (kn_of ty_A_q).
Definition nat_ind : inductive := Eval vm_compute in
  match nat_q with Ast.tInd i _ => i | _ => mkInd (kn_of val_q) 0 end.

(** The value [4] of the machine. *)
Fixpoint nat_val (n : nat) : value := if n is S n then Vblock 1 [nat_val n] else Vint 0.

(** ** Compiling and linking *)

Definition M : nat := 40.
Definition tab : ctab := Eval vm_compute in ctab_of Σ.
Definition cs : list kername := Eval vm_compute in List.map fst tab.
Definition ids : list inductive := [nat_ind].
Definition ge0 : glob_env := genv cs ids [] M Σ.

Definition fuel : nat := 1000.
Definition get {A} (d : A) (o : option A) : A := match o with Some a => a | None => d end.
Definition lam_of (t : term) : lambda := get (Lrel 0) (vm_lambda_of_term Σ (ctab_get tab) t).

Definition lam1 : lambda := Eval vm_compute in lam_of val_term.
Definition vals1 := Eval vm_compute in load_vals fuel ge0 tab lam1.
Definition ge1 : glob_env := link_env ge0 tab vals1.
Definition P1 : program := compile_program_fast ge1 lam1.
Definition mem1 := Eval vm_compute in Load.load_mem (accumulate_pos P1) fw (pg_globals P1) M (Vint 0).
Definition st0 : state := mkState (Cpos 0) nil (Vint 0) (Vint 0) 0 nil.

(** ** What holds *)

Example env_checks : mono_check Σ.1 && ctors_check Σ.1 && prims_undeclared Σ.1 = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(** The linked bodies: [twice], [pid], [swap] and [pT], polymorphic, and
    [val_test], [ty_T] and [ty_A], monomorphic. The monomorphic ones fail
    [link_ok], because they use polymorphic constants. *)
Example links_ok :
  List.map (fun kb => (kb.1.2, link_ok kb)) (links tab) =
  [(Bound 1%nat, true); (Bound 1%nat, true); (Bound 2%nat, true); (Global, false);
   (Bound 1%nat, true); (Global, false); (Global, false)].
Proof.
vm_cast_no_check (@eq_refl _ [(Bound 1%nat, true); (Bound 1%nat, true); (Bound 2%nat, true); (Global, false);
   (Bound 1%nat, true); (Global, false); (Global, false)]).
Qed.

Example bodies_run :
  evals_fun 200 (ctab_get tab) [] (links tab) &&
  runs_ok fuel ge1 (pg_code P1) (pg_globals P1) (links tab) (image_starts ge1 lam1) = true.
Proof. vm_cast_no_check (@eq_refl _ true). Qed.

(** The abstract machine computes [4]. *)
Example l2_value :
  (if run fuel (pg_code P1) (pg_globals P1) st0 is Some (Halt s) then st_accu s else Vint 1) = nat_val 4.
Proof. vm_cast_no_check (@eq_refl _ (nat_val 4)). Qed.

(** ** What fails *)

Example top_not_wf : wf_lam 0 lam1 = false /\ link_check_on P1 200 fuel ge0 tab vals1 0 lam1 = false.
Proof. vm_cast_no_check (conj (@eq_refl _ false) (@eq_refl _ false)). Qed.

Example types_not_wf : List.map (fun t => wf_lam 0 (lam_of t)) [ty_T_term; ty_A_term] = [false; false].
Proof. vm_cast_no_check (@eq_refl _ [false; false]). Qed.

(** The instruction where the checked run of the abstract machine stops. *)
Fixpoint checked_stop (T : stdpp.gmap.gmap Z Load.entry) (n : nat) (s : state) : option instr :=
  match n with
  | O => None
  | S n =>
      match Load.step_check T (pg_code P1) (pg_globals P1) s with
      | Some (Continue s1) => checked_stop T n s1
      | Some (Halt _) => None
      | None => option_map fst (decode (pg_code P1) (st_pc s))
      end
  end.

Example checked_run_stops :
  checked_stop (Load.code_table (pg_code P1) (pg_globals P1)) fuel st0 = Some (Isubstinstance 6%nat).
Proof. vm_cast_no_check (@eq_refl _ (Some (Isubstinstance 6%nat))). Qed.

(** The opcode where the memory-level machine stops. *)
Fixpoint exec_stop (n : nat) (σ : Model.state) : option Z :=
  match n with
  | O => None
  | S n =>
      match Exec.exec_step (pg_code P1) (accumulate_pos P1) mem1.1 σ with
      | Some σ1 => exec_stop n σ1
      | None => Model.operand (pg_code P1) (Model.st_pc σ)
      end
  end.

Example exec_stops :
  exec_stop fuel mem1.2 = Some (Z.of_nat (Opcodes.opcode_number Opcodes.SUBSTINSTANCE)).
Proof. vm_cast_no_check (@eq_refl _ (Some (Z.of_nat (Opcodes.opcode_number Opcodes.SUBSTINSTANCE)))). Qed.

End Univ.
