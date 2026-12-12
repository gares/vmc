(** * Labels of the compiled code are defined once (M1 slice)

    Every label defined ([Klabel]) in the code segments produced by
    [compile] (Bytegen.v) is defined in exactly one place. The compiler
    allocates fresh labels from a counter ([new_label]) and threads its
    continuation linearly (each continuation occurs once in the code it is
    prepended to, up to [discard_dead_code]), so no label definition is
    duplicated. The whole-program correctness theorem (SimProgram.v) needs
    this to resolve labels by position ([assoc_label]). *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

(** The labels defined in a symbolic code, in order. *)
Fixpoint deflabels (c : bytecodes) : list label :=
  match c with
  | [] => []
  | Klabel l :: c => l :: deflabels c
  | _ :: c => deflabels c
  end.

Section Labels.
Variable env : glob_env.

(** The code [compile_lam] prepends to (the live part of) its continuation,
    and the function codes it pushes, define distinct labels, all allocated
    during the compilation. *)
Lemma compile_lam_labels n r t sz cont st code st' :
  wf_lam n t -> compile_lam env r t sz cont st = (code, st') ->
  exists X fs, code = X ++ discard_dead_code cont /\ cs_funs st' = fs ++ cs_funs st /\
    NoDup (deflabels X ++ concat (map deflabels fs)) /\
    Forall (fun l => cs_lbl st <= l < cs_lbl st') (deflabels X ++ concat (map deflabels fs)).
Proof.
Admitted.

(** The labels defined in the segments of a compiled program are distinct. *)
Theorem compile_labels n lam :
  wf_lam n lam -> NoDup (concat (map deflabels (cp_segments (compile env lam)))).
Proof.
Admitted.

End Labels.
