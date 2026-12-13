(** * L1: lifting, renaming and scoping facts used by the conversion test

    Support for [Conv.v] (the port of [vconv.ml]). The conversion test
    goes under binders by applying closures to fresh free variables, as
    the VM does ([Vm.decompose_vfun2], [Vm.branch_of_switch]). A fresh
    variable is the accumulator of a de Bruijn {e level}
    ([Vmvalues.val_of_rel k]), so values built before going under a binder
    keep their meaning; on the PCUIC side the terms they denote must be
    lifted. This file provides:
    - [liftL], [closedL]: lifting and scoping of lambda code;
      [lot_lift]: the translation commutes with lifting;
    - [ren_val]: renaming of the free-variable atoms of a value; evaluation
      commutes with it ([eval_ren]);
    - [codeok]: the code of every closure and match atom inside a value is
      scoped by its environment; evaluation preserves it ([eval_codeok]);
    - [levels_lt k]: every free-variable atom of a value is a level below
      [k] ([eval_levels]);
    - [denote_lift]: lifting a denotation, by renaming the atoms of the
      value ([Arel] of [Denote.v] is a de Bruijn index);
    - [reindex k]: from levels to indices at depth [k]; [den Σ k v t] is
      the denotation of a value whose atoms are levels ([den_lift]);
    - determinism of evaluation ([eval_det], [apply_det]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst.
From VMC.Lambda Require Import Syntax Translate Eval Denote.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** Lifting and scoping of lambda code *)

Fixpoint liftL (n k : nat) (l : lambda) : lambda :=
  match l with
  | Lrel i => Lrel (if i <? k then i else i + n)
  | Llam ids b => Llam ids (liftL n (k + #|ids|) b)
  | Lapp f args => Lapp (liftL n k f) (map (liftL n k) args)
  | Lint tag => Lint tag
  | Lmakeblock tag args => Lmakeblock tag (map (liftL n k) args)
  | Lcase ci pt sc brs =>
    Lcase ci (liftL n k pt) (liftL n k sc)
      (mk_lam_branches (map (liftL n k) (constant_branches brs))
         (map (fun '(ids, b) => (ids, liftL n (k + #|ids|) b)) (nonconstant_branches brs)))
  | Lsort s => Lsort s
  | Lind ind => Lind ind
  | Lprod d c => Lprod (liftL n k d) (liftL n k c)
  end.

Fixpoint closedL (k : nat) (l : lambda) : bool :=
  match l with
  | Lrel i => i <? k
  | Llam ids b => closedL (k + #|ids|) b
  | Lapp f args => closedL k f && forallb (closedL k) args
  | Lint _ => true
  | Lmakeblock _ args => forallb (closedL k) args
  | Lcase ci pt sc brs =>
    closedL k pt && closedL k sc && forallb (closedL k) (constant_branches brs) &&
    forallb (fun '(ids, b) => closedL (k + #|ids|) b) (nonconstant_branches brs)
  | Lsort _ | Lind _ => true
  | Lprod d c => closedL k d && closedL k c
  end.

Definition closed_brs (k : nat) (brs : lam_branches) : bool :=
  forallb (closedL k) (constant_branches brs) &&
  forallb (fun '(ids, b) => closedL (k + #|ids|) b) (nonconstant_branches brs).

Lemma liftL_closed n k k' l : closedL k l -> k <= k' -> liftL n k' l = l.
Proof. Admitted.

Lemma closedL_liftL1 k l : liftL 1 k l = l -> closedL k l.
Proof. Admitted.

(** The translation commutes with lifting. *)
Lemma lot_lift Σ n k t :
  lambda_of_term Σ (lift n k t) = option_map (liftL n k) (lambda_of_term Σ t).
Proof. Admitted.

Lemma lot_closed Σ k t l : closedn k t -> lambda_of_term Σ t = Some l -> closedL k l.
Proof. Admitted.

(** ** Renaming the free-variable atoms of a value *)

Fixpoint ren_val (f : nat -> nat) (v : value) : value :=
  match v with
  | Vclos ρ n b => Vclos (map (ren_val f) ρ) n b
  | Vint tag => Vint tag
  | Vblock tag vs => Vblock tag (map (ren_val f) vs)
  | Vaccu a vs => Vaccu (ren_atom f a) (map (ren_val f) vs)
  end
with ren_atom (f : nat -> nat) (a : atom) : atom :=
  match a with
  | Arel n => Arel (f n)
  | Aswitch acc ci ρ pt brs => Aswitch (ren_val f acc) ci (map (ren_val f) ρ) pt brs
  | Asort s => Asort s
  | Aind ind => Aind ind
  end.

Lemma eval_ren f ρ l v :
  eval ρ l v -> eval (map (ren_val f) ρ) l (ren_val f v).
Proof. Admitted.

Lemma apply_ren f g vs v :
  apply g vs v -> apply (ren_val f g) (map (ren_val f) vs) (ren_val f v).
Proof. Admitted.

(** ** Scoping of the code inside values *)

Fixpoint codeok (v : value) : bool :=
  match v with
  | Vclos ρ n b => forallb codeok ρ && closedL (n + #|ρ|) b
  | Vint _ => true
  | Vblock _ vs => forallb codeok vs
  | Vaccu a vs => atom_codeok a && forallb codeok vs
  end
with atom_codeok (a : atom) : bool :=
  match a with
  | Aswitch acc _ ρ pt brs =>
    codeok acc && forallb codeok ρ && closedL #|ρ| pt && closed_brs #|ρ| brs
  | Arel _ | Asort _ | Aind _ => true
  end.

Lemma codeok_ren f v : codeok (ren_val f v) = codeok v.
Proof. Admitted.

Lemma eval_codeok ρ l v :
  eval ρ l v -> forallb codeok ρ -> closedL #|ρ| l -> codeok v.
Proof. Admitted.

Lemma apply_codeok g vs v :
  apply g vs v -> codeok g -> forallb codeok vs -> codeok v.
Proof. Admitted.

(** ** Free variables as levels *)

Fixpoint levels_lt (k : nat) (v : value) : bool :=
  match v with
  | Vclos ρ _ _ => forallb (levels_lt k) ρ
  | Vint _ => true
  | Vblock _ vs => forallb (levels_lt k) vs
  | Vaccu a vs => atom_levels_lt k a && forallb (levels_lt k) vs
  end
with atom_levels_lt (k : nat) (a : atom) : bool :=
  match a with
  | Arel l => l <? k
  | Aswitch acc _ ρ _ _ => levels_lt k acc && forallb (levels_lt k) ρ
  | Asort _ | Aind _ => true
  end.

Lemma levels_lt_mono k k' v : k <= k' -> levels_lt k v -> levels_lt k' v.
Proof. Admitted.

Lemma eval_levels k ρ l v :
  eval ρ l v -> forallb (levels_lt k) ρ -> levels_lt k v.
Proof. Admitted.

Lemma apply_levels k g vs v :
  apply g vs v -> levels_lt k g -> forallb (levels_lt k) vs -> levels_lt k v.
Proof. Admitted.

(** ** Determinism of evaluation *)

Lemma eval_det ρ l v v' : eval ρ l v -> eval ρ l v' -> v = v'.
Proof. Admitted.

Lemma apply_det g vs v v' : apply g vs v -> apply g vs v' -> v = v'.
Proof. Admitted.

(** ** Lifting a denotation *)

Lemma denote_lift Σ n w t :
  denote Σ w t -> codeok w -> denote Σ (ren_val (Nat.add n) w) (lift0 n t).
Proof. Admitted.

(** ** Levels and indices *)

(** At depth [k] (that is, under [k] binders), the level [l] is the de
    Bruijn index [k - 1 - l]. *)
Definition reindex (k : nat) (v : value) : value := ren_val (fun l => k - S l) v.

(** [den Σ k v t]: the value [v], whose free-variable atoms are levels,
    denotes [t] at depth [k]. *)
Definition den (Σ : global_env) (k : nat) (v : value) (t : term) : Prop :=
  denote Σ (reindex k v) t.

Lemma reindex_add k n v :
  levels_lt k v -> reindex (k + n) v = ren_val (Nat.add n) (reindex k v).
Proof. Admitted.

Lemma den_lift Σ k n v t :
  den Σ k v t -> codeok v -> levels_lt k v -> den Σ (k + n) v (lift0 n t).
Proof. Admitted.

Lemma eval_reindex k ρ l v :
  eval ρ l v -> eval (map (reindex k) ρ) l (reindex k v).
Proof. exact: eval_ren. Qed.

Lemma apply_reindex k g vs v :
  apply g vs v -> apply (reindex k g) (map (reindex k) vs) (reindex k v).
Proof. exact: apply_ren. Qed.
