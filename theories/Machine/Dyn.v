(** * Dynamic conditions of L2 steps, and runs that meet them

    Some conditions of the C handlers on the state cannot be read off the
    code: they hold in the runs of compiled code because of typing and of
    the frame structure, which only the L1–L2 simulation (Compile/Sim.v)
    knows. [dyn c s] collects them, for the instruction decoded at [pc]
    ([dyn_instr]):
    - PUSHACCMANY copies values: the words [sp[first + 1 - size] ..
      sp[first - 1]] it copies are stack values, not return addresses
      ([StackCheck.pam_ok]);
    - SWITCH never on an atom [Vblock t []];
    - PUSHFIELDS and GETFIELD never on a pointer into a block of mutually
      recursive closures ([Vinfix]);
    - RESTART: [rocq_env] has at most [w + 2] fields, [w] the operand of
      the GRAB or GRABREC after it (Refine/Boundary.v bounds it with
      [prog_small]), or it holds no argument (the closure [mk_fix_body]
      builds for a body, vmvalues.ml:564-568, whose RESTART after GRABREC
      may be followed by the body itself when its arity is 1);
    - MAKESWITCHBLOCK: the atom of the accumulator is a non-empty block
      with a tag below 256, and [accu] is not a [Vinfix]; a forced
      cofixpoint accumulator has no argument or as many as a word of the
      code ([co_args_code]: L1 forces a cofixpoint applied to as many
      arguments as its body has lambdas, the operand of the GRAB of the
      compiled body; Refine/Boundary.v bounds it with [prog_small], the C
      passes [nargs + 1] to [rocq_ensure_stack] as an [int]);
    - PROJ: as MAKESWITCHBLOCK when [accu] is an accumulator ([is_accu]),
      [accu] is not a [Vinfix] (as GETFIELD), its tag is below 256 (the
      C's [Is_accu] reads the header byte, the tag modulo 256), and
      [co_args_code] as MAKESWITCHBLOCK;
    - GRABREC: [rocq_env] points to the function [j] of a block of [n]
      mutually recursive closures, [n] being a word of the code (its info
      word is then [3 (n - j) - 1], which [prog_small] bounds), and its
      recursive argument, when it is there ([rec_pos <= rocq_extra_args];
      the C reads [sp[rec_pos]] only then), is an integer, a non-empty
      block with a tag below 256 or a closure;
    - ACCUMULATE: [rocq_env] is a cell of the store, or an immutable
      accumulator whose atom is not a cofixpoint atom ([accu_env_ok]):
      [alloc_accu] makes the result a cell exactly when the atom is a
      cofixpoint atom, and the C has a single heap block for both, so an
      immutable closure with a cofixpoint atom would have to be a cell
      already (Refine/Sim.v assumes this condition);
    - CHECK<OP>INT63: neither [accu] nor [sp[0]] is a return address
      [Vretaddr] (a stack word that MAKESWITCHBLOCK copied into a block):
      the C tests [Is_long], which holds of a return address, an odd
      word (Repr/ModelInt63.v, [c_ok_i]); the arguments of an operation
      are values of terms, and no L1 value is related to a return
      address (Compile/Sim.v, [vrel_not_retaddr]).

    The atom of MAKESWITCHBLOCK and PROJ is read in the store when the
    accumulator is a cofixpoint accumulator ([sfield]). The cofixpoint
    cases of the two instructions, CLOSURECOFIX and SETFIELD need no
    further condition: what the C handlers read there (field 0 of a
    cofixpoint atom, field 1 of an evaluated one, field 2 of the
    accumulator, the top of the stack) is what the L2 step requires.

    [gstar c gd]: runs of L2 whose every step starts from a state
    satisfying [dyn], with its pending arguments on the stack ([pending]).
    The simulation produces them (Compile/Sim.v declares the coercion
    [gstar_star] to runs). L2 is deterministic: if such a run reaches
    STOP, every state reachable from its start satisfies [dyn]
    ([gstar_halt_dyn]) and [pending] ([gstar_halt_pending]; at every state
    that steps, [gstar_step_pending]). *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes Values Machine StackCheck PrimArray.
Import ListNotations.

Open Scope Z_scope.

(** The recursive argument of GRABREC: an integer, a block with fields
    and a tag below 256, or a closure (an accumulator). *)
Definition rec_arg_ok (v : value) : Prop :=
  (exists n, v = Vint n) \/ (exists t f fs, v = Vblock t (f :: fs) /\ 0 <= t < 256) \/
  (exists cp info fs, v = Vclos cp info fs).

(** The environment of ACCUMULATE: a cell, or a closure whose first
    field is not a cofixpoint atom. *)
Definition accu_env_ok (env : value) : Prop :=
  forall cp info fs, env = Vclos cp info fs -> exists a args, fs = a :: args /\ is_cofix_atom a = false.

(** The arguments of a cofixpoint accumulator that MAKESWITCHBLOCK or
    PROJ forces (its atom is an unevaluated cofixpoint atom): none, or as
    many as a word of the code (the [GRAB] operand of the body, whose
    arity they fill). *)
Definition co_args_code (c : code) (s : state) : Prop :=
  forall atom args, sfield (st_store s) (st_accu s) 2 = Some atom ->
    tag_of atom = Some atom_cofix_tag -> accu_args (st_store s) (st_accu s) = Some args ->
    args = [] \/ exists q, fetch c q = Some (Z.of_nat (length args)).

(** The condition of CHECKCAMLCALL*: the arguments that the C code
    tests with [Is_accu] are integers, closures (the first function of a
    block of fixpoints among them), cells, arrays or blocks with fields
    (of a tag that fits the header byte), the values whose word it reads. *)
Definition ccall_tst (v : value) : Prop :=
  match v with
  | Vint _ | Vclos _ _ _ | Vref _ | Varray _ _ => True
  | Vblock t fs => fs <> [] /\ 0 <= t < 256
  | Vinfix _ _ O => True
  | _ => False
  end.

Definition dyn_instr (c : code) (i : instr) (p : Z) (s : state) : Prop :=
  match i with
  | Ipushaccmany first size =>
      Forall (fun it => exists v, it = SVal v) (skipn (first + 1 - size) (firstn first (st_sp s)))
  | Iswitch _ _ => forall t, st_accu s <> Vblock t []
  | Ipushfields _ | Igetfield _ => forall cps e j, st_accu s <> Vinfix cps e j
  | Irestart => forall cp info fvs, st_env s = Vclos cp info fvs ->
      (length fvs <= 1)%nat \/ exists w, fetch c (p + 1) = Some w /\ Z.of_nat (length fvs) <= w + 2
  | Imakeswitchblock _ _ _ _ =>
      (forall atom, sfield (st_store s) (st_accu s) 2 = Some atom ->
         (forall t, atom <> Vblock t []) /\ (forall cps e j, atom <> Vinfix cps e j) /\
         forall t, tag_of atom = Some t -> 0 <= t < 256) /\
      (forall cps e j, st_accu s <> Vinfix cps e j) /\ co_args_code c s
  | Iproj _ =>
      (is_accu (st_accu s) -> forall atom, sfield (st_store s) (st_accu s) 2 = Some atom ->
         (forall t, atom <> Vblock t []) /\ (forall cps e j, atom <> Vinfix cps e j) /\
         forall t, tag_of atom = Some t -> 0 <= t < 256) /\
      (forall cps e j, st_accu s <> Vinfix cps e j) /\
      (forall t, tag_of (st_accu s) = Some t -> 0 <= t < 256) /\ co_args_code c s
  | Igrabrec rp =>
      (exists cps e j q, st_env s = Vinfix cps e j /\ (j < length cps)%nat /\
         fetch c q = Some (Z.of_nat (length cps))) /\
      (rp <= st_extra s -> forall v, nth_val (st_sp s) rp = Some v -> rec_arg_ok v)%nat
  | Iaccumulate => accu_env_ok (st_env s)
  | Icheckint63 _ _ =>
      (forall cp, st_accu s <> Vretaddr cp) /\ (forall cp sp, st_sp s <> SVal (Vretaddr cp) :: sp)
  (* the [prim_arity op] arguments are not return addresses *)
  | Icheckint63g op _ =>
      (forall cp, st_accu s <> Vretaddr cp) /\
      (forall cp, ~ In (SVal (Vretaddr cp)) (firstn (prim_arity op - 1) (st_sp s)))
  | Icamlcall k _ _ => forall ys sp, pop_vals (camlcall_nargs k - 1) (st_sp s) = Some (ys, sp) ->
      Forall ccall_tst (firstn (camlcall_ntested k) (st_accu s :: ys))
  | _ => True
  end.

Definition dyn (c : code) (s : state) : Prop :=
  forall i p, decode c (st_pc s) = Some (i, p) -> dyn_instr c i p s.

Definition ccall_dyn (c : code) (s : state) : Prop :=
  forall k lbl n p ys sp, decode c (st_pc s) = Some (Icamlcall k lbl n, p) ->
    pop_vals (camlcall_nargs k - 1) (st_sp s) = Some (ys, sp) ->
    Forall ccall_tst (firstn (camlcall_ntested k) (st_accu s :: ys)).

Lemma dyn_ccall c s : dyn c s -> ccall_dyn c s.
Proof. move=> H k lbl n p ys sp Hd. exact: (H _ _ Hd). Qed.

(** The instructions without dynamic conditions. *)
Definition danger (i : instr) : bool :=
  match i with
  | Ipushaccmany _ _ | Iswitch _ _ | Ipushfields _ | Igetfield _ | Irestart
  | Imakeswitchblock _ _ _ _ | Iproj _ | Igrabrec _ | Iaccumulate | Icheckint63 _ _ | Icheckint63g _ _
  | Icamlcall _ _ _ => true
  | _ => false
  end.

Lemma dyn_safe c s i p : decode c (st_pc s) = Some (i, p) -> danger i = false -> dyn c s.
Proof. move=> Hd Hi i' p'. rw Hd => -[<- _]. by case: i Hd Hi. Qed.

Lemma dyn_at c s i p : decode c (st_pc s) = Some (i, p) -> dyn_instr c i p s -> dyn c s.
Proof. move=> Hd H i' p'. by rw Hd => -[<- <-]. Qed.

Lemma dyn_pam c s : dyn c s -> pam_ok c s.
Proof. move=> H first size p Hd. exact: (H _ _ Hd). Qed.

(** The operands that bound the conditions of RESTART and GRABREC. *)
Lemma fetch_count_fetch c q n : fetch_count c q = Some n -> fetch c q = Some (Z.of_nat n).
Proof.
rw /fetch_count. case: fetch => [w|] //=. case: Z.ltb_spec => // ? [<-]. by rw Z2Nat.id.
Qed.

Lemma fetch_labels_length c org k n ls : fetch_labels c org k n = Some ls -> length ls = n.
Proof.
elim: n k ls => [|n IH] k ls /=; first by case=> <-.
case: fetch => // ?. case E: fetch_labels => [ls'|] // [<-] /=. by rw (IH _ _ E).
Qed.

(** ** Pending arguments

    The pending arguments of a state ([rocq_extra_args]) are words of its
    stack, up to [off] of them: [off] is the number of arguments that the run
    is started with and that are not on its stack, 0 for a run that the
    interpreter makes. The simulation is proved for any [off], because the
    correctness theorems of the compiler do not assume anything of the
    initial [rocq_extra_args]. *)
Definition pending (off : nat) (s : state) : Prop :=
  (st_extra s <= length (st_sp s) + off)%nat.

(** What every state of a run of the simulation meets. *)
Definition gdyn (off : nat) (c : code) (s : state) : Prop := dyn c s /\ pending off s.

Lemma gdyn_safe off c s i p :
  decode c (st_pc s) = Some (i, p) -> danger i = false -> pending off s -> gdyn off c s.
Proof. move=> Hd Hi Hp. split; [exact: dyn_safe Hd Hi | exact: Hp]. Qed.

Lemma gdyn_at off c s i p :
  decode c (st_pc s) = Some (i, p) -> dyn_instr c i p s -> pending off s -> gdyn off c s.
Proof. move=> Hd H Hp. split; [exact: dyn_at Hd H | exact: Hp]. Qed.

(** ** Runs whose steps meet [gdyn] *)

Section gstar.
Context {off : nat} (c : code) (gd : list value).

Inductive gstar : state -> state -> Prop :=
| gstar_refl s : gstar s s
| gstar_step s1 s2 s3 : step_rel c gd s1 (Continue s2) -> gdyn off c s1 -> gstar s2 s3 -> gstar s1 s3.

Lemma gstar_trans s1 s2 s3 : gstar s1 s2 -> gstar s2 s3 -> gstar s1 s3.
Proof. elim=> // > H Hd _ IH H3. apply: gstar_step H Hd (IH H3). Qed.

Lemma gstar_one s s' : step_rel c gd s (Continue s') -> gdyn off c s -> gstar s s'.
Proof. move=> H Hd. exact: gstar_step H Hd (gstar_refl _). Qed.

Lemma gstar_inv s s' :
  gstar s s' ->
  s = s' \/ exists s1, step_rel c gd s (Continue s1) /\ gdyn off c s /\ gstar s1 s'.
Proof. by case=> [s0|s0 s1 s2 H1 Hd H2]; [left|right; exists s1]. Qed.
End gstar.

Lemma gstar_star {off} c gd s s' : gstar (off:=off) c gd s s' -> star c gd s s'.
Proof. elim=> [s0|> H _ _ IH]; [exact: star_refl | exact: star_step H IH]. Qed.

(** The state of a STOP meets [dyn]. *)
Lemma dyn_halt c gd s : step_rel c gd s (Halt s) -> dyn c s.
Proof. move=> H. inversion H; subst. eapply dyn_safe; [eassumption|reflexivity]. Qed.

(** If a run of the simulation reaches STOP, every state reachable from
    its start meets [dyn]. *)
Lemma gstar_halt_dyn {off} c gd s0 sf :
  gstar (off:=off) c gd s0 sf -> step_rel c gd sf (Halt sf) -> forall s, star c gd s0 s -> dyn c s.
Proof.
move=> H Hh. elim: H Hh => {s0 sf} [s0|s1 s2 s3 Hst Hd _ IH] Hh s Hs.
- case: Hs Hh => [s1|s1 s2 s3 Hst _] Hh; first exact: dyn_halt Hh.
  by have := step_rel_det _ _ _ _ _ Hst Hh.
- case: Hs Hst Hd => [s4|s4 s5 s6 Hst' H56] Hst Hd; first exact: Hd.1.
  have [E] := step_rel_det _ _ _ _ _ Hst Hst'. subst s5.
  exact: IH Hh _ H56.
Qed.

(** If, moreover, its pending arguments are on the stack at STOP, they are
    on the stack in every state reachable from its start. *)
Lemma gstar_halt_pending {off} c gd s0 sf :
  gstar (off:=off) c gd s0 sf -> step_rel c gd sf (Halt sf) -> pending off sf ->
  forall s, star c gd s0 s -> pending off s.
Proof.
move=> H Hh Hp. elim: H Hh Hp => {s0 sf} [s0|s1 s2 s3 Hst Hd _ IH] Hh Hp s Hs.
- case: Hs Hh Hp => [s1|s1 s2 s3 Hst _] Hh Hp; first done.
  by have := step_rel_det _ _ _ _ _ Hst Hh.
- case: Hs Hst Hd => [s4|s4 s5 s6 Hst' H56] Hst Hd; first exact: Hd.2.
  have [E] := step_rel_det _ _ _ _ _ Hst Hst'. subst s5.
  exact: IH Hh Hp _ H56.
Qed.

(** With no hypothesis at STOP, they are on the stack in every reachable
    state that steps. *)
Lemma gstar_step_pending {off} c gd s0 sf :
  gstar (off:=off) c gd s0 sf -> step_rel c gd sf (Halt sf) ->
  forall s s', star c gd s0 s -> step_rel c gd s (Continue s') -> pending off s.
Proof.
move=> H Hh. elim: H Hh => {s0 sf} [s0|s1 s2 s3 Hst Hd _ IH] Hh s s' Hs Hss'.
- case: Hs Hh Hss' => [s1|s1 s2 s3 Hst _] Hh Hss'.
  + by have := step_rel_det _ _ _ _ _ Hss' Hh.
  + by have := step_rel_det _ _ _ _ _ Hst Hh.
- case: Hs Hst Hd Hss' => [s4|s4 s5 s6 Hst' H56] Hst Hd Hss'; first exact: Hd.2.
  have [E] := step_rel_det _ _ _ _ _ Hst Hst'. subst s5.
  exact: IH Hh _ _ H56 Hss'.
Qed.
