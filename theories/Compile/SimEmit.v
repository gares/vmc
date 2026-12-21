(** * Emission layer of the compiler-correctness proof

    The peephole optimiser [emit] (Emit.v) fuses consecutive symbolic
    instructions into one machine instruction (e.g. [Kpush; Kacc n] is
    PUSHACC n), possibly across the code of two subterms. The simulation
    proof (Sim.v) therefore reasons on symbolic code:

    - [placed q its]: the emitted items [its] occupy the code [c] from word
      [q], labels being resolved by [lpos] and relocation slots by the
      global data [gd];
    - [step1 l]: one iteration of [emit], i.e. one fused window and the
      code that follows it; [emit_code_step] unfolds [emit_code] by one
      window (fuel independence);
    - [sexec]: the effect on the registers of straight-line symbolic
      instructions ([Kpush], [Kacc], [Kenvacc], [Koffsetclosure], [Kconst],
      [Kgetglobal], [Kpop]; [Kpush; Koffsetclosure n] is PUSHOFFSETCLOSURE n,
      [Kpush; Kgetglobal kn] is PUSHGETGLOBAL);
    - [matchk k s R]: the machine state [s] sits at the start of a window
      whose symbolic code is [pre ++ k], with [pre] a proper prefix of that
      window; running [pre] symbolically from [s] gives the registers [R]
      (up to [accu] when [k] overwrites it). Any window of [Kpush; Kacc n]
      pairs runs as one PUSHACCMANY (with the upstream fix of its copy
      loop, rocq-prover/rocq PR #22931), so the pushes of [pre] are not
      bounded.

    Lemmas: [advance] (one straight-line symbolic instruction),
    [matchk_ctrl] (a control instruction is a window of its own),
    [matchk_label] and [placed_label] (labels), and the decoding lemmas of
    the control instructions ([decode_instr], [decode_switch],
    [decode_closurerec], ...). *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Machine Require Import Opcodes Values Machine Dyn.
From VMC.Machine Require StackCheck.
From VMC.Spec Require Import PrimOps.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

(** ** Placement of emitted items *)

Section Placed.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z).

Fixpoint placed (q : Z) (its : list item) : Prop :=
  match its with
  | [] => True
  | Word w :: its => fetch c q = Some w /\ placed (q + 1) its
  | Lref l back :: its => fetch c q = Some (lpos l - (q - back))%Z /\ placed (q + 1) its
  | Ldef l :: its => lpos l = q /\ placed q its
  | Slot r :: its =>
      (exists id : nat, fetch c q = Some (Z.of_nat id) /\
                        nth_error gd id = Some (value_of_reloc ge r)) /\
      placed (q + 1) its
  end.

Fixpoint isize (its : list item) : Z :=
  match its with
  | [] => 0
  | it :: its => item_size it + isize its
  end.

Lemma isize_app a b : isize (a ++ b) = (isize a + isize b)%Z.
Proof. elim: a => [|it a IH] /=; lia. Qed.

Lemma placed_app q a b :
  placed q (a ++ b) <-> placed q a /\ placed (q + isize a) b.
Proof.
elim: a q => [|it a IH] q; cbn [placed isize app].
  by rw Z.add_0_r; tauto.
have E1 : (q + (1 + isize a) = q + 1 + isize a)%Z by lia.
have E0 : (q + (0 + isize a) = q + isize a)%Z by lia.
case: it => [w|l bk|l|r]; cbn [item_size]; rw ?E1 ?E0.
all: split => [[H1 /IH [H2 H3]]|[[H1 H2] H3]] //.
all: by split => //; apply/IH.
Qed.

End Placed.

(** ** One window of [emit] *)

(** The body of [emit], one iteration: the items of the first window and
    the code [emit] continues with. *)
Definition step1 (insns : bytecodes) : list item * bytecodes :=
  match insns with
  | [] => ([], [])
  | Kpush :: Kacc n :: c =>
      let '(nb, c') := push_acc_chain n c 1 in
      if (3 <=? nb) || ((2 <=? nb) && (7 <? n)) then
        ([Word (op PUSHACCMANY); Zn n; Zn nb], c')
      else
        ((if n =? 0 then [Word (op PUSH)]
          else if n <? 8 then [Word (op PUSHACC1 + Z.of_nat n - 1)]
          else [Word (op PUSHACC); Zn n]), c)
  | Kpush :: Kenvacc n :: c =>
      let '(nb, c') := push_envacc_chain n c 1 in
      if (3 <=? nb) || ((2 <=? nb) && (3 <? n)) then
        ([Word (op PUSHENVACCMANY); Zn (n + 1 - nb); Zn nb], c')
      else
        ((if n <=? 3 then [Word (op PUSHENVACC0 + Z.of_nat n)]
          else [Word (op PUSHENVACC); Zn n]), c)
  | Kpush :: Koffsetclosure ofs :: c =>
      ((if ofs <=? 1 then [Word (op PUSHOFFSETCLOSURE0 + Z.of_nat ofs)]
        else [Word (op PUSHOFFSETCLOSURE); Zn ofs]), c)
  | Kpush :: Kgetglobal kn :: c =>
      ([Word (op PUSHGETGLOBAL); Slot (Reloc_getglobal kn)], c)
  | Kpush :: Kconst cst :: c =>
      ((match cst with
        | Const_b0 i =>
            if is_immed i then
              if (i <=? 3)%nat then [Word (op PUSHCONST0 + Z.of_nat i)]
              else [Word (op PUSHCONSTINT); Zn i]
            else [Word (op PUSHGETGLOBAL); Slot (Reloc_const (Const_b0 i))]
        | _ => [Word (op PUSHGETGLOBAL); Slot (Reloc_const cst)]
        end), c)
  | Kpushfields 1 :: c =>
      if is_accu_dead c then ([Word (op GETFIELD0)], Kpush :: c)
      else (emit_instr (Kpushfields 1), c)
  | Kpop n :: Kjump :: c => ([Word (op RETURN); Zn n], c)
  | i :: c => (emit_instr i, c)
  end.

Lemma emit_nil f : emit f [] = [].
Proof. by case: f. Qed.

Lemma emit_S f l : emit (S f) l = (step1 l).1 ++ emit f (step1 l).2.
Proof.
case: l => [|i l] /=; first by rw emit_nil.
case: i => //.
- case: l => [|i l] //; case: i => // [n|n].
  + by case: push_acc_chain => nb c'; case: (_ || _).
  + by case: push_envacc_chain => nb c'; case: (_ || _).
- by move=> n; case: l => [|[]] //.
- by case=> [|[|n]] //=; case: is_accu_dead.
Qed.

(** The fuel [emit] needs. *)
Definition need (l : bytecodes) : nat :=
  match l with
  | Kpush :: _ => 2 * #|l|
  | _ => S (2 * #|l|)
  end.

Lemma list_len_ind {A} (P : list A -> Prop) :
  (forall l, (forall l', #|l'| < #|l| -> P l') -> P l) -> forall l, P l.
Proof.
move=> H l; have [n Hn] : exists n, #|l| < n by exists (S #|l|).
elim: n l Hn => [|n IH] l Hl; first lia.
by apply: H => l' Hl'; apply: IH; lia.
Qed.

Lemma push_acc_chain_suffix n c nb :
  let '(nb', c') := push_acc_chain n c nb in
  nb <= nb' /\ c = concat (repeat [Kpush; Kacc n] (nb' - nb)) ++ c'.
Proof.
move: nb; elim/(@list_len_ind instruction): c => c IH nb.
destruct c as [|i c]; simpl; first by rw Nat.sub_diag.
destruct i; simpl; try by rw Nat.sub_diag.
destruct c as [|i c]; simpl; first by rw Nat.sub_diag.
destruct i; simpl; try by rw Nat.sub_diag.
case: Nat.eqb_spec => [E|] //=; last by rw Nat.sub_diag.
subst.
have := IH c ltac:(simpl; lia) (S nb).
case: (push_acc_chain n c (S nb)) => nb' c' /= [Hle ->]; split; first lia.
by have -> : nb' - nb = S (nb' - S nb) by lia.
Qed.

Lemma push_envacc_chain_suffix n c nb :
  let '(nb', c') := push_envacc_chain n c nb in
  nb <= nb' /\ nb' <= Nat.max nb (S n) /\
  c = concat (map (fun i => [Kpush; Kenvacc (n - i)]) (seq nb (nb' - nb))) ++ c'.
Proof.
move: nb; elim/(@list_len_ind instruction): c => c IH nb.
destruct c as [|i c]; simpl; first by rw Nat.sub_diag /=; split; [lia|split; [lia|]].
destruct i; simpl; try by rw Nat.sub_diag /=; split; [lia|split; [lia|]].
destruct c as [|i c]; simpl; first by rw Nat.sub_diag /=; split; [lia|split; [lia|]].
destruct i; simpl; try by rw Nat.sub_diag /=; split; [lia|split; [lia|]].
case Hb: (_ && _) => /=; last by rw Nat.sub_diag /=; split; [lia|split; [lia|]].
move: Hb => /andP [/Nat.leb_le Hnb /Nat.eqb_eq ->].
have := IH c ltac:(simpl; lia) (S nb).
case: (push_envacc_chain n c (S nb)) => nb' c' /= [Hle [Hmax ->]]; split; first lia.
split; first lia.
by have -> : nb' - nb = S (nb' - S nb) by lia.
Qed.

Lemma length_concat_app {A} (l : list (list A)) c : #|c| <= #|concat l ++ c|.
Proof. rw length_app; lia. Qed.

(** The code after a window is a suffix of the code (except for the
    [Kpushfields 1] rule, which continues on [Kpush :: c]). *)
Local Ltac one W := right; right; refine (ex_intro _ W _); split; [reflexivity|discriminate].

Lemma step1_cases l :
  (exists c, l = Kpushfields 1 :: c /\ is_accu_dead c /\
             step1 l = ([Word (op GETFIELD0)], Kpush :: c)) \/
  (l = [] /\ step1 l = ([], [])) \/
  (exists W, l = W ++ (step1 l).2 /\ W <> []).
Proof.
destruct l as [|i l]; [by right; left|].
destruct i; simpl; try one uconstr:([_]).
- destruct l as [|i l]; simpl; try one uconstr:([Kpush]).
  destruct i; simpl; try one uconstr:([Kpush]).
  + have := push_acc_chain_suffix n l 1.
    destruct (push_acc_chain n l 1) as [nb c']; move=> [_ E].
    destruct (_ || _); simpl.
    * right; right; by exists (Kpush :: Kacc n :: concat (repeat [Kpush; Kacc n] (nb - 1))); rw {1}E.
    * one uconstr:([Kpush; Kacc n]).
  + have := push_envacc_chain_suffix n l 1.
    destruct (push_envacc_chain n l 1) as [nb c']; move=> [_ [_ E]].
    destruct (_ || _); simpl.
    * right; right; by exists (Kpush :: Kenvacc n :: concat (map (fun i => [Kpush; Kenvacc (n - i)])
                                                   (seq 1 (nb - 1)))); rw {1}E.
    * one uconstr:([Kpush; Kenvacc n]).
  + one uconstr:([Kpush; Koffsetclosure n]).
  + one uconstr:([Kpush; Kconst c]).
  + one uconstr:([Kpush; Kgetglobal _]).
- destruct l as [|i l]; simpl; try one uconstr:([Kpop n]).
  destruct i; simpl; try one uconstr:([Kpop n]).
  one uconstr:([Kpop n; Kjump]).
- destruct n as [|[|n]]; simpl; try one uconstr:([Kpushfields _]).
  case Hd: (is_accu_dead l); [by left; exists l; rw Hd|one uconstr:([Kpushfields 1])].
Qed.

Lemma need_le l : need l <= 2 * #|l| + 1.
Proof. by rw /need; case: l => [|[]] *; lia. Qed.

Lemma need_ge l : 2 * #|l| <= need l.
Proof. by rw /need; case: l => [|[]] *; lia. Qed.

Lemma need_step1 l : l <> [] -> need (step1 l).2 < need l.
Proof.
case: (step1_cases l) => [[c [-> [Hd ->]]]|[[-> _] //|[W [E HW]]]] _.
- by rw /need /=; case: c Hd => [|[] c] //=; lia.
- have : #|(step1 l).2| < #|l| by rw {2}E length_app; destruct W; [done|simpl; lia].
  have := need_le (step1 l).2; have := need_ge l; lia.
Qed.

Lemma emit_fuel l f1 f2 : need l <= f1 -> need l <= f2 -> emit f1 l = emit f2 l.
Proof.
elim: f1 l f2 => [|f1 IH] l [|f2] H1 H2.
- done.
- by move: H1; rw /need; case: l {H2} => [|[]] ? /=; lia.
- by move: H2; rw /need; case: l {H1} => [|[]] ? /=; lia.
- rw !emit_S; destruct l as [|i l]; first by rw /= !emit_nil.
  have Hn := need_step1 (i :: l) ltac:(discriminate).
  by rw (IH _ f2) //; lia.
Qed.



Lemma emit_code_step l :
  emit_code l = (step1 l).1 ++ emit_code (step1 l).2.
Proof.
destruct l as [|i l]; first done.
have Hn := need_step1 (i :: l) ltac:(discriminate).
rw /emit_code.
have -> : 2 * #|i :: l| + 1 = S (2 * #|i :: l|) by simpl; lia.
rw emit_S; congr (_ ++ _).
apply: emit_fuel; last exact: need_le.
have := need_le (i :: l); lia.
Qed.

(** ** Registers and symbolic execution *)

(** The state without its [pc]: the registers and the store. *)
Record regs := mkRegs {
  r_sp : stack; r_accu : value; r_env : value; r_extra : nat; r_store : store }.

Definition regs_of (s : state) : regs :=
  mkRegs (st_sp s) (st_accu s) (st_env s) (st_extra s) (st_store s).
Definition at_pc (pc : codeptr) (R : regs) : state :=
  mkState pc (r_sp R) (r_accu R) (r_env R) (r_extra R) (r_store R).
Definition set_accu (R : regs) (v : value) : regs :=
  mkRegs (r_sp R) v (r_env R) (r_extra R) (r_store R).
Definition set_sp (R : regs) (sp : stack) : regs :=
  mkRegs sp (r_accu R) (r_env R) (r_extra R) (r_store R).
Definition set_store (R : regs) (σ : store) : regs :=
  mkRegs (r_sp R) (r_accu R) (r_env R) (r_extra R) σ.

(** The pending arguments of a state at these registers are on the stack,
    up to [off] of them ([Dyn.pending]). *)
Definition rpend (off : nat) (R : regs) : Prop := r_extra R <= #|r_sp R| + off.

Lemma regs_of_at_pc pc R : regs_of (at_pc pc R) = R.
Proof. by case: R. Qed.

Lemma at_pc_regs_of s : at_pc (st_pc s) (regs_of s) = s.
Proof. by case: s. Qed.

(** One straight-line symbolic instruction. A constant in the global data
    (a sort or an inductive type) is the value [value_of_const ge] gives
    it. *)
Definition sexec1 (ge : glob_env) (i : instruction) (R : regs) : option regs :=
  match i with
  | Kpush => Some (set_sp R (SVal (r_accu R) :: r_sp R))
  | Kacc n => option_map (set_accu R) (nth_val (r_sp R) n)
  | Kenvacc n => option_map (set_accu R) (field (r_env R) (2 + n))
  | Koffsetclosure n => option_map (set_accu R) (offset_closure (r_env R) (closure_ofs n))
  | Kconst (Const_b0 k) => if is_immed k then Some (set_accu R (Vint (int_of_nat k))) else None
  | Kconst cst => Some (set_accu R (value_of_const ge cst))
  | Kgetglobal kn => Some (set_accu R (ge_const_val ge kn))
  | Kpop n => option_map (set_sp R) (drop n (r_sp R))
  | _ => None
  end.

Fixpoint sexec (ge : glob_env) (l : bytecodes) (R : regs) : option regs :=
  match l with
  | [] => Some R
  | i :: l => match sexec1 ge i R with Some R' => sexec ge l R' | None => None end
  end.

Lemma sexec_app ge l1 l2 R :
  sexec ge (l1 ++ l2) R = match sexec ge l1 R with Some R' => sexec ge l2 R' | None => None end.
Proof. elim: l1 R => [|i l1 IH] R //=; by case: sexec1. Qed.

(** Straight-line instructions leave the store unchanged. *)
Lemma sexec1_store ge i R R' : sexec1 ge i R = Some R' -> r_store R' = r_store R.
Proof.
case: i => //=; try by move=> >; case: (X in option_map _ X) => //= ? [<-].
- by move=> [<-].
- by move=> [k|?|?|?|?] //=; first (case: is_immed => //); move=> [<-].
- by move=> kn [<-].
Qed.

Lemma sexec_store ge l R R' : sexec ge l R = Some R' -> r_store R' = r_store R.
Proof.
elim: l R => [|i l IH] R /=; first by move=> [<-].
by case E: sexec1 => [R1|] // /IH ->; exact: sexec1_store E.
Qed.

Definition straight (i : instruction) : bool :=
  match i with
  | Kpush | Kacc _ | Kenvacc _ | Koffsetclosure _ | Kconst _ | Kgetglobal _ | Kpop _ => true
  | _ => false
  end.

(** The straight-line instructions that pop nothing. *)
Definition grows (i : instruction) : bool :=
  if i is Kpop _ then false else straight i.

Lemma grows_straight i : grows i -> straight i.
Proof. by case: i. Qed.

Lemma sexec1_grows ge i R R' off :
  grows i -> sexec1 ge i R = Some R' -> rpend off R -> rpend off R'.
Proof.
case: i => //=; try by move=> *; match goal with H : option_map _ ?o = Some _ |- _ => move: H; case: o => //= ? [<-] end.
- by move=> _ [<-]; rw /rpend /=; lia.
- by case=> [n|?|?|?|?] _ /=; first case: is_immed => //; case=> <-.
- by move=> ? _ [<-].
Qed.

(** Equality of registers, up to [accu] when it is dead. *)
Definition regs_eq (dead : bool) (R0 R : regs) : Prop :=
  r_sp R0 = r_sp R /\ r_env R0 = r_env R /\ r_extra R0 = r_extra R /\
  (dead \/ r_accu R0 = r_accu R) /\ r_store R0 = r_store R.

Lemma regs_eq_refl b R : regs_eq b R R.
Proof. by do 4 (split => //); right. Qed.

(** ** Opcodes *)

Lemma opcode_of_word_op o : opcode_of_word (op o) = Some o.
Proof.
rw /opcode_of_word /op.
have -> : (Z.of_nat (opcode_number o) <? 0)%Z = false by apply/Z.ltb_ge; lia.
by rw Nat2Z.id opcode_of_number_number.
Qed.

(** A word that decodes as an opcode is that opcode's number. *)
Lemma opcode_of_word_inv w o : opcode_of_word w = Some o -> w = op o.
Proof.
rw /opcode_of_word /op; case: Z.ltb_spec => // Hw H.
have E : forallb (fun k => match opcode_of_number k with
                           | Some o => Nat.eqb (opcode_number o) k | None => true end)
           (seq 0 opcode_count) = true by vm_compute.
have Hlt : (Z.to_nat w < opcode_count)%nat.
  by rw -all_opcodes_length; apply/nth_error_Some; move: H; rw /opcode_of_number => ->.
move/forallb_forall: E => /(_ (Z.to_nat w)); rw in_seq H => /(_ ltac:(lia)) /Nat.eqb_eq ->.
lia.
Qed.

Lemma opcode_of_word_nat k : opcode_of_word (Z.of_nat k) = opcode_of_number k.
Proof.
rw /opcode_of_word.
have -> : (Z.of_nat k <? 0)%Z = false by apply/Z.ltb_ge; lia.
by rw Nat2Z.id.
Qed.

Lemma opcode_of_word_add o k :
  opcode_of_word (op o + Z.of_nat k) = opcode_of_number (opcode_number o + k).
Proof. by rw /op -Nat2Z.inj_add opcode_of_word_nat. Qed.

Lemma opcode_of_word_addS o k :
  opcode_of_word (op o + Z.of_nat (S k) - 1) = opcode_of_number (opcode_number o + k).
Proof.
have -> : (op o + Z.of_nat (S k) - 1 = op o + Z.of_nat k)%Z by lia.
exact: opcode_of_word_add.
Qed.

Lemma op_add o k o' : opcode_number o' = opcode_number o + k ->
  (op o + Z.of_nat k)%Z = op o'.
Proof. by rw /op => ->; lia. Qed.

(** ** Decoding of emitted instructions *)

(** A step of an instruction without dynamic condition, at a state whose
    decoded instruction is in the context. *)
Local Ltac gdyn_safe_tac := eapply gdyn_safe; [eassumption|reflexivity|unfold pending, rpend in *; simpl in *; lia].

Section Decode.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z).
#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation sexec1 := (sexec1 ge).
#[local] Abbreviation sexec := (sexec ge).

Lemma fetch_count_nat q n : fetch c q = Some (Z.of_nat n) -> fetch_count c q = Some n.
Proof.
rw /fetch_count => ->.
have -> : (Z.of_nat n <? 0)%Z = false by apply/Z.ltb_ge; lia.
by rw Nat2Z.id.
Qed.

Lemma fetch_pos q w : fetch c q = Some w -> (0 <= q)%Z.
Proof. by rw /fetch; case: Z.ltb_spec. Qed.

(** The instruction a symbolic instruction decodes to. *)
Definition dinstr (i : instruction) : option instr :=
  match i with
  | Kacc n => Some (Iacc n)
  | Kenvacc n => Some (Ienvacc n)
  | Kpush => Some Ipush
  | Kpop n => Some (Ipop n)
  | Kpush_retaddr l => Some (Ipush_retaddr (lpos l))
  | Kshort_apply n => Some (Iapply_short n)
  | Kapply n => Some (Iapply n)
  | Kappterm n sz => Some (Iappterm n sz)
  | Kreturn n => Some (Ireturn n)
  | Kjump => Some (Ireturn 0)
  | Krestart => Some Irestart
  | Kgrab n => Some (grab_instr n)
  | Koffsetclosure n => Some (Ioffsetclosure n)
  | Kclosure l n => Some (Iclosure n (lpos l))
  | Kgrabrec n => Some (Igrabrec n)
  | Kconst (Const_b0 k) => Some (Iconst (Z.of_nat k))
  | Kconst _ => None
  | Kgetglobal _ => None
  | Kprim _ _ => None
  | Kmakeblock n t => Some (Imakeblock n (Z.of_nat t))
  | Kpushfields n => Some (Ipushfields n)
  | Kfield n => Some (Igetfield n)
  | Ksetfield n => Some (Isetfield n)
  | Kensurestackcapacity n => Some (Iensurestackcapacity (Z.of_nat n))
  | Kproj n => Some (Iproj n)
  | Kstop => Some Istop
  | Kswitch _ _ | Kmakeswitchblock _ _ _ _ | Kclosurerec _ _ _ _
  | Kclosurecofix _ _ _ _ | Klabel _ => None
  end.

(** The operand conditions the emitter assumes ([assert]s of
    vmemitcodes.ml, immediate constants). *)
Definition instr_ok (i : instruction) : bool :=
  match i with
  | Kshort_apply n => (1 <=? n) && (n <=? 4)
  | Kappterm n _ => 1 <=? n
  | Kconst (Const_b0 k) => is_immed k
  | _ => true
  end.

Local Arguments fetch : simpl never.
Local Arguments fetch_count : simpl never.

Local Ltac dec :=
  repeat match goal with
  | H : placed _ (_ :: _) |- _ => cbn [SimEmit.placed Zn] in H
  | H : _ /\ _ |- _ => case: H => ? ?
  | H : True |- _ => clear H
  end;
  rw /decode;
  repeat (first
    [ match goal with
      | H : fetch c ?p = Some (Z.of_nat _) |- context [fetch_count c ?p] =>
          rw (fetch_count_nat _ _ H)
      end
    | match goal with
      | H : fetch c ?p = Some _ |- context [fetch_count c ?p] =>
          rw /fetch_count H /=
      end
    | match goal with
      | H : fetch c ?p = Some _ |- context [fetch c ?p] => rw H
      end
    | rw opcode_of_word_op
    | rw opcode_of_word_addS
    | rw opcode_of_word_add
    | rw opcode_of_word_nat
    | progress (rw -?Z.add_assoc; cbn -[Z.add Z.sub]) ]).

Local Ltac fin := dec; f_equal; f_equal; try f_equal; lia.

Local Ltac norm_hyps :=
  repeat match goal with
  | H : fetch c _ = _ |- _ => move: H
  end;
  rw -?Z.add_assoc /=; intros.

Lemma decode_instr i d q rest :
  dinstr i = Some d -> instr_ok i -> placed q (emit_instr i ++ rest) ->
  decode c (Cpos q) = Some (d, (q + isize (emit_instr i))%Z) /\
  placed (q + isize (emit_instr i))%Z rest.
Proof.
move=> Hd Hok /placed_app [Hi Hr]; split => //.
case: i Hd Hok Hi {Hr}; cbn [emit_instr dinstr instr_ok].
all: try (move=> *; discriminate).
- (* Kacc *) move=> n [<-] _; case: (Nat.ltb_spec n 8) => Hn Hi; last by fin.
  by do 8 (case: n Hn Hi => [|n] Hn Hi; first by fin); lia.
- (* Kenvacc *) move=> n [<-] _; case: (Nat.leb_spec n 3) => Hn Hi; last by fin.
  by do 4 (case: n Hn Hi => [|n] Hn Hi; first by fin); lia.
- (* Kpush *) by move=> [<-] _ Hi; fin.
- (* Kpop *) by move=> n [<-] _ Hi; fin.
- (* Kpush_retaddr *) by move=> l [<-] _ Hi; fin.
- (* Kshort_apply *) move=> n [<-] /andP [/Nat.leb_le H1 /Nat.leb_le H2] Hi.
  case: n H1 H2 Hi => [|n] H1 H2 Hi; first lia.
  by do 4 (case: n H1 H2 Hi => [|n] H1 H2 Hi; first by fin); lia.
- (* Kapply *) by move=> n [<-] _ Hi; fin.
- (* Kappterm *) move=> n sz [<-] /Nat.leb_le H1.
  case: (Nat.ltb_spec n 4) => Hn Hi; last by fin.
  case: n H1 Hn Hi => [|n] H1 Hn Hi; first lia.
  by do 3 (case: n H1 Hn Hi => [|n] H1 Hn Hi; first by fin); lia.
- (* Kreturn *) by move=> n [<-] _ Hi; fin.
- (* Kjump *) by move=> [<-] _ Hi; fin.
- (* Krestart *) by move=> [<-] _ Hi; fin.
- (* Kgrab *) by move=> n [<-] _ Hi; fin.
- (* Koffsetclosure *) move=> n [<-] _; case: (Nat.leb_spec n 1) => Hn Hi; last by fin.
  by do 2 (case: n Hn Hi => [|n] Hn Hi; first by fin); lia.
- (* Kclosure *) by move=> l n [<-] _ Hi; fin.
- (* Kgrabrec *) by move=> n [<-] _ Hi; fin.
- (* Kconst *) case=> // k [<-] Hk; rw Hk => Hi.
  case: (Nat.leb_spec k 3) Hi => Hk3 Hi; last by fin.
  by do 4 (case: k Hk Hk3 Hi => [|k] Hk Hk3 Hi; first by fin); lia.
- (* Kmakeblock *) move=> n t [<-] _.
  case Hn: (_ && _) => Hi; last by fin.
  move: Hn => /andP [/Nat.ltb_lt H1 /Nat.ltb_lt H2].
  case: n H1 H2 Hi => [|n] H1 H2 Hi; first lia.
  by do 3 (case: n H1 H2 Hi => [|n] H1 H2 Hi; first by fin); lia.
- (* Kpushfields *) by move=> n [<-] _ Hi; fin.
- (* Kfield *) move=> n [<-] _; case: (Nat.leb_spec n 1) => Hn Hi; last by fin.
  by do 2 (case: n Hn Hi => [|n] Hn Hi; first by fin); lia.
- (* Ksetfield *) by move=> n [<-] _ Hi; fin.
- (* Kstop *) by move=> [<-] _ Hi; fin.
- (* Kensurestackcapacity *) by move=> n [<-] _ Hi; fin.
- (* Kproj *) by move=> n [<-] _ Hi; fin.
Qed.

Lemma placed_table tbl first k q :
  placed q (mapi_rec (fun i l => Lref l (Z.of_nat (first + i))) tbl k) ->
  forall i l, nth_error tbl i = Some l ->
  fetch c (q + Z.of_nat i) = Some (lpos l - (q - Z.of_nat (first + k)))%Z.
Proof.
elim: tbl k q => [|l0 tbl IH] k q /=; first by move=> _ [].
move=> [H0 Hr] [|i] l /=.
- by case=> <-; rw Z.add_0_r H0; congr Some; lia.
- have -> : (q + Z.of_nat (S i) = q + 1 + Z.of_nat i)%Z by lia.
  by move=> /(IH _ _ Hr) ->; congr Some; lia.
Qed.

Lemma isize_table tbl first k :
  isize (mapi_rec (fun i l => Lref l (Z.of_nat (first + i))) tbl k) = Z.of_nat #|tbl|.
Proof. elim: tbl k => [|l0 tbl IH] k; cbn [isize mapi_rec item_size length] => //; rw IH; lia. Qed.

Lemma decode_switch tc tb q rest :
  (Z.of_nat #|tb| < 256)%Z -> (Z.of_nat #|tc| < 2 ^ 24)%Z ->
  placed q (emit_instr (Kswitch tc tb) ++ rest) ->
  decode c (Cpos q) = Some (Iswitch (Z.of_nat #|tc|) (Z.of_nat #|tb|), (q + 2)%Z) /\
  (forall i l, nth_error tc i = Some l ->
     fetch c (q + 2 + Z.of_nat i) = Some (lpos l - (q + 2)))%Z /\
  (forall i l, nth_error tb i = Some l ->
     fetch c (q + 2 + Z.of_nat (#|tc| + i)) = Some (lpos l - (q + 2)))%Z /\
  placed (q + isize (emit_instr (Kswitch tc tb)))%Z rest.
Proof.
move=> Hb Hc /placed_app [Hi Hr]; split; last split; last split => //.
- move: Hi; cbn [emit_instr] => /placed_app [[H0 [H1 _]] _].
  have {}Hc : (Z.of_nat #|tc| < 16777216)%Z by exact: Hc.
  rw /decode H0 opcode_of_word_op /= H1 (_ : Z.pow_pos 2 32 = 4294967296%Z) //.
  congr (Some (Iswitch _ _, _)).
  + rw Z.mod_small; first lia.
    rw Z.shiftr_div_pow2 // (_ : (2 ^ 8 = 256)%Z) //.
    rw Z.mul_comm Z.div_add // Z.div_small; lia.
  + rw Z.mod_small; first lia.
    rw (_ : 255%Z = Z.ones 8) // Z.land_ones // (_ : (2 ^ 8 = 256)%Z) //.
    rw Z.mul_comm Z.mod_add // Z.mod_small; lia.
  + lia.
- move: Hi; cbn [emit_instr] => /placed_app [_ /placed_app [Ht _]] i l Hl.
  have := placed_table _ _ _ _ Ht i l Hl; rw /isize /= => ->.
  congr Some; lia.
- move: Hi; cbn [emit_instr] => /placed_app [_ /placed_app [_ Ht]] i l Hl.
  move: Ht; rw isize_table => Ht.
  have := placed_table _ _ _ _ Ht i l Hl; rw /isize /=.
  have -> : (q + (1 + (1 + 0)) + Z.of_nat #|tc| + Z.of_nat i =
             q + 2 + Z.of_nat (#|tc| + i))%Z by lia.
  move=> ->; congr Some; lia.
Qed.

(** A table of labels relative to its start [org], read by
    [fetch_labels]. *)
Lemma fetch_labels_table org tbl k n :
  n = #|tbl| ->
  (forall i l, nth_error tbl i = Some l ->
     fetch c (org + Z.of_nat (k + i)) = Some (lpos l - org)%Z) ->
  fetch_labels c org k n = Some (map lpos tbl).
Proof.
move=> ->; elim: tbl k => [|l tbl IH] k H //=.
have H0 := H 0 l erefl; rw Nat.add_0_r in H0; rw H0 /=.
rw IH; last by congr Some; congr cons; lia.
move=> i l' Hi; rw (_ : S k + i = k + S i); first lia.
exact: H (S i) l' Hi.
Qed.

(** CLOSUREREC: the labels of the types and of the bodies are each read
    relative to the start of their table. *)
Lemma decode_closurerec nfv init lt lb q rest :
  #|lt| = #|lb| ->
  placed q (emit_instr (Kclosurerec nfv init lt lb) ++ rest) ->
  decode c (Cpos q) = Some (Iclosurerec nfv init (map lpos lt) (map lpos lb),
                            (q + isize (emit_instr (Kclosurerec nfv init lt lb)))%Z) /\
  placed (q + isize (emit_instr (Kclosurerec nfv init lt lb)))%Z rest.
Proof.
move=> Hl /placed_app [Hi Hr]; split => //.
have Hsz : isize (emit_instr (Kclosurerec nfv init lt lb)) = (4 + 2 * Z.of_nat #|lb|)%Z.
  rw /emit_instr isize_app isize_app /out_table /mapi !isize_table Hl.
  cbn [isize item_size Zn]; lia.
move: Hi; cbn [emit_instr] => /placed_app [[H0 [H1 [H2 [H3 _]]]]].
cbn [isize item_size Zn] => /placed_app [Ht Hb].
move: Hb; rw isize_table => Hb.
have Et := placed_table _ _ _ _ Ht; have Eb := placed_table _ _ _ _ Hb.
rw Hsz /decode H0; cbv beta iota zeta; rw opcode_of_word_op; cbv beta iota zeta.
rw (fetch_count_nat _ _ H1); cbv beta iota zeta.
rw (fetch_count_nat _ _ H2); cbv beta iota zeta.
rw (_ : (q + 1 + 2 = q + 1 + 1 + 1)%Z); first lia.
rw (fetch_count_nat _ _ H3); cbv beta iota zeta.
have -> : fetch_labels c (q + 1 + 3) 0 #|lb| = Some (map lpos lt).
  apply: fetch_labels_table; first by rw Hl.
  move=> i l Hil.
  rw (_ : (q + 1 + 3 + Z.of_nat (0 + i) = q + (1 + (1 + (1 + (1 + 0)))) + Z.of_nat i)%Z);
    first lia.
  by rw (Et _ _ Hil); congr Some; lia.
cbv beta iota zeta.
have -> : fetch_labels c (q + 1 + 3 + Z.of_nat #|lb|) 0 #|lb| = Some (map lpos lb).
  apply: fetch_labels_table => // i l Hil.
  rw (_ : (q + 1 + 3 + Z.of_nat #|lb| + Z.of_nat (0 + i) =
           q + (1 + (1 + (1 + (1 + 0)))) + Z.of_nat #|lt| + Z.of_nat i)%Z); first lia.
  by rw (Eb _ _ Hil); congr Some; lia.
by congr (Some (_, _)); lia.
Qed.

(** CLOSURECOFIX: the labels of the types and of the bodies are each read
    relative to the start of their table. *)
Lemma decode_closurecofix nfv init lt lb q rest :
  #|lt| = #|lb| ->
  placed q (emit_instr (Kclosurecofix nfv init lt lb) ++ rest) ->
  decode c (Cpos q) = Some (Iclosurecofix nfv init (map lpos lt) (map lpos lb),
                            (q + isize (emit_instr (Kclosurecofix nfv init lt lb)))%Z) /\
  placed (q + isize (emit_instr (Kclosurecofix nfv init lt lb)))%Z rest.
Proof.
move=> Hl /placed_app [Hi Hr]; split => //.
have Hsz : isize (emit_instr (Kclosurecofix nfv init lt lb)) = (4 + 2 * Z.of_nat #|lb|)%Z.
  rw /emit_instr isize_app isize_app /out_table /mapi !isize_table Hl.
  cbn [isize item_size Zn]; lia.
move: Hi; cbn [emit_instr] => /placed_app [[H0 [H1 [H2 [H3 _]]]]].
cbn [isize item_size Zn] => /placed_app [Ht Hb].
move: Hb; rw isize_table => Hb.
have Et := placed_table _ _ _ _ Ht; have Eb := placed_table _ _ _ _ Hb.
rw Hsz /decode H0; cbv beta iota zeta; rw opcode_of_word_op; cbv beta iota zeta.
rw (fetch_count_nat _ _ H1); cbv beta iota zeta.
rw (fetch_count_nat _ _ H2); cbv beta iota zeta.
rw (_ : (q + 1 + 2 = q + 1 + 1 + 1)%Z); first lia.
rw (fetch_count_nat _ _ H3); cbv beta iota zeta.
have -> : fetch_labels c (q + 1 + 3) 0 #|lb| = Some (map lpos lt).
  apply: fetch_labels_table; first by rw Hl.
  move=> i l Hil.
  rw (_ : (q + 1 + 3 + Z.of_nat (0 + i) = q + (1 + (1 + (1 + (1 + 0)))) + Z.of_nat i)%Z);
    first lia.
  by rw (Et _ _ Hil); congr Some; lia.
cbv beta iota zeta.
have -> : fetch_labels c (q + 1 + 3 + Z.of_nat #|lb|) 0 #|lb| = Some (map lpos lb).
  apply: fetch_labels_table => // i l Hil.
  rw (_ : (q + 1 + 3 + Z.of_nat #|lb| + Z.of_nat (0 + i) =
           q + (1 + (1 + (1 + (1 + 0)))) + Z.of_nat #|lt| + Z.of_nat i)%Z); first lia.
  by rw (Eb _ _ Hil); congr Some; lia.
by congr (Some (_, _)); lia.
Qed.

Lemma isize_switch tc tb :
  isize (emit_instr (Kswitch tc tb)) = (2 + Z.of_nat #|tc| + Z.of_nat #|tb|)%Z.
Proof. rw /emit_instr isize_app isize_app /out_table /mapi !isize_table; cbn [isize item_size]; lia. Qed.

Lemma decode_msb tl sl a sz q rest :
  placed q (emit_instr (Kmakeswitchblock tl sl a sz) ++ rest) ->
  exists id, nth_error gd id = Some (value_of_annot a) /\
    decode c (Cpos q) = Some (Imakeswitchblock (lpos tl) (lpos sl) id sz, (q + 5)%Z) /\
    placed (q + 5)%Z rest.
Proof.
move=> /placed_app [Hi Hr]; move: Hi => /= [H0 [H1 [H2 [[id [H3 Hid]] [H4 _]]]]].
have E : isize (emit_instr (Kmakeswitchblock tl sl a sz)) = 5%Z by [].
exists id; split => //; split; last by rw -E.
move: H3 H4; rw (_ : (q + 1 + 1 + 1 = q + 1 + 2)%Z); first lia.
rw (_ : (q + 1 + 2 + 1 = q + 1 + 3)%Z); first lia.
move=> /fetch_count_nat H3 /fetch_count_nat H4.
rw /decode H0 opcode_of_word_op /= H1 H2 H3 H4.
congr (Some (Imakeswitchblock _ _ _ _, _)); lia.
Qed.

(** ** Straight-line windows *)

Lemma star_one s s' : step_rel c gd s (Continue s') -> star c gd s s'.
Proof. by move=> H; apply: (star_step _ _ _ _ _ H); apply: star_refl. Qed.

Lemma slice_0 sp k : slice sp k 0 = Some [].
Proof. done. Qed.

Lemma slice_S sp k m x l :
  nth_error sp k = Some x -> slice sp (S k) m = Some l -> slice sp k (S m) = Some (x :: l).
Proof.
rw /slice => Hk.
have E : skipn k sp = x :: skipn (S k) sp.
  elim: k sp Hk {l} => [|k IH] [|y sp] //=; first by case=> ->.
  exact: IH.
rw E /=; case: Nat.eqb_spec => // Hl [<-] /=.
by [].
Qed.

Lemma slice_length sp k m l : slice sp k m = Some l -> #|l| = m.
Proof. by rw /slice; case: Nat.eqb_spec => // ? [<-]. Qed.

Lemma nth_val_app_r l1 l2 n :
  #|l1| <= n -> nth_val (l1 ++ l2) n = nth_val l2 (n - #|l1|).
Proof. by move=> H; rw /nth_val nth_error_app2. Qed.

Lemma nth_val_nth_error sp n v : nth_val sp n = Some v -> nth_error sp n = Some (SVal v).
Proof. by rw /nth_val; case: nth_error => // [[w| |]] // [->]. Qed.

Lemma app_eq_r {A} (W rest : list A) : W ++ rest = rest -> W = [].
Proof. by move=> /(f_equal (@length _)); rw length_app; case: W => //= *; lia. Qed.

Lemma concat_repeat_S {A} (x : list A) j :
  concat (repeat x (S j)) = concat (repeat x j) ++ x.
Proof. by rw (_ : S j = j + 1) ?repeat_app ?concat_app /= ?app_nil_r //; lia. Qed.

Lemma sexec_rep_acc n j R R' :
  sexec (concat (repeat [Kpush; Kacc n] (S j))) R = Some R' ->
  pushaccmany_fill n j (SVal (r_accu R) :: r_sp R) = Some (r_sp R') /\
  nth_val (r_sp R') n = Some (r_accu R') /\
  r_env R' = r_env R /\ r_extra R' = r_extra R.
Proof.
elim: j R' => [|j IH] R'.
- by rw /=; case Hv: nth_val => [v|] //= [<-] /=; rw Hv.
- rw concat_repeat_S sexec_app.
  case Hj': sexec => [Rj|] //.
  have [Hf [Hv [He Hx]]] := IH Rj Hj'.
  rw /=; case Hv': nth_val => [v|] //= [<-] /=.
  by rw Hf /= (nth_val_nth_error _ _ _ Hv) Hv'.
Qed.

Lemma skipn_nth_cons {A} (l : list A) k x :
  nth_error l k = Some x -> skipn k l = x :: skipn (S k) l.
Proof. elim: l k => [|y l IH] [|k] //=; [by case=> ->|exact: IH]. Qed.

(** The words the fused [Kpush; Kacc n] pairs read below the pushed ones
    are values: those PUSHACCMANY copies ([StackCheck.pam_ok]). *)
Lemma sexec_rep_acc_vals n j R R' :
  sexec (concat (repeat [Kpush; Kacc n] (S j))) R = Some R' ->
  Forall (fun it => exists v, it = SVal v) (skipn (n - j) (firstn n (r_sp R))).
Proof.
elim: j R' => [|j IH] R'.
- move=> _. rw Nat.sub_0_r skipn_all2 // length_firstn. lia.
- rw concat_repeat_S sexec_app. case Hj': sexec => [Rj|] //= _.
  have Hprev := IH Rj Hj'.
  have [Hf [Hv _]] := sexec_rep_acc n j R Rj Hj'.
  have [nw [Esp [Hl _]]] := StackCheck.fill_inv (fun _ => True) n j _ _ Hf
    ltac:(by apply/Forall_forall).
  case: (Nat.le_gt_cases n j) => Hnj.
  + by rw (_ : n - S j = n - j); first lia.
  + move: Hv. rw Esp /nth_val nth_error_app2; first lia.
    rw Hl (_ : n - j = S (n - S j)); first lia.
    cbn [nth_error]. case Ei: (nth_error (r_sp R) (n - S j)) => [[v| |]|] // _.
    rw (skipn_nth_cons _ _ (SVal v)).
      by rw List.nth_error_firstn; case: Nat.ltb_spec => //; lia.
    rw (_ : S (n - S j) = n - j); first lia.
    constructor; [by exists v|exact: Hprev].
Qed.

Lemma sexec_rep_envacc n j R R' :
  1 <= j <= n + 1 ->
  sexec (concat (map (fun i => [Kpush; Kenvacc (n - i)]) (seq 0 j))) R = Some R' ->
  exists vs,
    field (r_env R) (2 + (n + 1 - j)) = Some (r_accu R') /\
    fields_from (r_env R) (3 + (n + 1 - j)) (j - 1) = Some vs /\
    r_sp R' = map SVal vs ++ SVal (r_accu R) :: r_sp R /\
    r_env R' = r_env R /\ r_extra R' = r_extra R.
Proof.
elim: j R' => [|j IH] R' Hj; first lia.
rw seq_S map_app concat_app sexec_app /=.
case: j IH Hj => [|j] IH Hj.
- rw /= Nat.sub_0_r; case Hv: field => [v|] //= [<-] /=.
  by exists []; rw Nat.add_sub Hv.
- case Hj': sexec => [Rj|] //.
  have [vs [Hv [Hs [Hsp [He Hx]]]]] := IH Rj ltac:(lia) Hj'.
  rw /= He; case Hv': field => [v|] //= [<-] /=.
  exists (r_accu Rj :: vs); split; last split; last split => //.
  + by rw (_ : n + 1 - S (S j) = n - S j); first lia.
  + rw (_ : n + 1 - S (S j) = n - S j); first lia.
    rw (_ : S (S (S (S (n - S j)))) = 3 + (n + 1 - S j)); first lia.
    rw (_ : S (S (S (n - S j))) = 2 + (n + 1 - S j)); first lia.
    rw Hv.
    by move: Hs; rw /= Nat.sub_0_r => ->.
  + by rw Hsp.
Qed.

Local Arguments op : simpl never.
Local Arguments Z.add : simpl never.
Local Arguments Z.sub : simpl never.

Lemma cons_neq {A} (x : A) l : x :: l <> l.
Proof. by move=> /(f_equal (@length _)) /=; lia. Qed.

Lemma app_cons_neq {A} (W : list A) x l : W ++ x :: l <> l.
Proof. by move=> /(f_equal (@length _)); rw length_app /=; lia. Qed.

Lemma regs_eta R : R = mkRegs (r_sp R) (r_accu R) (r_env R) (r_extra R) (r_store R).
Proof. by case: R. Qed.

Local Ltac to_state :=
  rw /at_pc /set_accu /set_sp; cbn [r_sp r_accu r_env r_extra].

Local Ltac stepdec I :=
  match goal with
  | |- gstar _ _ _ (at_pc (Cpos ?p) _) =>
      have Hd : decode c (Cpos q) = Some (I, p) by fin
  end.

Local Ltac lencontra :=
  match goal with
  | H : @eq (list _) ?a ?b |- _ =>
      have := f_equal (@length _) H; rw /= ?length_app /=; lia
  end.

Lemma decode_pushacc_win n q :
  n <> 0 ->
  let its := if n <? 8 then [Word (op PUSHACC1 + Z.of_nat n - 1)]
             else [Word (op PUSHACC); Zn n] in
  placed q its -> decode c (Cpos q) = Some (Ipushacc n, (q + isize its)%Z).
Proof.
move=> Hn its; rw /its {its}.
case: (Nat.ltb_spec n 8) => Hn8 Hi; last by fin.
case: n Hn Hn8 Hi => [//|n] _ Hn8 Hi.
by do 7 (case: n Hn8 Hi => [|n] Hn8 Hi; first by fin); lia.
Qed.

Lemma decode_pushenvacc_win n q :
  let its := if n <=? 3 then [Word (op PUSHENVACC0 + Z.of_nat n)]
             else [Word (op PUSHENVACC); Zn n] in
  placed q its -> decode c (Cpos q) = Some (Ipushenvacc n, (q + isize its)%Z).
Proof.
move=> its; rw /its {its}; case: (Nat.leb_spec n 3) => Hn3 Hi; last by fin.
by do 4 (case: n Hn3 Hi => [|n] Hn3 Hi; first by fin); lia.
Qed.

Lemma decode_pushconst_win k q :
  is_immed k ->
  let its := if is_immed k then
               if k <=? 3 then [Word (op PUSHCONST0 + Z.of_nat k)]
               else [Word (op PUSHCONSTINT); Zn k]
             else [Word (op PUSHGETGLOBAL); Slot (Reloc_const (Const_b0 k))] in
  placed q its -> decode c (Cpos q) = Some (Ipushconst (Z.of_nat k), (q + isize its)%Z).
Proof.
move=> Hk its; rw /its {its} Hk; case: (Nat.leb_spec k 3) => Hk3 Hi; last by fin.
by do 4 (case: k Hk3 Hi => [|k] Hk3 Hi; first by fin); lia.
Qed.

Lemma decode_pushoffsetclosure_win n q :
  let its := if n <=? 1 then [Word (op PUSHOFFSETCLOSURE0 + Z.of_nat n)]
             else [Word (op PUSHOFFSETCLOSURE); Zn n] in
  placed q its -> decode c (Cpos q) = Some (Ipushoffsetclosure n, (q + isize its)%Z).
Proof.
move=> its; rw /its {its}; case: (Nat.leb_spec n 1) => Hn Hi; last by fin.
by do 2 (case: n Hn Hi => [|n] Hn Hi; first by fin); lia.
Qed.

(** GETGLOBAL and PUSHGETGLOBAL read the global data slot of their
    relocation. *)
Lemma decode_getglobal r q :
  placed q [Word (op GETGLOBAL); Slot r] ->
  exists id, nth_error gd id = Some (value_of_reloc ge r) /\
    decode c (Cpos q) = Some (Igetglobal id, (q + isize [Word (op GETGLOBAL); Slot r])%Z).
Proof.
move=> /= [Hf [[id [Hid Hgd]] _]]; exists id; split => //.
rw /decode Hf opcode_of_word_op /= (fetch_count_nat _ _ Hid).
by do 2 f_equal; lia.
Qed.

Lemma decode_pushgetglobal r q :
  placed q [Word (op PUSHGETGLOBAL); Slot r] ->
  exists id, nth_error gd id = Some (value_of_reloc ge r) /\
    decode c (Cpos q) = Some (Ipushgetglobal id, (q + isize [Word (op PUSHGETGLOBAL); Slot r])%Z).
Proof.
move=> /= [Hf [[id [Hid Hgd]] _]]; exists id; split => //.
rw /decode Hf opcode_of_word_op /= (fetch_count_nat _ _ Hid).
by do 2 f_equal; lia.
Qed.

(** CHECK<OP>INT63 reads the global data slot of the constant of the
    operation. *)
Lemma decode_checkint63 po r q : prim_imm2 po ->
  placed q [Word (op (PrimInt.opcode_of_prim_op po)); Slot r] ->
  exists id, nth_error gd id = Some (value_of_reloc ge r) /\
    decode c (Cpos q) = Some (Icheckint63 po id, (q + 2)%Z).
Proof.
move=> Hi /= [Hf [[id [Hid Hgd]] _]]; exists id; split => //.
rw /decode Hf opcode_of_word_op.
by case: po {Hf} Hi => //= _; rw (fetch_count_nat _ _ Hid); do 2 f_equal; lia.
Qed.

(** The same for the ten other operations ([Icheckint63g]). *)
Lemma decode_checkint63g po r q : ~~ prim_imm2 po ->
  placed q [Word (op (PrimInt.opcode_of_prim_op po)); Slot r] ->
  exists id, nth_error gd id = Some (value_of_reloc ge r) /\
    decode c (Cpos q) = Some (Icheckint63g po id, (q + 2)%Z).
Proof.
move=> Hi /= [Hf [[id [Hid Hgd]] _]]; exists id; split => //.
rw /decode Hf opcode_of_word_op.
by case: po {Hf} Hi => //= _; rw (fetch_count_nat _ _ Hid); do 2 f_equal; lia.
Qed.

(** One fused window of straight-line instructions runs as one machine
    step with the effect [sexec] gives it. *)
Lemma sl_exec {off} W rest q R R' :
  (step1 (W ++ rest)).2 = rest -> W <> [] -> forallb straight W ->
  sexec W R = Some R' -> rpend off R ->
  placed q (emit_code (W ++ rest)) ->
  exists q', gstar (off:=off) c gd (at_pc (Cpos q) R) (at_pc (Cpos q') R') /\
             placed q' (emit_code rest).
Proof.
move=> Hst HW Hstr Hex Hpd; rw emit_code_step.
case Es: (step1 (W ++ rest)) Hst => [its r] /= Er; subst r.
move=> /placed_app [Hits Hrest].
exists (q + isize its)%Z; split => //.
move: Es Hits Hex {Hrest}.
case: W HW Hstr => [|i W1] HW; first by exfalso; apply: HW.
move=> {HW} /= /andP [Hi Hstr].
case: i Hi => //.
- (* Kacc *)
  move=> n _ [<-] /app_eq_r -> Hits; rw /= /nth_val.
  case Hv: nth_error => [[v| |]|] //= [<-].
  have [Hd _] := decode_instr (Kacc n) _ q [] erefl erefl ltac:(by rw app_nil_r).
  by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_acc Hd _; rw /nth_val Hv.
- (* Kenvacc *)
  move=> n _ [<-] /app_eq_r -> Hits; rw /=.
  case Hv: field => [v|] //= [<-].
  have [Hd _] := decode_instr (Kenvacc n) _ q [] erefl erefl ltac:(by rw app_nil_r).
  by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_envacc Hd Hv.
- (* Kpush *)
  move=> _.
  case: W1 Hstr => [|i2 W2] Hstr.
  + destruct rest as [|i3 rest]; [|destruct i3];
      try (match goal with s : structured_constant |- _ => destruct s end);
      move=> Es Hits Hex.
    all: try (exfalso; move: Es; rw /=;
      match goal with
      | |- context [push_acc_chain ?n ?r 1] =>
          have := push_acc_chain_suffix n r 1;
          case: (push_acc_chain n r 1) => nb c' [_ HX]; case: (_ || _) => -[_ E]
      | |- context [push_envacc_chain ?n ?r 1] =>
          have := push_envacc_chain_suffix n r 1;
          case: (push_envacc_chain n r 1) => nb c' [_ [_ HX]]; case: (_ || _) => -[_ E]
      | _ => case=> _ E
      end; try rw E in HX; lencontra).
    all: case: Es => Eits; subst its; rw /= in Hex; case: Hex => <-.
    all: have [Hd _] := decode_instr Kpush _ q [] erefl erefl ltac:(by rw app_nil_r).
    all: by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_push Hd.
  + move: Hstr => /andP [Hi2 Hstr].
    case: i2 Hi2 => // [n|n||n|n|cst|kn] _ Es Hits Hex; rw /= in Es.
    * (* PUSHACC, PUSHACCMANY *)
      have := push_acc_chain_suffix n (W2 ++ rest) 1.
      case E: (push_acc_chain n (W2 ++ rest) 1) Es => [nb c'] Es [Hnb HX].
      cbv beta iota in Es; case Hm: (_ || _) in Es.
      -- case: Es => Eits Ec; subst its c'.
         move: HX => /app_inv_tail HX; subst W2.
         have {}Hex : sexec (concat (repeat [Kpush; Kacc n] (S (nb - 1)))) R = Some R' by [].
         have [Hf [Hv [He Hx]]] := sexec_rep_acc n (nb - 1) R R' Hex.
         have Hvals := sexec_rep_acc_vals n (nb - 1) R R' Hex.
         stepdec (Ipushaccmany n nb).
         apply: gstar_one; last first.
           eapply gdyn_at; [exact: Hd| |exact: Hpd].
           rw /dyn_instr /= (_ : n + 1 - nb = n - (nb - 1)); first lia.
           exact: Hvals.
         to_state; rw He Hx (sexec_store _ _ _ _ Hex).
         by apply: SR_pushaccmany Hd _ Hf Hv; lia.
      -- case: Es => Eits /app_eq_r EW; subst its W2.
         rw /= /nth_val in Hex.
         case Hv: (nth_error (SVal (r_accu R) :: r_sp R) n) Hex => [[v| |]|] Hex //.
         rw /= in Hex; case: Hex => <-.
         case: (Nat.eqb_spec n 0) => [En|Hn0].
         ++ subst n; move: Hv => /= [<-]; rw /= in Hits; stepdec Ipush.
            by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_push Hd.
         ++ have E0 : (n =? 0) = false by apply/Nat.eqb_neq.
            rw E0 in Hits; have Hd := decode_pushacc_win n q Hn0 Hits.
            by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_pushacc Hd _; rw /nth_val Hv.
    * (* PUSHENVACC, PUSHENVACCMANY *)
      have := push_envacc_chain_suffix n (W2 ++ rest) 1.
      case E: (push_envacc_chain n (W2 ++ rest) 1) Es => [nb c'] Es [Hnb [Hmax HX]].
      cbv beta iota in Es; case Hm: (_ || _) in Es.
      -- case: Es => Eits Ec; subst its c'.
         move: HX => /app_inv_tail HX; subst W2.
         have HW : Kpush :: Kenvacc n ::
                     concat (map (fun i => [Kpush; Kenvacc (n - i)]) (seq 1 (nb - 1))) =
                   concat (map (fun i => [Kpush; Kenvacc (n - i)]) (seq 0 nb)).
           by case: nb Hnb {Hm Hits Hmax Hstr Hex E} => [|nb] Hnb; [lia|rw /= !Nat.sub_0_r].
         have {}Hex : sexec (concat (map (fun i => [Kpush; Kenvacc (n - i)]) (seq 0 nb))) R
                        = Some R' by rw -HW.
         have [vs [Hv [Hs [Hsp [He Hx]]]]] := sexec_rep_envacc n nb R R' ltac:(lia) Hex.
         stepdec (Ipushenvaccmany (n + 1 - nb) nb).
         apply: gstar_one; last gdyn_safe_tac; to_state; rw Hsp He Hx (sexec_store _ _ _ _ Hex).
         apply: SR_pushenvaccmany Hd _ _ _; first lia.
         ++ by rw Nat.add_comm.
         ++ by rw Nat.add_comm.
      -- case: Es => Eits /app_eq_r EW; subst its W2.
         rw /= in Hex.
         case Hv: (field (r_env R) (2 + n)) Hex => [v|] Hex //.
         rw /= in Hex; case: Hex => <-.
         have Hd := decode_pushenvacc_win n q Hits.
         by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_pushenvacc Hd Hv.
    * (* Kpush; Kpush *) exfalso; case: Es => _ E; lencontra.
    * (* Kpush; Kpop *) exfalso; case: Es => _ E; lencontra.
    * (* PUSHOFFSETCLOSURE *)
      case: Es => Eits /app_eq_r EW; subst its W2.
      rw /= in Hex.
      case Hv: (offset_closure (r_env R) (closure_ofs n)) Hex => [v|] Hex //.
      rw /= in Hex; case: Hex => <-.
      have Hd := decode_pushoffsetclosure_win n q Hits.
      by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_pushoffsetclosure Hd Hv.
    * (* PUSHCONST, PUSHGETGLOBAL *)
      case: Es => Eits /app_eq_r EW; subst its W2.
      case: cst Hits Hex => [k|s0|ind|v|ui] Hits Hex.
      { have Hk : is_immed k by move: Hex; rw /=; case: is_immed.
        rw /= Hk in Hex; case: Hex => <-.
        have Hd := decode_pushconst_win k q Hk Hits.
        by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_pushconst Hd. }
      all: rw /= in Hex; case: Hex => <-.
      all: have [id [Hgd Hd]] := decode_pushgetglobal _ q Hits.
      all: by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_pushgetglobal Hd Hgd.
    * (* PUSHGETGLOBAL of a constant *)
      case: Es => Eits /app_eq_r EW; subst its W2.
      rw /= in Hex; case: Hex => <-.
      have [id [Hgd Hd]] := decode_pushgetglobal _ q Hits.
      by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_pushgetglobal Hd Hgd.
- (* Kpop *)
  move=> n _.
  case: W1 Hstr => [|i2 W2] Hstr.
  + destruct rest as [|i3 rest]; [|destruct i3].
    all: try (move=> /= -[_ Hst]; exfalso; move: Hst;
              by [apply: cons_neq | move=> /esym; apply: cons_neq]).
    all: move=> [<-] Hits /=; case Hdr: (drop n (r_sp R)) => [sp|] //= [<-].
    all: have [Hd _] := decode_instr (Kpop n) _ q [] erefl erefl ltac:(by rw app_nil_r).
    all: by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_pop Hd Hdr.
  + case: i2 Hstr => //= *; exfalso.
    all: match goal with H : (_, _ :: _ ++ ?r) = (_, ?r) |- _ =>
           have := f_equal (fun p => length (snd p)) H; rw /= length_app; lia end.
- (* Koffsetclosure *)
  move=> n _ [<-] /app_eq_r -> Hits; rw /=.
  case Hv: offset_closure => [v|] //= [<-].
  have [Hd _] := decode_instr (Koffsetclosure n) _ q [] erefl erefl ltac:(by rw app_nil_r).
  by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_offsetclosure Hd Hv.
- (* Kconst *)
  case=> [k|s0|ind|v|ui] _ [<-] /app_eq_r -> Hits Hex.
  { have Hk : is_immed k by move: Hex; rw /=; case: is_immed.
    rw /= Hk in Hex; case: Hex => <-.
    have [Hd _] := decode_instr (Kconst (Const_b0 k)) _ q [] erefl (Hk : instr_ok (Kconst (Const_b0 k)))
                     ltac:(by rw app_nil_r).
    by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_const Hd. }
  all: rw /= in Hex; case: Hex => <-.
  all: have [id [Hgd Hd]] := decode_getglobal _ q Hits.
  all: by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_getglobal Hd Hgd.
- (* Kgetglobal *)
  move=> kn _ [<-] /app_eq_r -> Hits Hex.
  rw /= in Hex; case: Hex => <-.
  have [id [Hgd Hd]] := decode_getglobal _ q Hits.
  by apply: gstar_one; last gdyn_safe_tac; to_state; apply: SR_getglobal Hd Hgd.
Qed.

End Decode.




(** ** Shape of the windows *)

(** Instructions that can follow the first one in a fused window. *)
Definition fusable (i : instruction) : bool :=
  match i with
  | Kpush | Kacc _ | Kenvacc _ | Koffsetclosure _ | Kconst _ | Kgetglobal _ => true
  | _ => false
  end.

Lemma fusable_rep_acc n j : forallb fusable (concat (repeat [Kpush; Kacc n] j)).
Proof. by elim: j. Qed.

Lemma fusable_rep_envacc n l :
  forallb fusable (concat (map (fun i => [Kpush; Kenvacc (n - i)]) l)).
Proof. by elim: l. Qed.

Local Ltac one' W :=
  refine (ex_intro _ W _); split; [reflexivity|split; [discriminate|]].

Lemma step1_window l :
  l <> [] -> ~ (exists c, l = Kpushfields 1 :: c /\ is_accu_dead c) ->
  exists W, l = W ++ (step1 l).2 /\ W <> [] /\
    ((exists n, W = [Kpop n; Kjump]) \/ forallb fusable (tl W)).
Proof.
case: l => [//|i l] _ Hpf.
case: i Hpf => /=; try by move=> *; one' uconstr:([_]); right.
- case: l => [|i l] Hpf; first by one' [Kpush]; right.
  case: i Hpf; try by move=> *; one' uconstr:([Kpush]); right.
  + move=> n _; have := push_acc_chain_suffix n l 1.
    case: (push_acc_chain n l 1) => nb c' [_ E].
    case: (_ || _) => /=.
    * exists (Kpush :: Kacc n :: concat (repeat [Kpush; Kacc n] (nb - 1))).
      split; first by rw {1}E. split => //.
      right; exact: fusable_rep_acc.
    * by one' [Kpush; Kacc n]; right.
  + move=> n _; have := push_envacc_chain_suffix n l 1.
    case: (push_envacc_chain n l 1) => nb c' [_ [_ E]].
    case: (_ || _) => /=.
    * exists (Kpush :: Kenvacc n :: concat (map (fun i => [Kpush; Kenvacc (n - i)])
                                                (seq 1 (nb - 1)))).
      split; first by rw {1}E. split => //.
      right; exact: fusable_rep_envacc.
    * by one' [Kpush; Kenvacc n]; right.
  + by move=> n _; one' [Kpush; Koffsetclosure n]; right.
  + by move=> cst _; one' [Kpush; Kconst cst]; right.
  + by move=> kn _; one' [Kpush; Kgetglobal kn]; right.
- move=> n; case: l => [|i l] Hpf; first by one' [Kpop n]; right.
  case: i Hpf; try by move=> *; one' uconstr:([Kpop n]); right.
  by move=> _; one' [Kpop n; Kjump]; left; exists n.
- case=> [|[|n]] Hpf; try by one' uconstr:([Kpushfields _]); right.
  case Hd: (is_accu_dead l); last by one' [Kpushfields 1]; right.
  by exfalso; apply: Hpf; exists l.
Qed.

(** The instruction after a proper prefix of a window. *)
Lemma window_inv pre i k :
  pre <> [] -> forallb straight pre ->
  (exists k1, i :: k = k1 ++ (step1 (pre ++ i :: k)).2 /\ k1 <> []) ->
  (i = Kjump /\ exists n, pre = [Kpop n]) \/ fusable i.
Proof.
move=> Hpre Hstr [k1 [Ek Hk1]].
have Hpf : ~ (exists c, pre ++ i :: k = Kpushfields 1 :: c /\ is_accu_dead c).
  move=> [c0 [E _]]; clear Ek.
  case: pre Hpre Hstr E => [//|p pre] _ /= /andP [Hp _] E.
  by case: E Hp => -> _.
have [W [El [HW Hsh]]] := step1_window (pre ++ i :: k) ltac:(by destruct pre) Hpf.
move: Ek El; set r := (step1 _).2 => Ek El; clearbody r.
rw Ek app_assoc in El; move: El => /app_inv_tail EW; subst W.
clear Hpf HW; case: pre Hpre Hstr Hsh => [//|p pre] _ _ /=.
case: k1 Hk1 Ek => [//|i' k1] _ [-> _].
case=> [[n [Ep Ei]]|]; last by rw forallb_app => /andP [_ /= /andP [-> _]]; right.
left; subst p; case: pre Ei => [|p' pre] /=; first by case=> -> _; split=> //; exists n.
by case=> _ /(f_equal (@length _)); rw length_app /=; lia.
Qed.

(** ** States matching symbolic code *)

Section Match.
Context {off : nat} (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z).
#[local] Abbreviation placed := (placed ge c gd lpos).
#[local] Abbreviation sexec1 := (sexec1 ge).
#[local] Abbreviation sexec := (sexec ge).

(** [matchk k s R]: [s] is at the start of a window of the emitted code
    of [pre ++ k], where [pre] (straight-line) is a proper prefix of that
    window; running [pre] from [s] gives [R], up to [accu] when [k]
    overwrites it. The pending arguments are on the stack in [s] and in
    [R]. *)
Definition matchk (k : bytecodes) (s : state) (R : regs) : Prop :=
  exists pre q R0,
    st_pc s = Cpos q /\ placed q (emit_code (pre ++ k)) /\
    (pre <> [] -> exists k1, k = k1 ++ (step1 (pre ++ k)).2 /\ k1 <> []) /\
    forallb straight pre /\
    sexec pre (regs_of s) = Some R0 /\ regs_eq (is_accu_dead k) R0 R /\
    pending off s /\ rpend off R.

Lemma matchk_rpend k s R : matchk k s R -> rpend off R.
Proof. by move=> [? [? [? [_ [_ [_ [_ [_ [_ [_ ?]]]]]]]]]]. Qed.

Lemma matchk_pending k s R : matchk k s R -> pending off s.
Proof. by move=> [? [? [? [_ [_ [_ [_ [_ [_ [? _]]]]]]]]]]. Qed.

Lemma matchk_at q k R :
  placed q (emit_code k) -> rpend off R -> matchk k (at_pc (Cpos q) R) R.
Proof.
move=> H Hp; exists [], q, R; rw regs_of_at_pc.
split => //; split => //; split; first by move=> E; exfalso; apply: E.
by split => //; split => //; split => //; exact: regs_eq_refl.
Qed.

Lemma regs_eq_false R0 R : regs_eq false R0 R -> R0 = R.
Proof.
move=> [E1 [E2 [E3 [H E5]]]]; case: H => // E4.
by rw (regs_eta R0) (regs_eta R) E1 E2 E3 E4 E5.
Qed.

Lemma sexec1_upto i k R0 R R1 :
  regs_eq (is_accu_dead (i :: k)) R0 R -> straight i ->
  sexec1 i R = Some R1 -> sexec1 i R0 = Some R1.
Proof.
case: i => //.
- by move=> n /= [E1 [E2 [E3 [_ E5]]]] _; rw /set_accu E1 E2 E3 E5.
- by move=> n /= [E1 [E2 [E3 [_ E5]]]] _; rw /set_accu E1 E2 E3 E5.
- by move=> /regs_eq_false ->.
- by move=> n /regs_eq_false ->.
- by move=> n /= [E1 [E2 [E3 [_ E5]]]] _; rw /set_accu E1 E2 E3 E5.
- by case=> [k'|s'|i'|v'|u'] /= [E1 [E2 [E3 [_ E5]]]] _; rw /set_accu E1 E2 E3 E5.
- by move=> kn /= [E1 [E2 [E3 [_ E5]]]] _; rw /set_accu E1 E2 E3 E5.
Qed.

Lemma sexec_one i R : sexec [i] R = sexec1 i R.
Proof. by rw /=; case: sexec1. Qed.

(** One straight-line symbolic instruction; the pending arguments must be
    on the stack after it. *)
Lemma advance_pend i k s R R1 :
  matchk (i :: k) s R -> straight i -> sexec1 i R = Some R1 -> rpend off R1 ->
  exists s', gstar (off:=off) c gd s s' /\ matchk k s' R1.
Proof.
move=> [pre [q [R0 [Hpc [Hpl [Hwin [Hst [Hse [Heq [Hps HpR]]]]]]]]]] Hi Hx Hp1.
have Hx0 := sexec1_upto _ _ _ _ _ Heq Hi Hx.
have Hse' : sexec (pre ++ [i]) (regs_of s) = Some R1 by rw sexec_app Hse sexec_one.
have [k1 [Ek Hk1]] : exists k1, i :: k = k1 ++ (step1 (pre ++ i :: k)).2 /\ k1 <> [].
  case: pre Hwin {Hpl Hst Hse Hse' Heq} => [|p pre] Hwin; last by apply: Hwin.
  have Hpf : ~ (exists c0, i :: k = Kpushfields 1 :: c0 /\ is_accu_dead c0).
    by move=> [c0 [[Ei _] _]]; move: Hi; rw Ei.
  by have [W [El [HW _]]] := step1_window (i :: k) ltac:(discriminate) Hpf; exists W.
case: k1 Ek Hk1 => [//|i' k1'] [<- Ek] _.
have Hpl' : placed q (emit_code ((pre ++ [i]) ++ k)) by rw -app_assoc.
case: k1' Ek => [|i'' k1''] Ek.
- have Hw : (step1 ((pre ++ [i]) ++ k)).2 = k by rw -app_assoc; exact: esym Ek.
  have [q' [Hstar Hq']] := sl_exec ge c gd lpos (pre ++ [i]) k q (regs_of s) R1 Hw
    ltac:(by case: pre {Hwin Hpl Hst Hse Hse' Hpl' Hw Ek})
    ltac:(by rw forallb_app Hst /= Hi) Hse' Hps Hpl'.
  exists (at_pc (Cpos q') R1); split; last exact: matchk_at.
  by rw -[s]at_pc_regs_of Hpc.
- exists s; split; first exact: gstar_refl.
  exists (pre ++ [i]), q, R1; split => //; split => //; split.
    by move=> _; exists (i'' :: k1''); rw -app_assoc.
  split; first by rw forallb_app Hst /= Hi.
  by split => //; split => //; exact: regs_eq_refl.
Qed.

(** An instruction that pops nothing keeps them on the stack. *)
Lemma advance i k s R R1 :
  matchk (i :: k) s R -> grows i -> sexec1 i R = Some R1 ->
  exists s', gstar (off:=off) c gd s s' /\ matchk k s' R1.
Proof.
move=> Hm Hi Hx; have Hp := sexec1_grows _ _ _ _ _ Hi Hx (matchk_rpend _ _ _ Hm).
exact: advance_pend Hm (grows_straight _ Hi) Hx Hp.
Qed.

(** Instructions that are a window of their own, emitted by [emit_instr]. *)
Definition ctrl (i : instruction) : bool :=
  match i with
  | Klabel _ | Kpush | Kacc _ | Kenvacc _ | Koffsetclosure _ | Kconst _ | Kgetglobal _ | Kpop _
  | Kjump | Kpushfields 1 => false
  | _ => true
  end.

Lemma step1_ctrl i k : ctrl i -> step1 (i :: k) = (emit_instr i, k).
Proof. by case: i => // -[|[|n]]. Qed.

Lemma ctrl_not_dead i k : ctrl i -> is_accu_dead (i :: k) = false.
Proof. by case: i. Qed.

(** At a non-fusable instruction, [pre] is empty. *)
Lemma matchk_pre_nil i k s R :
  matchk (i :: k) s R -> ~~ fusable i -> i <> Kjump ->
  exists q, st_pc s = Cpos q /\ placed q (emit_code (i :: k)) /\
            regs_eq (is_accu_dead (i :: k)) (regs_of s) R.
Proof.
move=> [pre [q [R0 [Hpc [Hpl [Hwin [Hst [Hse [Heq _]]]]]]]]] Hf Hj.
case: pre Hpl Hwin Hst Hse => [|p pre] Hpl Hwin Hst Hse.
- by case: Hse => E; subst R0; exists q.
- exfalso.
  case: (window_inv (p :: pre) i k ltac:(discriminate) Hst (Hwin ltac:(discriminate))).
    by case.
  by rw (negbTE Hf).
Qed.

Lemma matchk_ctrl i k s R :
  matchk (i :: k) s R -> ctrl i ->
  exists q, s = at_pc (Cpos q) R /\ placed q (emit_instr i ++ emit_code k).
Proof.
move=> H Hc.
have [q [Hpc [Hpl Heq]]] := matchk_pre_nil _ _ _ _ H
  ltac:(by clear H; case: i Hc) ltac:(by clear H; case: i Hc).
exists q; split.
- by rw (ctrl_not_dead _ _ Hc) in Heq; rw -(regs_eq_false _ _ Heq) -Hpc at_pc_regs_of.
- by move: Hpl; rw emit_code_step step1_ctrl.
Qed.

Lemma matchk_label l k s R :
  matchk (Klabel l :: k) s R ->
  exists q, st_pc s = Cpos q /\ lpos l = q /\ matchk k s R.
Proof.
move=> H; have [q [Hpc [Hpl Heq]]] := matchk_pre_nil _ _ _ _ H erefl ltac:(discriminate).
move: Hpl; rw emit_code_step /= => -[Hl Hpl].
exists q; split => //; split => //.
have -> : s = at_pc (Cpos q) R by rw -(regs_eq_false _ _ Heq) -Hpc at_pc_regs_of.
exact: matchk_at Hpl (matchk_rpend _ _ _ H).
Qed.

(** [Kjump] is RETURN, possibly fused with a preceding [Kpop n]. *)
Lemma matchk_jump k s R :
  matchk (Kjump :: k) s R ->
  exists q n p, st_pc s = Cpos q /\ decode c (Cpos q) = Some (Ireturn n, p) /\
    drop n (st_sp s) = Some (r_sp R) /\ st_accu s = r_accu R /\
    st_env s = r_env R /\ st_extra s = r_extra R.
Proof.
move=> [pre [q [R0 [Hpc [Hpl [Hwin [Hst [Hse [Heq _]]]]]]]]].
have {}Heq := regs_eq_false _ _ Heq; subst R0.
case: pre Hpl Hwin Hst Hse => [|p pre] Hpl Hwin Hst Hse.
- case: Hse => <-; exists q, 0.
  move: Hpl; rw emit_code_step /= => Hpl.
  have [Hd _] := decode_instr ge c gd lpos Kjump _ q _ erefl erefl Hpl.
  eexists; split => //; split; first exact: Hd.
  by split => //.  
- have [[_ [n En]]|//] :=
    window_inv (p :: pre) Kjump k ltac:(discriminate) Hst (Hwin ltac:(discriminate)).
  rw En in Hpl Hse; move: Hse; rw /=; case Hd: drop => [sp|] //= [<-].
  exists q, n; move: Hpl; rw emit_code_step /= => Hpl.
  have [Hd' _] := decode_instr ge c gd lpos (Kreturn n) _ q _ erefl erefl Hpl.
  by eexists; split => //; split; first exact: Hd'.
Qed.

(** PUSHFIELDS, and its [Kpushfields 1] peephole rule (GETFIELD0 then a
    virtual [Kpush] that is the [pre] of the next window). *)
Lemma accu_dead_window k :
  is_accu_dead k -> exists k1, k = k1 ++ (step1 (Kpush :: k)).2 /\ k1 <> [].
Proof.
destruct k as [|i0 c0]; first done.
destruct i0 as [| n | n | | | | | | | | | | | n | | | | | cst | | | | | | | | | | kn | ]; try done; move=> _;
  simpl.
- have := push_acc_chain_suffix n c0 1.
  case: (push_acc_chain n c0 1) => nb c' [_ E]; case: (_ || _) => /=.
  + by exists (Kacc n :: concat (repeat [Kpush; Kacc n] (nb - 1))); rw {1}E.
  + by exists [Kacc n].
- have := push_envacc_chain_suffix n c0 1.
  case: (push_envacc_chain n c0 1) => nb c' [_ [_ E]]; case: (_ || _) => /=.
  + by exists (Kenvacc n :: concat (map (fun i => [Kpush; Kenvacc (n - i)])
                                       (seq 1 (nb - 1)))); rw {1}E.
  + by exists [Kenvacc n].
- by exists [Koffsetclosure n].
- by exists [Kconst cst].
- by exists [Kgetglobal kn].
Qed.

Lemma matchk_pushfields n k s R fs :
  matchk (Kpushfields n :: k) s R -> fields_from (r_accu R) 0 n = Some fs ->
  exists s', star c gd s s' /\ matchk k s' (set_sp R (map SVal fs ++ r_sp R)).
Proof.
move=> H Hfs; have Hpd := matchk_rpend _ _ _ H.
have [q [Hpc [Hpl Heq]]] := matchk_pre_nil _ _ _ _ H erefl ltac:(discriminate).
have {}Heq := regs_eq_false _ _ Heq.
have Es : s = at_pc (Cpos q) R by rw -Heq -Hpc at_pc_regs_of.
subst s; move: Hpl; rw emit_code_step.
have Hgen : forall m, step1 (Kpushfields m :: k) = (emit_instr (Kpushfields m), k) ->
    placed q ((step1 (Kpushfields m :: k)).1 ++ emit_code (step1 (Kpushfields m :: k)).2) ->
    fields_from (r_accu R) 0 m = Some fs ->
    exists s', star c gd (at_pc (Cpos q) R) s' /\
               matchk k s' (set_sp R (map SVal fs ++ r_sp R)).
  move=> m -> /= Hpl Hfs'.
  have [Hd Hq] := decode_instr ge c gd lpos (Kpushfields m) _ q _ erefl erefl Hpl.
  exists (at_pc (Cpos (q + isize (emit_instr (Kpushfields m)))) (set_sp R (map SVal fs ++ r_sp R))).
  split; first by apply: star_one; apply: SR_pushfields Hd Hfs'.
  by apply: matchk_at => //; move: Hpd; rw /rpend /= length_app; lia.
clear H; case: n Hfs => [|[|n']] Hfs.
1: by move=> Hpl; apply: (Hgen 0 erefl Hpl Hfs).
2: by move=> Hpl; apply: (Hgen (S (S n')) erefl Hpl Hfs).
case Hd: (is_accu_dead k).
2: by move=> Hpl; apply: (Hgen 1 _ Hpl Hfs); rw /= Hd.
have -> : step1 (Kpushfields 1 :: k) = ([Word (op GETFIELD0)], Kpush :: k) by rw /= Hd.
move=> /placed_app [[Hw _] Hpl].
move: Hfs; rw /=; case Hf: (field (r_accu R) 0) => [f|] //= [<-].
have Hdec : decode c (Cpos q) = Some (Igetfield 0, (q + 1)%Z).
  by rw /decode Hw opcode_of_word_op.
exists (at_pc (Cpos (q + 1)) (set_accu R f)); split.
  by apply: star_one; apply: SR_getfield Hdec (sfield_field _ _ _ _ Hf).
exists [Kpush], (q + 1)%Z, (set_sp (set_accu R f) (SVal f :: r_sp R)).
split => //; split => //; split.
  by move=> _; apply: accu_dead_window.
split => //; split => //; split; last by move: Hpd; rw /pending /rpend /=; lia.
by do 3 (split => //); split => //; left.
Qed.

(** The same, as a run of the simulation ([Dyn.gstar]): [accu] is not a
    pointer into a block of mutually recursive closures. *)
Lemma matchk_pushfields_g n k s R fs :
  matchk (Kpushfields n :: k) s R -> fields_from (r_accu R) 0 n = Some fs ->
  (forall cps e j, r_accu R <> Vinfix cps e j) ->
  exists s', gstar (off:=off) c gd s s' /\ matchk k s' (set_sp R (map SVal fs ++ r_sp R)).
Proof.
move=> H Hfs Hni; have Hpd := matchk_rpend _ _ _ H.
have [q [Hpc [Hpl Heq]]] := matchk_pre_nil _ _ _ _ H erefl ltac:(discriminate).
have {}Heq := regs_eq_false _ _ Heq.
have Es : s = at_pc (Cpos q) R by rw -Heq -Hpc at_pc_regs_of.
subst s; move: Hpl; rw emit_code_step.
have Hgen : forall m, step1 (Kpushfields m :: k) = (emit_instr (Kpushfields m), k) ->
    placed q ((step1 (Kpushfields m :: k)).1 ++ emit_code (step1 (Kpushfields m :: k)).2) ->
    fields_from (r_accu R) 0 m = Some fs ->
    exists s', gstar (off:=off) c gd (at_pc (Cpos q) R) s' /\
               matchk k s' (set_sp R (map SVal fs ++ r_sp R)).
  move=> m -> /= Hpl Hfs'.
  have [Hd Hq] := decode_instr ge c gd lpos (Kpushfields m) _ q _ erefl erefl Hpl.
  exists (at_pc (Cpos (q + isize (emit_instr (Kpushfields m)))) (set_sp R (map SVal fs ++ r_sp R))).
  split; first by apply: gstar_one; [apply: SR_pushfields Hd Hfs'|eapply gdyn_at; [exact: Hd|exact: Hni|exact: Hpd]].
  by apply: matchk_at => //; move: Hpd; rw /rpend /= length_app; lia.
clear H; case: n Hfs => [|[|n']] Hfs.
1: by move=> Hpl; apply: (Hgen 0 erefl Hpl Hfs).
2: by move=> Hpl; apply: (Hgen (S (S n')) erefl Hpl Hfs).
case Hd: (is_accu_dead k).
2: by move=> Hpl; apply: (Hgen 1 _ Hpl Hfs); rw /= Hd.
have -> : step1 (Kpushfields 1 :: k) = ([Word (op GETFIELD0)], Kpush :: k) by rw /= Hd.
move=> /placed_app [[Hw _] Hpl].
move: Hfs; rw /=; case Hf: (field (r_accu R) 0) => [f|] //= [<-].
have Hdec : decode c (Cpos q) = Some (Igetfield 0, (q + 1)%Z).
  by rw /decode Hw opcode_of_word_op.
exists (at_pc (Cpos (q + 1)) (set_accu R f)); split.
  by apply: gstar_one; [apply: SR_getfield Hdec (sfield_field _ _ _ _ Hf)|eapply gdyn_at; [exact: Hdec|exact: Hni|exact: Hpd]].
exists [Kpush], (q + 1)%Z, (set_sp (set_accu R f) (SVal f :: r_sp R)).
split => //; split => //; split.
  by move=> _; apply: accu_dead_window.
split => //; split => //; split; last by move: Hpd; rw /pending /rpend /=; lia.
by do 3 (split => //); split => //; left.
Qed.

(** A label inside emitted code is emitted at its position. *)
Lemma placed_label A l B q :
  placed q (emit_code (A ++ Klabel l :: B)) -> placed (lpos l) (emit_code (Klabel l :: B)).
Proof.
have [n Hn] : exists n, need A < n by exists (S (need A)).
elim: n A Hn q => [|n IH] A Hn q; first lia.
case: A Hn => [|a A'] Hn.
  by move=> Hpl; have := Hpl; rw emit_code_step /= => -[->].
rw emit_code_step.
case Hpf: (match a with Kpushfields 1 => is_accu_dead (A' ++ Klabel l :: B) | _ => false end).
- case: a Hn Hpf => // -[|[|//]] // Hn Hpf.
  have -> : step1 ((Kpushfields 1 :: A') ++ Klabel l :: B) =
            ([Word (op GETFIELD0)], (Kpush :: A') ++ Klabel l :: B) by rw /= Hpf.
  move=> /placed_app [_ Hpl]; apply: IH Hpl.
  by move: Hn; rw /need /=; lia.
- have Hnpf : ~ (exists c0, (a :: A') ++ Klabel l :: B = Kpushfields 1 :: c0 /\ is_accu_dead c0).
    by move=> [c0 [[Ea Ec] Hd]]; move: Hpf; rw Ea /= Ec Hd.
  have [W [El [HW Hsh]]] := step1_window ((a :: A') ++ Klabel l :: B) ltac:(discriminate) Hnpf.
  move: El; set r := (step1 _).2 => El; clearbody r.
  move=> /placed_app [_ Hpl].
  have [m [[EA Er]|[EW Em]]] := app_eq_app _ _ _ _ El.
  + rw Er in Hpl; apply: IH Hpl.
    have HA : #|m| < #|a :: A'|.
      by rw EA length_app; case: W HW {El EA Hsh Er} => //= *; lia.
    have := need_le m; have := need_ge (a :: A'); lia.
  + case: m EW Em => [|m0 m'] EW Em.
    * rw app_nil_r in EW; subst W; rw /= in Em; rw -Em in Hpl.
      apply: (IH [] _ _ Hpl); have := need_ge (a :: A'); move: Hn; rw /= => *; lia.
    * exfalso; case: Em => El0 _; subst m0 W.
      case: Hsh => [[n0 Ew]|].
      -- move: Ew => /= [_]; case: (A') => [|a' A''] /=; first by case.
         by case=> _ /(f_equal (@length _)); rw length_app /=; lia.
      -- by rw /= forallb_app /= => /andP [_].
Qed.

End Match.

(** [pend_core] proves that the pending arguments are on the stack
    ([pending], [rpend]), or an arithmetic consequence, from the matching
    relations and the shapes of the stack in the context. *)
Ltac regs_in H :=
  unfold pending, rpend in H;
  cbn [regs_of at_pc set_accu set_sp set_store r_sp r_accu r_env r_extra r_store
       st_pc st_sp st_accu st_env st_extra st_store frame length app] in H.
Ltac pend_subst :=
  repeat match goal with
  | R := _ : regs |- _ => subst R
  | s := _ : list _ |- _ => subst s
  end.
Ltac pend_core :=
  pend_subst;
  try match goal with
  | |- pending ?off ?s => let s' := eval hnf in s in change (pending off s')
  end;
  repeat match goal with
  | H : matchk _ _ _ _ _ _ _ |- _ =>
      let H' := fresh in
      pose proof (matchk_pending _ _ _ _ _ _ _ H) as H'; regs_in H';
      apply matchk_rpend in H
  | H : rpend _ _ |- _ => regs_in H
  | H : r_sp _ = _ |- _ => apply (f_equal (@length _)) in H; regs_in H
  | H : r_extra _ = _ |- _ => progress regs_in H
  end;
  unfold pending, rpend;
  cbn [regs_of at_pc set_accu set_sp set_store r_sp r_accu r_env r_extra r_store
       st_pc st_sp st_accu st_env st_extra st_store frame length app];
  repeat match goal with
  | H : context [length (?l ++ ?l')] |- _ => rw (length_app l l') in H
  | H : context [length (map ?f ?l)] |- _ => rw (length_map f l) in H
  | |- context [length (_ :: _)] => cbn [length]
  | |- context [length (?l ++ ?l')] => rw (length_app l l')
  | |- context [length (map ?f ?l)] => rw (length_map f l)
  end; lia.

(** Every item has a non-negative size; an instruction other than a label
    emits at least one word. *)
Lemma isize_nonneg w : (0 <= isize w)%Z.
Proof.
elim: w => [|it w IH]; first done.
have : (0 <= item_size it)%Z by case: it => * /=; lia.
rw [isize _]/=. lia.
Qed.

Lemma step1_size i k : (forall x, i <> Klabel x) -> (1 <= isize (step1 (i :: k)).1)%Z.
Proof.
have Hdef : ~~ (match i with Kpush | Kpop _ | Kpushfields _ => true | _ => false end) ->
    step1 (i :: k) = (emit_instr i, k) by case: i.
case Hi: (match i with Kpush | Kpop _ | Kpushfields _ => true | _ => false end).
- move=> _. case: i Hi {Hdef} => // [_|n _|n _].
  + case: k => [|i k]; first by cbn; lia.
    case: i => *; cbn [step1]; try (cbn; lia).
    * case: push_acc_chain => nb c'. by repeat (case: ifP => _); cbn; lia.
    * case: push_envacc_chain => nb c'. by repeat (case: ifP => _); cbn; lia.
    * by repeat (case: ifP => _); cbn; lia.
    * match goal with c : structured_constant |- _ => case: c => * end;
        by repeat (case: ifP => _); cbn; lia.
  + case: k => [|i k]; first by cbn; lia.
    by case: i => *; cbn; lia.
  + case: n => [|[|n]]; cbn [step1]; try case: (is_accu_dead k); cbn; lia.
- move=> Hl. rw Hdef ?Hi //. case: i Hi Hl {Hdef}.
  all: try (move=> *; cbn [fst emit_instr]; repeat (case: ifP => _); cbn; lia).
  all: try (case=> *; cbn [fst emit_instr]; repeat (case: ifP => _); cbn; lia).
  all: try (move=> x _ H; by case: (H x)).
  all: move=> *; cbn [fst emit_instr]; rw !isize_app.
  all: repeat match goal with |- context [isize (out_table ?a ?k)] =>
         have := isize_nonneg (out_table a k); generalize (isize (out_table a k)) => ? end.
  all: cbn [isize item_size Zn]; lia.
Qed.
