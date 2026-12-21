(** * The static conditions [l2_instr] at instruction boundaries

    [l2_instr] (Refine/Progress.v) mixes two kinds of conditions:
    - static ones, on the operands of the instruction at [p]; they hold at
      the instruction boundaries of compiled code (Machine/CodeBound.v,
      Compile/Static.v): [lcheck] gives the signs of the operands and the
      positions of the labels (instruction boundaries, hence inside the
      code), and [prog_small] the size bounds of the C [int] arithmetic;
    - dynamic ones, on the state ([l2_dyn]).

    [l2_instr_bound]: at a boundary [p] where L2 makes a step, [l2_dyn]
    implies [l2_instr].

    [prog_small]: every word of the code is below [2^29] in absolute value
    (the C computes e.g. [2 + nvars] for CLOSURE, [first + size] for
    PUSHACCMANY, [nfuncs * 3 + nvars] for CLOSUREREC in an [int]). It
    bounds the operands of compiled code: numbers of free variables,
    arguments, stack slots, label offsets (the code is shorter than [2^29]
    words) and SWITCH sizes ([256 * nconst + nblock]: fewer than [2^21]
    constant constructors). Like [prog_int32], which it implies, it is
    checked by computation on a given program. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list.
From VMC.Machine Require Import Opcodes Values CodeBound.
From VMC.Machine Require Machine StackCheck Dyn.
From VMC.Repr Require Import Model.
From VMC.Refine Require Import Repr Sim Progress.
Local Open Scope Z_scope.

Definition prog_small (prog : list Z) : Prop := Forall (λ w, - 2 ^ 29 ≤ w < 2 ^ 29) prog.

Lemma prog_small_int32 prog : prog_small prog → Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
Proof. move=> H. apply: (Forall_impl _ _ _ H) => w. lia. Qed.

(** The dynamic conditions of [l2_instr]. *)
Definition l2_dyn (prog : list Z) (op : opcode) (p : Z) (s : M.state) : Prop :=
  let pc := p + 1 in
  match op with
  | SWITCH => ∀ t, M.st_accu s ≠ Vblock t []
  | PUSHFIELDS | GETFIELD0 | GETFIELD1 | GETFIELD => ∀ cps env i, M.st_accu s ≠ Vinfix cps env i
  | RESTART => ∀ cp info fvs, M.st_env s = Vclos cp info fvs →
      Z.of_nat (length fvs) + 2 ≤ 2 ^ 31
  | MAKESWITCHBLOCK =>
      (∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
         (∀ t, atom ≠ Vblock t []) ∧ (∀ cps env i, atom ≠ Vinfix cps env i) ∧
         ∀ t, tag_of atom = Some t → 0 ≤ t < 256) ∧
      (∀ cps env i, M.st_accu s ≠ Vinfix cps env i)
  | PROJ =>
      (M.is_accu (M.st_accu s) = true →
       ∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
         (∀ t, atom ≠ Vblock t []) ∧ (∀ cps env i, atom ≠ Vinfix cps env i) ∧
         ∀ t, tag_of atom = Some t → 0 ≤ t < 256) ∧
      (∀ cps env i, M.st_accu s ≠ Vinfix cps env i) ∧
      (∀ t, tag_of (M.st_accu s) = Some t → 0 ≤ t < 256)
  | GRABREC =>
      (∀ ofs, field (M.st_env s) 1 = Some (Vint ofs) → - 2 ^ 31 + 2 ≤ imm_of_int ofs < 2 ^ 31) ∧
      (∀ rp v, operand prog pc = Some rp → 0 ≤ rp → rp ≤ Z.of_nat (M.st_extra s) →
         M.nth_val (M.st_sp s) (Z.to_nat rp) = Some v →
         (∃ n, v = Vint n) ∨ (∃ t f fs, v = Vblock t (f :: fs) ∧ 0 ≤ t < 256) ∨
         (∃ cp info env, v = Vclos cp info env))
  | _ => True
  end.

Section bound.
Context (prog : list Z) (gd : list value) (B : Z → bool).
Hypothesis Hc : ∀ q, B q = true → lcheck B gd prog q.
Hypothesis Hr : ∀ q, B q = true → 0 ≤ q ≤ Z.of_nat (length prog).
Hypothesis Hs : prog_small prog.

Lemma small_op q w : operand prog q = Some w → - 2 ^ 29 ≤ w < 2 ^ 29.
Proof.
rw /operand. case_bool_decide; last done. move=> Hl.
by have := proj1 (Forall_lookup _ _) Hs _ _ Hl.
Qed.

Lemma small_fetch q w : M.fetch prog q = Some w → - 2 ^ 29 ≤ w < 2 ^ 29.
Proof. rw fetch_operand. exact: small_op. Qed.

Lemma count_op q k w : M.fetch_count prog q = Some k → operand prog q = Some w → w = Z.of_nat k.
Proof.
rw /M.fetch_count fetch_operand => + Hw. rw Hw /=. case: Z.ltb_spec => // ? [<-]. lia.
Qed.

Lemma fetch_op q w w' : M.fetch prog q = Some w → operand prog q = Some w' → w' = w.
Proof. rw fetch_operand => -> [] //. Qed.

Lemma fetch_labels_in org k n ls :
  M.fetch_labels prog org k n = Some ls → ∀ j, (j < n)%nat →
  ∃ ofs, M.fetch prog (org + Z.of_nat (k + j)) = Some ofs ∧ ls !! j = Some (org + ofs).
Proof.
elim: n k ls => [|n IH] k ls /=; first lia.
case E: M.fetch => [ofs|] //. case E': M.fetch_labels => [ls'|] // [<-] [|j] Hj.
- exists ofs. by rw Nat.add_0_r.
- case: (IH _ _ E' j ltac:(lia)) => ofs' [H1 H2]. exists ofs'. by rw -Nat.add_succ_comm.
Qed.

Lemma lbl_at_fetch org j ofs :
  M.fetch prog (org + Z.of_nat j) = Some ofs → lbl_at prog org j = org + ofs.
Proof.
rw fetch_operand /operand /lbl_at. case_bool_decide; last done. move=> Hl.
by rw (list_lookup_total_alt prog) Hl.
Qed.

Lemma rangeB q : B q = true → 0 ≤ q ≤ Z.of_nat (length prog).
Proof. exact: Hr. Qed.

Local Ltac boundw :=
  repeat match goal with
  | H : operand prog _ = Some _ |- _ => have := small_op _ _ H; clear H
  | H : M.fetch prog _ = Some _ |- _ => have := small_fetch _ _ H; clear H
  end; lia.

Lemma l2_instr_bound op p s :
  M.st_pc s = Cpos p → B p = true → operand prog p = Some (Z.of_nat (opcode_number op)) →
  (∃ o, M.step prog gd s = Some o) → l2_dyn prog op p s → l2_instr prog gd op p s.
Proof.
move=> Hpc Hp Hop [o Hst] Hdyn.
have Hf : M.fetch prog p = Some (Z.of_nat (opcode_number op)) by rw fetch_operand.
move: Hst. rw /M.step Hpc. case Hd: M.decode => [[i p']|] // _.
have := Hc _ Hp. rw /lcheck Hd => Hl.
move: Hd Hl Hdyn. rw /M.decode Hf StackCheck.opcode_of_word_number'.
case: op {Hop Hf}; rw /l2_instr /l2_dyn; cbn beta iota zeta; try (by move=> _ _ ?); try by move=> *.
- (* PUSHACC *)
  case E: M.fetch_count => [n|] // [<- _] [Hn _] _ n' Hn'. rw (count_op _ _ _ E Hn'). lia.
- (* PUSHACCMANY *)
  move=> _ _ _ first size H1 H2. boundw.
- (* ENVACC *)
  move=> _ _ _ n Hn. boundw.
- (* PUSHENVACC *)
  move=> _ _ _ n Hn. boundw.
- (* PUSHENVACCMANY *)
  move=> _ _ _ first size H1 H2. boundw.
- (* PUSH_RETADDR *)
  case E: M.fetch => [ofs|] // [<- _] [_ Hra] _ ofs' Hofs. rw (fetch_op _ _ _ E Hofs).
  have := rangeB _ Hra. lia.
- (* GRAB *)
  case E: M.fetch => [w|] // [<- _]. rw /M.grab_instr. by case: Z.ltb => /= -[Hq _] _; lia.
- (* GRABREC *)
  case E: M.fetch_count => [rp|] // [<- <-] [Hq [_ [H1 _]]] [Hd1 Hd2].
  split; first lia. split; first by have := rangeB _ H1; lia.
  split; first by move=> rp' Hrp; boundw.
  by split.
- (* CLOSURE *)
  case E1: M.fetch_count => [nv|] //. case E2: M.fetch => [ofs|] // [<- _] [_ Hlbl] _.
  move=> nvars ofs' Hnv Hofs. rw (fetch_op _ _ _ E2 Hofs). split; first by boundw.
  have := rangeB _ Hlbl. lia.
- (* CLOSUREREC *)
  case E1: M.fetch_count => [nf|] //. case E2: M.fetch_count => [nv|] //.
  case E3: M.fetch_count => [st|] //. case E4: M.fetch_labels => [tl|] //.
  case E5: M.fetch_labels => [ls|] // [<- _] [_ [Htl Hls]] _.
  move=> nf' nv' st' H1 H2 H3. have Enf := count_op _ _ _ E1 H1. subst nf'.
  rw Nat2Z.id. split; first by have := small_op _ _ H1; have := small_op _ _ H2; lia.
  move=> j Hj.
  have [o1 [F1 L1]] := fetch_labels_in _ _ _ _ E4 j Hj.
  have [o2 [F2 L2]] := fetch_labels_in _ _ _ _ E5 j Hj.
  rw Nat.add_0_l in F1 F2.
  rw (lbl_at_fetch _ _ _ F1) (lbl_at_fetch _ _ _ F2).
  have Hb1 : B (p + 1 + 3 + o1) = true.
  { move/forallb_forall: Htl. apply. apply/list_elem_of_In. exact: list_elem_of_lookup_2 L1. }
  have Hb2 : B (p + 1 + 3 + Z.of_nat nf + o2) = true.
  { move/forallb_forall: Hls. apply. apply/list_elem_of_In. exact: list_elem_of_lookup_2 L2. }
  have := rangeB _ Hb1. have := rangeB _ Hb2. lia.
- (* OFFSETCLOSURE *)
  move=> _ _ _ n Hn. boundw.
- (* PUSHOFFSETCLOSURE *)
  move=> _ _ _ n Hn. boundw.
- (* SWITCH *)
  case E: M.fetch => [w|] // [<- _] [_ [_ [Hw _]]] Hdyn. split; last exact: Hdyn. move=> sizes Hsz.
  apply: Hw. by rw -Hsz -fetch_operand.
- (* PUSHFIELDS *)
  case E: M.fetch_count => [n|] // [<- _] [Hn _] Hdyn. split; last exact: Hdyn. move=> n' Hn'.
  rw (count_op _ _ _ E Hn'). lia.
- (* ENSURESTACKCAPACITY *)
  case E: M.fetch => [n|] // [<- _] [Hn _] _ n' Hn'. by rw (fetch_op _ _ _ E Hn').
- (* CONSTINT *)
  case E: M.fetch => [n|] // [<- _] [Hn _] _ n' Hn'. by rw (fetch_op _ _ _ E Hn').
- (* PUSHCONSTINT *)
  case E: M.fetch => [n|] // [<- _] [Hn _] _ n' Hn'. by rw (fetch_op _ _ _ E Hn').
- (* MAKESWITCHBLOCK *)
  case E1: M.fetch => [tofs|] //. case E2: M.fetch => [sofs|] //.
  case E3: M.fetch_count => [an|] //. case E4: M.fetch_count => [sz|] // [<- _] [_ [Ht [Hsw Han]]] [Hd1 Hd2].
  split; last by (split; [exact: Hd1 | split; [exact: Hd2 | by move=> an' [<-]]]).
  move=> tofs' sofs' sz' H1 H2 H4. rw (fetch_op _ _ _ E1 H1) (fetch_op _ _ _ E2 H2).
  have := rangeB _ Ht. have := rangeB _ Hsw. have := small_op _ _ H4. lia.
- (* MAKEACCU: excluded by [lcheck], never emitted by the compiler *)
  by case: M.fetch_count => // ? [<- _] [].
Qed.
End bound.

(** ** The dynamic conditions from [Dyn.dyn]

    The simulation (Compile/Sim.v) gives [Dyn.dyn] on the states of the
    runs of compiled code; [prog_small] turns its bounds by code words
    (RESTART's environment, GRABREC's number of functions) into the
    [int] bounds of [l2_dyn]. *)
Section dyn.
Context (prog : list Z) (gd : list value).
Hypothesis Hs : prog_small prog.

Lemma small_fetch' q w : M.fetch prog q = Some w → - 2 ^ 29 ≤ w < 2 ^ 29.
Proof.
rw fetch_operand /operand. case_bool_decide; last done. move=> Hl.
by have := proj1 (Forall_lookup _ _) Hs _ _ Hl.
Qed.

Lemma rec_field_info n e j :
  (j < n)%nat → rec_field n e (3 * j + 1) = Some (Vint (int_of_nat ((n - j) * 3 - 1))).
Proof.
move=> Hj. rw /rec_field.
have -> : (3 * j + 1 <? 3 * n - 1)%nat = true by apply/Nat.ltb_lt; lia.
have E3 : (3 * j + 1 = 1 + j * 3)%nat by lia.
have Em : Nat.modulo (3 * j + 1) 3 = 1%nat by rw E3 Nat.Div0.mod_add.
have Ed : Nat.div (3 * j + 1) 3 = j by rw E3 Nat.div_add.

by rw Em Ed.
Qed.

Lemma l2_dyn_bound op p s :
  M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
  (∃ o, M.step prog gd s = Some o) → Dyn.dyn prog s → l2_dyn prog op p s.
Proof.
move=> Hpc Hop [o Hst] Hdyn.
have Hf : M.fetch prog p = Some (Z.of_nat (opcode_number op)) by rw fetch_operand.
move: Hst. rw /M.step Hpc. case Hd: M.decode => [[i p']|] // _.
have := Hdyn i p'. rw Hpc => /(_ Hd) Hdi.
move: Hd Hdi. rw /M.decode Hf StackCheck.opcode_of_word_number'.
case: op {Hop Hf}; rw /l2_dyn; cbn beta iota zeta; try by move=> *.
(* SWITCH, PUSHFIELDS, GETFIELD0/1, GETFIELD, MAKESWITCHBLOCK: the same condition *)
all: try (repeat (case: M.fetch_count => [?|] //=); repeat (case: M.fetch => [?|] //=);
          by move=> [<- _] H).
(* MAKESWITCHBLOCK, PROJ: the conditions of [Dyn.dyn_instr], without its
   bound on the arguments of a forced cofixpoint ([Dyn.co_args_code]) *)
all: try (repeat (case: M.fetch_count => [?|] //=); repeat (case: M.fetch => [?|] //=);
          move=> [<- _] /= [H1 [H2 H3]]; split=> //; split=> //; by case: H3).
- (* RESTART *)
  move=> [<- <-] /= H cp info fvs Ee. case: (H _ _ _ Ee) => [Hle|[w [Hw Hle]]]; first lia.
  have := small_fetch' _ _ Hw. lia.
- (* GRABREC *)
  case E: M.fetch_count => [n|] // [<- _] /= [[cps [e [j [q [Ee [Hj Hq]]]]]] Hsh].
  split.
  + move=> ofs. rw Ee /= rec_field_info // => -[<-].
    have := small_fetch' _ _ Hq => Hb. rw imm_of_int_nat; lia.
  + move=> rp v Hrp Hr0 Hrx Hv.
    have Hn : rp = Z.of_nat n.
    { move: E. rw /M.fetch_count fetch_operand Hrp /=. case: Z.ltb_spec => // ? [<-]. lia. }
    subst rp. apply: Hsh; first lia. by rw Nat2Z.id in Hv.
Qed.
End dyn.
