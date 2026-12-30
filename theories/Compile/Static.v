(** * Instruction boundaries of compiled programs

    The positions where the instructions of [compile_program ge lam] start
    ([bset]) pass the local check of Machine/CodeBound.v ([lcheck]): every
    successor, label and closure entry of an instruction of the program is
    the start of an instruction (or the end of the code), and the operands
    have the signs the C handlers need. With [CodeBound.binv_star], every
    reachable state runs an instruction the compiler emitted.

    The emitted code is a sequence of windows ([wins]: the iterations of
    [emit], Compile/SimEmit.v's [step1]), one machine instruction or one
    label definition each. Inside function bodies ([StaticSyn.kok]
    instructions) every window is checked on its own ([step1_lcheck]); the
    function headers (RESTART; label; GRAB, label; GRABREC 0; RESTART,
    RESTART; label; GRABREC; RESTART; GRAB, [StaticSyn.hdr_ok]) give GRAB
    and GRABREC the RESTART before or after them, and their position is not
    0 since the main code comes first and is not empty
    ([SimCompile.compile_lam_head]). Labels are resolved by [assoc_label],
    which returns the position of a definition, a window start, or [0].

    The code after the program ([Emit.static_code]: the POP n; STOP
    fragments, the MAKEACCU fragments and ACCUMULATE) is checked by
    decoding it ([static_lcheck]). The MAKEACCU fragments are not in
    [bset]: no instruction of the image leads to them, and [lcheck] with an
    atom table of length [0] rejects MAKEACCU. [compiled_msb_saved]: it has a fragment for the size
    of every MAKESWITCHBLOCK of the image. *)
From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Machine Require Import Opcodes Values Machine CodeBound.
From VMC.Spec Require Import PrimOps.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile SimLabels SimProgram StaticSyn.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
Import ListNotations.

Open Scope nat_scope.

(** ** Windows *)

Fixpoint wins (f : nat) (l : bytecodes) : list (list item) :=
  match f with
  | O => []
  | S f => if l is [] then [] else (step1 l).1 :: wins f (step1 l).2
  end.

Definition wins_code (l : bytecodes) : list (list item) := wins (2 * #|l| + 1) l.

Lemma emit_wins f l : emit f l = concat (wins f l).
Proof.
elim: f l => [|f IH] l //. rw emit_S /=.
case: l => [|i l] /=; first by rw emit_nil.
by rw IH.
Qed.

Lemma emit_code_wins l : emit_code l = concat (wins_code l).
Proof. exact: emit_wins. Qed.

Lemma wins_fuel l f1 f2 : need l <= f1 -> need l <= f2 -> wins f1 l = wins f2 l.
Proof.
elim: f1 l f2 => [|f1 IH] l [|f2] H1 H2.
- done.
- by move: H1; rw /need; case: l {H2} => [|[]] ? /=; lia.
- by move: H2; rw /need; case: l {H1} => [|[]] ? /=; lia.
- destruct l as [|i l]; first done.
  have Hn := need_step1 (i :: l) ltac:(discriminate).
  have E : forall f, wins (S f) (i :: l) = (step1 (i :: l)).1 :: wins f (step1 (i :: l)).2 by [].
  rw !E (IH _ f2) //; lia.
Qed.

Lemma wins_code_step l : l <> [] -> wins_code l = (step1 l).1 :: wins_code (step1 l).2.
Proof.
case: l => [//|i l] _. have Hn := need_step1 (i :: l) ltac:(discriminate).
rw /wins_code.
have -> : 2 * #|i :: l| + 1 = S (2 * #|i :: l|) by simpl; lia.
have E : forall f, wins (S f) (i :: l) = (step1 (i :: l)).1 :: wins f (step1 (i :: l)).2 by [].
rw E. congr (_ :: _). apply: wins_fuel; last exact: need_le.
have := need_le (i :: l). lia.
Qed.

Lemma wins_code_nil : wins_code [] = [].
Proof. done. Qed.

(** A property of the instructions, true of PUSH, stays true of the code
    after a window. *)
Lemma Forall_step1 (Q : instruction -> Prop) l :
  Q Kpush -> Forall Q l -> Forall Q (step1 l).2.
Proof.
move=> HQ Hk. case: (step1_cases l) => [[c [El [_ ->]]]|[[_ ->] //|[W [El _]]]].
- subst l. move: Hk => /Forall_cons_iff [_ Hk]. by constructor.
- move: Hk. rw {1}El => /Forall_app [_ Hk]. exact: Hk.
Qed.

Lemma in_wins_Forall (Q : instruction -> Prop) l w : Q Kpush -> Forall Q l -> In w (wins_code l) ->
  exists l', l' <> [] /\ Forall Q l' /\ w = (step1 l').1.
Proof.
move=> HQ; rw /wins_code. move: (2 * #|l| + 1) => f. elim: f l => [|f IH] l //= Hk.
case: l Hk => [//|i l] Hk /= [<-|Hin].
- by exists (i :: l).
- exact: IH (Forall_step1 Q _ HQ Hk) Hin.
Qed.

Lemma in_wins_kok l w : Forall (fun i => kok i) l -> In w (wins_code l) ->
  exists l', l' <> [] /\ Forall (fun i => kok i) l' /\ w = (step1 l').1.
Proof. exact: in_wins_Forall. Qed.

(** The positions where the windows [W] placed from [q] start, and the end. *)
Fixpoint starts (q : Z) (W : list (list item)) : list Z :=
  match W with
  | [] => [q]
  | w :: W => q :: starts (q + isize w) W
  end.

Lemma starts_head q W : In q (starts q W).
Proof. by case: W => [|w W] /=; left. Qed.

Lemma in_starts_app q W1 W2 x :
  In x (starts q (W1 ++ W2)) <-> In x (starts q W1) \/ In x (starts (q + isize (concat W1)) W2).
Proof.
elim: W1 q => [|w W1 IH] q /=.
- rw Z.add_0_r. split; [by right|case=> // [[<-|//]]]. exact: starts_head.
- rw IH isize_app Z.add_assoc. tauto.
Qed.

Lemma wc_cons I k : step1 (I :: k) = (emit_instr I, k) ->
  wins_code (I :: k) = emit_instr I :: wins_code k /\ emit_code (I :: k) = emit_instr I ++ emit_code k.
Proof.
move=> E. split; first by rw wins_code_step // E.
by rw emit_code_step E.
Qed.

(** ** The local check of a window *)

Section Win.
Variables (ge : glob_env) (c : code) (gd : list value) (lpos : label -> Z).
Variable (B : Z -> bool).
Hypothesis HBl : forall l, B (lpos l).
#[local] Abbreviation placed := (placed ge c gd lpos).

Local Arguments fetch : simpl never.
Local Arguments fetch_count : simpl never.

Local Ltac dec :=
  repeat match goal with
  | H : SimEmit.placed _ _ _ _ _ (_ :: _) |- _ => cbn [SimEmit.placed Zn] in H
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

Lemma decode_pushaccmany n nb q :
  placed q [Word (op PUSHACCMANY); Zn n; Zn nb] ->
  decode c (Cpos q) = Some (Ipushaccmany n nb, (q + 3)%Z).
Proof.
move=> Hi. dec. have H0 : forall k, (Z.of_nat k <? 0)%Z = false by move=> k; apply/Z.ltb_ge; lia.
rw ?H0 ?Nat2Z.id; do 2 f_equal; lia.
Qed.

Lemma decode_pushenvaccmany n nb q :
  placed q [Word (op PUSHENVACCMANY); Zn n; Zn nb] ->
  decode c (Cpos q) = Some (Ipushenvaccmany n nb, (q + 3)%Z).
Proof.
move=> Hi. dec. have H0 : forall k, (Z.of_nat k <? 0)%Z = false by move=> k; apply/Z.ltb_ge; lia.
rw ?H0 ?Nat2Z.id; do 2 f_equal; lia.
Qed.

Lemma lcheck_succ q d p :
  decode c (Cpos q) = Some (d, p) -> B p ->
  match d with
  | Iapply _ | Iappterm _ _ | Ireturn _ | Iaccumulate | Istop | Iswitch _ _ | Ibranch _
  | Ipushacc _ | Ipushfields _ | Iclosure _ _ | Ipush_retaddr _ | Igrab _ | Igrabneg _
  | Iclosurerec _ _ _ _ | Iclosurecofix _ _ _ _ | Imakeswitchblock _ _ _ _ | Igrabrec _
  | Iconst _ | Ipushconst _ | Iensurestackcapacity _ | Imakeaccu _ | Icamlcall _ _ _ => False
  | _ => True
  end -> lcheck B 0 gd c q.
Proof.
move=> Hd Hp. rw /lcheck Hd. by case: d {Hd}. Qed.

(** [CHECKCAMLCALL*] passes the check of the code. *)
Lemma emit_instr_lcheck_camlprim o l q rest :
  placed q (emit_instr (Kcamlprim o l) ++ rest) ->
  B (q + isize (emit_instr (Kcamlprim o l))) -> lcheck B 0 gd c q.
Proof using HBl.
move=> /SimEmit.placed_app [Hp _] HB.
have [id [_ Hd]] := decode_camlcall ge c gd lpos o l q Hp.
by move: HB; rw /lcheck Hd /= => HB; split; [|exact: HBl].
Qed.

Lemma emit_instr_lcheck i q rest :
  kok i -> (forall x, i <> Klabel x) -> placed q (emit_instr i ++ rest) ->
  B (q + isize (emit_instr i)) -> lcheck B 0 gd c q.
Proof.
move=> Hk Hl Hp HB.
case Ei: i Hk Hl Hp HB => [x|n|n||n|x|n|n|n m|n|||n|n|x n|n|nf init lt lb|nf init lt lb|cst|n t|tl sl a sz|tc tb|n|n|n||n|n|u|kn|po kn|l|o l|];
  move=> Hk Hl Hp HB; try discriminate Hk.
all: try by case: (Hl x).
all: try (match goal with Hp : SimEmit.placed _ _ _ _ _ (emit_instr ?I ++ _) |- _ =>
            have [Hd _] := decode_instr ge c gd lpos I _ q rest erefl Hk Hp end;
          by move: HB; rw /lcheck Hd /= => HB; repeat split; rw ?HBl; try lia).
- (* Kclosurerec *)
  have Hlen : #|lt| = #|lb| by apply/Nat.eqb_eq.
  have [Hd _] := decode_closurerec ge c gd lpos nf init lt lb q rest Hlen Hp.
  rw /lcheck Hd. split=> //. split; apply/forallb_forall => p /in_map_iff [l [<- _]]; exact: HBl.
- (* Kclosurecofix *)
  have Hlen : #|lt| = #|lb| by apply/Nat.eqb_eq.
  have [Hd _] := decode_closurecofix ge c gd lpos nf init lt lb q rest Hlen Hp.
  rw /lcheck Hd. split=> //. split; apply/forallb_forall => p /in_map_iff [l [<- _]]; exact: HBl.
- (* Kconst *)
  case: cst Ei Hk Hl Hp HB => [k|s|ind|v|ui|uu|bs] Ei Hk Hl Hp HB; last 6 first.
  all: try (move: Hp HB; cbn [emit_instr] => /placed_app [Hp _] HB;
             have [id [_ Hd]] := decode_getglobal ge c gd lpos _ q Hp; by rw /lcheck Hd).
  case Hi: (is_immed k).
  + have Hok : instr_ok (Kconst (Const_b0 k)) by rw /= Hi.
    have [Hd _] := decode_instr ge c gd lpos (Kconst (Const_b0 k)) _ q rest erefl Hok Hp.
    rw /lcheck Hd. split=> //. lia.
  + move: Hp HB. cbn [emit_instr]. rw Hi => /placed_app [Hp _] HB.
    have [id [_ Hd]] := decode_getglobal ge c gd lpos _ q Hp. by rw /lcheck Hd.
- (* Kmakeswitchblock *)
  have [id [Hid [Hd _]]] := decode_msb ge c gd lpos tl sl a sz q rest Hp.
  rw /lcheck Hd. split=> //. split=> //. split=> //. by move=> a'; rw Hid => -[<-].
- (* Kswitch *)
  move: Hk => /andP [/Nat.ltb_lt Hb /Z.ltb_lt Hc].
  have [Hd [Htc [Htb _]]] := decode_switch ge c gd lpos tc tb q rest ltac:(lia) Hc Hp.
  rw /lcheck Hd. split; first lia. split; first lia. split.
  + move: Hp => /placed_app [Hi _]. move: Hi. cbn [emit_instr app SimEmit.placed] => -[_ [H1 _]] w.
    have Hpos : (0 <= Z.of_nat #|tb| + 256 * Z.of_nat #|tc|)%Z by lia.
    move=> Hw. rw H1 in Hw. injection Hw as Hw. rw -Hw. exact: Hpos.
  + move=> j ofs Hj Hf.
    case: (Z.lt_ge_cases j (Z.of_nat #|tc|)) => Hjc.
    * have [l0 Hl0] : exists l0, nth_error tc (Z.to_nat j) = Some l0.
      { case E: nth_error => [l0|]; first by exists l0. move/nth_error_None: E. lia. }
      move: (Htc _ _ Hl0). rw Z2Nat.id; first lia. rw Hf => -[->].
      rw (_ : (q + 2 + (lpos l0 - (q + 2)) = lpos l0)%Z); first lia. exact: HBl.
    * have [l0 Hl0] : exists l0, nth_error tb (Z.to_nat j - #|tc|) = Some l0.
      { case E: nth_error => [l0|]; first by exists l0. move/nth_error_None: E. lia. }
      move: (Htb _ _ Hl0). rw (_ : #|tc| + (Z.to_nat j - #|tc|) = Z.to_nat j); first lia.
      rw Z2Nat.id; first lia. rw Hf => -[->].
      rw (_ : (q + 2 + (lpos l0 - (q + 2)) = lpos l0)%Z); first lia. exact: HBl.
- (* Kpushfields *)
  have [Hd _] := decode_instr ge c gd lpos (Kpushfields n) _ q rest erefl erefl Hp.
  move: Hk => /Nat.leb_le Hk. rw /lcheck Hd. by split.
- (* Ksubstinstance *)
  move: Hp HB; cbn [emit_instr] => /placed_app [Hp _] HB.
  have [id [_ Hd]] := decode_substinstance ge c gd lpos _ q Hp. by rw /lcheck Hd.
- (* Kgetglobal *)
  move: Hp HB; cbn [emit_instr] => /placed_app [Hp _] HB.
  have [id [_ Hd]] := decode_getglobal ge c gd lpos _ q Hp. by rw /lcheck Hd.
- (* Kprim *)
  move: Hp HB; cbn [emit_instr] => /placed_app [Hp _] HB.
  case Hi: (prim_imm2 po).
  + have [id [_ Hd]] := decode_checkint63 ge c gd lpos po _ q Hi Hp. by rw /lcheck Hd.
  + have [id [_ Hd]] := decode_checkint63g ge c gd lpos po _ q (negbT Hi) Hp. by rw /lcheck Hd.
- exact: emit_instr_lcheck_camlprim Hp HB.
Qed.

Lemma lcheck_of_decode q d p :
  decode c (Cpos q) = Some (d, p) -> B p ->
  (if d is Ipushacc n then (1 <= n)%nat else True) ->
  (if d is Ipushconst n then (0 <= n)%Z else True) ->
  match d with
  | Iacc _ | Ipush | Ipushacc _ | Ipushaccmany _ _ | Ipushenvacc _ | Ipushenvaccmany _ _
  | Ipushoffsetclosure _ | Ipushconst _ | Ipushgetglobal _ => true
  | _ => false
  end ->
  lcheck B 0 gd c q.
Proof. move=> Hd Hp H1 H2. rw /lcheck Hd. by case: d {Hd} H1 H2. Qed.

Lemma step1_lcheck l q rest :
  Forall (fun i => kok i) l -> l <> [] ->
  placed q ((step1 l).1 ++ rest) -> B (q + isize (step1 l).1) ->
  (exists x, (step1 l).1 = [Ldef x]) \/ lcheck B 0 gd c q.
Proof.
case: l => [//|i l] /Forall_cons_iff [Hi Hl] _.
have Hdef : ~~ (match i with Kpush | Kpop _ | Kpushfields _ => true | _ => false end) ->
    step1 (i :: l) = (emit_instr i, l) by case: i {Hi}.
have Hemit : forall J, kok J -> (forall x, J <> Klabel x) ->
    placed q (emit_instr J ++ rest) -> B (q + isize (emit_instr J)) -> lcheck B 0 gd c q.
{ move=> J HJ HJl Hp HB. exact: emit_instr_lcheck HJ HJl Hp HB. }
case Hc: (match i with Kpush | Kpop _ | Kpushfields _ => true | _ => false end); last first.
{ rw Hdef ?Hc //=. case: i Hi {Hc Hdef} => [x|?|?||?|?|?|?|? ?|?|||?|?|? ?|?|? ? ? ?|? ? ? ?|?|? ?|? ? ? ?|? ?|?|?|?||?|?|?|?|? ?|?|? ?|] Hi;
    try by left; exists x.
  all: try discriminate Hi.
  all: move=> Hp HB; right; refine (Hemit _ Hi _ Hp HB); move=> x0 E; discriminate E. }
case: i Hi Hc {Hdef} => // [_|n _|n Hi] _.
- (* Kpush *)
  case: l Hl => [|i l] Hl.
  { move=> Hp HB. right. exact: (Hemit Kpush). }
  case: i Hl => [x|n|n||n|x|n|n|n m|n|||n|n|x n|n|nf init lt lb|nf init lt lb|cst|n t|tl sl a sz|tc tb|n|n|n||n|n|u|kn|po kn|l0|o l0|] Hl;
    try by move=> Hp HB; right; exact: (Hemit Kpush).
  + (* Kacc *)
    rw /=. case: push_acc_chain => nb c'. case: (_ || _) => Hp HB; right.
    * apply: (lcheck_of_decode _ _ _ (decode_pushaccmany _ _ q (proj1 (placed_app _ _ _ _ _ _ _) Hp).1)) => //.
    * case: n Hp HB {Hl} => [|n] Hp HB; first exact: (Hemit Kpush).
      move: Hp => /placed_app [Hp _].
      apply: (lcheck_of_decode _ _ _ (decode_pushacc_win ge c gd lpos (S n) q ltac:(lia) Hp)) => //=.
      lia.
  + (* Kenvacc *)
    rw /=. case: push_envacc_chain => nb c'. case: (_ || _) => Hp HB; right.
    * apply: (lcheck_of_decode _ _ _ (decode_pushenvaccmany _ _ q (proj1 (placed_app _ _ _ _ _ _ _) Hp).1)) => //.
    * move: Hp => /placed_app [Hp _].
      exact: (lcheck_of_decode _ _ _ (decode_pushenvacc_win ge c gd lpos n q Hp)).
  + (* Koffsetclosure *)
    move=> /= /placed_app [Hp _] HB; right.
    exact: (lcheck_of_decode _ _ _ (decode_pushoffsetclosure_win ge c gd lpos n q Hp)).
  + (* Kconst *)
    move=> /= /placed_app [Hp _] HB; right.
    case: cst Hp HB {Hl} => [k|s|ind|v|ui|uu|bs] Hp HB; last 5 first.
    all: try (have [id [_ Hd]] := decode_pushgetglobal ge c gd lpos _ q Hp;
              exact: (lcheck_of_decode _ _ _ Hd)).
    case Hk: (is_immed k) Hp HB => Hp HB.
    * have := decode_pushconst_win ge c gd lpos k q Hk. rw Hk => /(_ Hp) Hd.
      apply: (lcheck_of_decode _ _ _ Hd) => //=. lia.
    * have [id [_ Hd]] := decode_pushgetglobal ge c gd lpos _ q Hp.
      exact: (lcheck_of_decode _ _ _ Hd).
  + (* Kgetglobal *)
    move=> /placed_app [Hp _] HB; right.
    have [id [_ Hd]] := decode_pushgetglobal ge c gd lpos _ q Hp.
    exact: (lcheck_of_decode _ _ _ Hd).
- (* Kpop *)
  case: l Hl => [|i l] Hl; first by move=> Hp HB; right; exact: (Hemit (Kpop n)).
  case: i Hl => [x|n'|n'||n'|x|n'|n'|n' m|n'|||n'|n'|x n'|n'|nf init lt lb|nf init lt lb|cst|n' t|tl sl a sz|tc tb|n'|n'|n'||n'|n'|u'|kn'|po kn'|l0|o l0|] Hl;
    try by move=> Hp HB; right; exact: (Hemit (Kpop n)).
  move=> Hp HB; right. exact: (Hemit (Kreturn n)).
- (* Kpushfields *)
  case: n Hi => [|[|n]] Hi //; last by move=> Hp HB; right; exact: (Hemit (Kpushfields (S (S n)))).
  rw /=.
  case: is_accu_dead => Hp HB; right; [exact: (Hemit (Kfield 0))|exact: (Hemit (Kpushfields 1))].
Qed.

(** The windows of [kok] code. *)
Lemma wins_lcheck W q0 rest :
  (forall w, In w W -> exists l', l' <> [] /\ Forall (fun i => kok i) l' /\ w = (step1 l').1) ->
  placed q0 (concat W ++ rest) ->
  (forall q, In q (starts q0 W) -> B q) ->
  forall q, In q (starts q0 W) -> q = (q0 + isize (concat W))%Z \/ lcheck B 0 gd c q.
Proof.
elim: W q0 => [|w W IH] q0 HW Hp HB q /=.
- case=> // <-. left. lia.
- have [l' [Hne [Hk Ew]]] := HW w (or_introl erefl).
  have HW' : forall w', In w' W -> exists l', l' <> [] /\ Forall (fun i => kok i) l' /\ w' = (step1 l').1.
  { move=> w' Hw'. exact: HW w' (or_intror Hw'). }
  have Hp0 : placed q0 (w ++ concat W ++ rest) by rw app_assoc.
  move: (Hp0) => /placed_app [Hp1 Hp2].
  have HB' : forall q, In q (starts (q0 + isize w) W) -> B q by move=> q' Hq'; apply: HB; right.
  have IH' := IH _ HW' Hp2 HB'.
  have Hend : forall x, x = (q0 + isize w + isize (concat W))%Z \/ lcheck B 0 gd c x ->
              x = (q0 + isize (w ++ concat W))%Z \/ lcheck B 0 gd c x.
  { move=> x [->|H]; [left; rw isize_app; lia|by right]. }
  case=> [<-|Hq]; last exact: Hend (IH' _ Hq).
  have Hp1' : placed q0 ((step1 l').1 ++ concat W ++ rest) by rw -Ew.
  have HBn : B (q0 + isize (step1 l').1) by rw -Ew; apply: HB'; exact: starts_head.
  case: (step1_lcheck l' q0 _ Hk Hne Hp1' HBn) => [[x Ex]|H]; last by right.
  have E0 : (q0 + isize w)%Z = q0 by rw Ew Ex /=; lia.
  apply: Hend. move: (IH' (q0 + isize w)%Z (starts_head _ _)). by rw E0.
Qed.

(** The instructions of function codes: [kok], or of a header. *)
Definition opk (i : instruction) : bool :=
  kok i || match i with Krestart | Kgrab _ | Kgrabrec _ => true | _ => false end.

Lemma seg_ok_opk seg : seg_ok seg -> Forall (fun i => opk i) seg.
Proof.
move=> [h [b [-> [Hh Hb]]]]; apply: app_Forall.
- by case: Hh => [->|[[l [n ->]]|[[l ->]|[l [r [n ->]]]]]]; repeat constructor.
- by apply/Forall_forall => i /(proj1 (Forall_forall _ _) Hb); rw /opk => ->.
Qed.

(** The first word of a window is an opcode, and it is MAKESWITCHBLOCK
    only in the window of a [Kmakeswitchblock]. *)
Lemma step1_msb i l :
  opk i ->
  (exists x, (step1 (i :: l)).1 = [Ldef x]) \/
  (exists w its, (step1 (i :: l)).1 = Word w :: its /\ w <> op MAKESWITCHBLOCK) \/
  (exists tl sl a sz, i = Kmakeswitchblock tl sl a sz /\ (step1 (i :: l)).1 = emit_instr i).
Proof.
case: i => [x|n|n||n|x|n|n|n m|n|||n|n|x n|n|nf init lt lb|nf init lt lb|cst|n t|tl sl a sz|tc tb|n|n|n||n|n|u|kn|po kn|l0|o l0|] Hi.
all: try by left; exists x.
all: try by right; right; exists tl, sl, a, sz.
all: right; left; rw /step1 /emit_instr.
all: have Hw : forall w its, w <> op MAKESWITCHBLOCK ->
    exists w' its', Word w :: its = Word w' :: its' /\ w' <> op MAKESWITCHBLOCK
  by move=> w its; exists w, its.
all: repeat match goal with
  | |- context [match ?l with [] => _ | _ :: _ => _ end] => is_var l; destruct l as [|[] ?]
  | |- context [push_acc_chain ?a ?b ?c] => case: (push_acc_chain a b c) => ? ?
  | |- context [push_envacc_chain ?a ?b ?c] => case: (push_envacc_chain a b c) => ? ?
  | cst : structured_constant |- _ => destruct cst
  | |- context [match ?n with O => _ | S _ => _ end] => is_var n; destruct n
  | |- context [if ?b then _ else _] => let E := fresh "E" in case E: b
  end; cbn [fst app].
all: apply: Hw; move: Hi; rw /opk /kok ?orbF /Emit.op; cbn [opcode_number]; try lia.
- (* Kshort_apply *) by move=> /andP [_ /Nat.leb_le Hn]; lia.
- by case: po.
- by case: o.
Qed.

Lemma kok_wins b : Forall (fun i => kok i) b ->
  forall w, In w (wins_code b) -> exists l', l' <> [] /\ Forall (fun i => kok i) l' /\ w = (step1 l').1.
Proof. move=> Hb w Hw. exact: in_wins_kok Hb Hw. Qed.

(** A header instruction, decoded. *)
Lemma hdr_dec I d q rest : dinstr lpos I = Some d -> instr_ok I ->
  placed q (emit_instr I ++ rest) -> decode c (Cpos q) = Some (d, (q + isize (emit_instr I))%Z).
Proof. move=> Hd Hok Hp. exact: (decode_instr ge c gd lpos I d q rest Hd Hok Hp).1. Qed.

(** A function code: its header, then [kok] code. *)
Lemma seg_lcheck seg qs rest :
  seg_ok seg -> (1 <= qs)%Z -> placed qs (emit_code seg ++ rest) ->
  (forall q, In q (starts qs (wins_code seg)) -> B q) ->
  forall q, In q (starts qs (wins_code seg)) -> q = (qs + isize (emit_code seg))%Z \/ lcheck B 0 gd c q.
Proof.
move=> [h [b [-> [Hh Hb]]]] Hqs.
have Hbody := wins_lcheck (wins_code b) _ rest (kok_wins b Hb).
case: Hh => [->|[[l [n ->]]|[[l ->]|[l [r [n ->]]]]]]; cbn [app] => Hp Hst.
- rw emit_code_wins in Hp. move=> q Hq. case: (Hbody _ Hp Hst q Hq) => [->|H]; last by right.
  left. by rw emit_code_wins.
- (* RESTART; label; GRAB *)
  have [E1 F1] := wc_cons Krestart (Klabel l :: Kgrab n :: b) erefl.
  have [E2 F2] := wc_cons (Klabel l) (Kgrab n :: b) erefl.
  have [E3 F3] := wc_cons (Kgrab n) b erefl.
  have ES : starts qs (wins_code (Krestart :: Klabel l :: Kgrab n :: b)) =
            qs :: (qs + 1)%Z :: (qs + 1)%Z :: starts (qs + 3) (wins_code b).
  { rw E1 E2 E3 /=. do 3 f_equal; try lia. f_equal. lia. }
  have EZ : isize (emit_code (Krestart :: Klabel l :: Kgrab n :: b)) = (3 + isize (emit_code b))%Z.
  { rw F1 F2 F3 !isize_app. cbn [emit_instr isize item_size Zn]. lia. }
  rw ES in Hst. rw ES EZ.
  rw F1 F2 F3 -!app_assoc in Hp.
  have Hd0 := hdr_dec Krestart _ qs _ erefl erefl Hp.
  move: Hp => /placed_app [_ /placed_app [_ Hp2]].
  have Hd2 := hdr_dec (Kgrab n) _ _ _ erefl erefl Hp2.
  move: Hp2 => /placed_app [_ Hpb].
  have I1 : (qs + isize (emit_instr Krestart) + isize (emit_instr (Klabel l)) = qs + 1)%Z.
  { cbn. lia. }
  have I3 : (qs + 1 + isize (emit_instr (Kgrab n)) = qs + 3)%Z by cbn; lia.
  have I0 : (qs + isize (emit_instr Krestart) = qs + 1)%Z by cbn; lia.
  rw I1 in Hd2 Hpb. rw I3 in Hd2 Hpb. rw I0 in Hd0.
  have Hstb : forall q, In q (starts (qs + 3) (wins_code b)) -> B q.
  { move=> q Hq. apply: Hst. by do 3 right. }
  rw emit_code_wins in Hpb.
  move=> q [<-|[<-|[<-|Hq]]].
  + right. rw /lcheck Hd0. apply: Hst. by right; left.
  + right. rw /lcheck Hd2 /grab_instr.
    have B3 : B (qs + 3) by apply: Hstb; exact: starts_head.
    have B0 : B (qs + 3 - 3) by rw (_ : (qs + 3 - 3 = qs)%Z); [lia|apply: Hst; left].
    by case: (Z.ltb_spec n 0) => _; split=> //; lia.
  + right. rw /lcheck Hd2 /grab_instr.
    have B3 : B (qs + 3) by apply: Hstb; exact: starts_head.
    have B0 : B (qs + 3 - 3) by rw (_ : (qs + 3 - 3 = qs)%Z); [lia|apply: Hst; left].
    by case: (Z.ltb_spec n 0) => _; split=> //; lia.
  + case: (Hbody _ Hpb Hstb q Hq) => [->|H]; last by right.
    left. rw emit_code_wins. lia.
- (* label; GRABREC 0; RESTART *)
  have [E1 F1] := wc_cons (Klabel l) (Kgrabrec 0 :: Krestart :: b) erefl.
  have [E2 F2] := wc_cons (Kgrabrec 0) (Krestart :: b) erefl.
  have [E3 F3] := wc_cons Krestart b erefl.
  have ES : starts qs (wins_code (Klabel l :: Kgrabrec 0 :: Krestart :: b)) =
            qs :: qs :: (qs + 2)%Z :: starts (qs + 3) (wins_code b).
  { rw E1 E2 E3 /=. do 3 f_equal; try lia. f_equal. lia. }
  have EZ : isize (emit_code (Klabel l :: Kgrabrec 0 :: Krestart :: b)) = (3 + isize (emit_code b))%Z.
  { rw F1 F2 F3 !isize_app. cbn [emit_instr isize item_size Zn]. lia. }
  rw ES in Hst. rw ES EZ.
  rw F1 F2 F3 -!app_assoc in Hp.
  move: Hp => /placed_app [_ Hp1].
  have Hd1 := hdr_dec (Kgrabrec 0) _ _ _ erefl erefl Hp1.
  move: Hp1 => /placed_app [_ Hp2].
  have Hd2 := hdr_dec Krestart _ _ _ erefl erefl Hp2.
  move: Hp2 => /placed_app [_ Hpb].
  have I1 : (qs + isize (emit_instr (Klabel l)) = qs)%Z by cbn; lia.
  have I2 : (qs + isize (emit_instr (Kgrabrec 0)) = qs + 2)%Z by cbn; lia.
  have I3 : (qs + 2 + isize (emit_instr Krestart) = qs + 3)%Z by cbn; lia.
  rw I1 in Hd1 Hd2 Hpb. rw I2 in Hd1 Hd2 Hpb. rw I3 in Hd2 Hpb.
  have Hstb : forall q, In q (starts (qs + 3) (wins_code b)) -> B q.
  { move=> q Hq. apply: Hst. by do 3 right. }
  have B2 : B (qs + 2) by apply: Hst; right; right; left.
  have B3 : B (qs + 3) by apply: Hstb; exact: starts_head.
  rw emit_code_wins in Hpb.
  have Hgr : lcheck B 0 gd c qs.
  { rw /lcheck. rw Hd1. split=> //. split=> //. split => //.
    by rw (_ : (qs + 2 + 1 = qs + 3)%Z); first lia. }
  move=> q [<-|[<-|[<-|Hq]]]; try by right.
  + right. by rw /lcheck Hd2.
  + case: (Hbody _ Hpb Hstb q Hq) => [->|H]; last by right.
    left. rw emit_code_wins. lia.
- (* RESTART; label; GRABREC; RESTART; GRAB *)
  have [E1 F1] := wc_cons Krestart (Klabel l :: Kgrabrec r :: Krestart :: Kgrab n :: b) erefl.
  have [E2 F2] := wc_cons (Klabel l) (Kgrabrec r :: Krestart :: Kgrab n :: b) erefl.
  have [E3 F3] := wc_cons (Kgrabrec r) (Krestart :: Kgrab n :: b) erefl.
  have [E4 F4] := wc_cons Krestart (Kgrab n :: b) erefl.
  have [E5 F5] := wc_cons (Kgrab n) b erefl.
  have ES : starts qs (wins_code (Krestart :: Klabel l :: Kgrabrec r :: Krestart :: Kgrab n :: b)) =
            qs :: (qs + 1)%Z :: (qs + 1)%Z :: (qs + 3)%Z :: (qs + 4)%Z :: starts (qs + 6) (wins_code b).
  { rw E1 E2 E3 E4 E5. cbn [starts emit_instr isize item_size Zn].
    do 5 (apply: (f_equal2 cons); first lia). congr starts. lia. }
  have EZ : isize (emit_code (Krestart :: Klabel l :: Kgrabrec r :: Krestart :: Kgrab n :: b)) =
            (6 + isize (emit_code b))%Z.
  { rw F1 F2 F3 F4 F5 !isize_app. cbn [emit_instr isize item_size Zn]. lia. }
  rw ES in Hst. rw ES EZ.
  rw F1 F2 F3 F4 F5 -!app_assoc in Hp.
  have Hd0 := hdr_dec Krestart _ qs _ erefl erefl Hp.
  move: Hp => /placed_app [_ /placed_app [_ Hp2]].
  have Hd2 := hdr_dec (Kgrabrec r) _ _ _ erefl erefl Hp2.
  move: Hp2 => /placed_app [_ Hp3].
  have Hd3 := hdr_dec Krestart _ _ _ erefl erefl Hp3.
  move: Hp3 => /placed_app [_ Hp4].
  have Hd4 := hdr_dec (Kgrab n) _ _ _ erefl erefl Hp4.
  move: Hp4 => /placed_app [_ Hpb].
  have I0 : (qs + isize (emit_instr Krestart) = qs + 1)%Z by cbn; lia.
  have I1 : (qs + isize (emit_instr Krestart) + isize (emit_instr (Klabel l)) = qs + 1)%Z by cbn; lia.
  have I2 : (qs + 1 + isize (emit_instr (Kgrabrec r)) = qs + 3)%Z by cbn; lia.
  have I3 : (qs + 3 + isize (emit_instr Krestart) = qs + 4)%Z by cbn; lia.
  have I4 : (qs + 4 + isize (emit_instr (Kgrab n)) = qs + 6)%Z by cbn; lia.
  rw I0 in Hd0. rw I1 in Hd2 Hd3 Hd4 Hpb. rw I2 in Hd2 Hd3 Hd4 Hpb.
  rw I3 in Hd3 Hd4 Hpb. rw I4 in Hd4 Hpb.
  have Hstb : forall q, In q (starts (qs + 6) (wins_code b)) -> B q.
  { move=> q Hq. apply: Hst. by do 5 right. }
  have B0 : B qs by apply: Hst; left.
  have B1 : B (qs + 1) by apply: Hst; right; left.
  have B3 : B (qs + 3) by apply: Hst; do 3 right; left.
  have B4 : B (qs + 4) by apply: Hst; do 4 right; left.
  have B6 : B (qs + 6) by apply: Hstb; exact: starts_head.
  rw emit_code_wins in Hpb.
  have Hgr : lcheck B 0 gd c (qs + 1).
  { rw /lcheck. rw Hd2. split; first lia. split=> //. split.
    - by rw (_ : (qs + 3 + 1 = qs + 4)%Z); first lia.
    - move=> _. by rw (_ : (qs + 3 - 3 = qs)%Z); first lia. }
  move=> q [<-|[<-|[<-|[<-|[<-|Hq]]]]]; try by right.
  + right. by rw /lcheck Hd0.
  + right. by rw /lcheck Hd3.
  + right. rw /lcheck Hd4 /grab_instr.
    have B3' : B (qs + 6 - 3) by rw (_ : (qs + 6 - 3 = qs + 3)%Z); first lia.
    by case: (Z.ltb_spec n 0) => _; split=> //; lia.
  + case: (Hbody _ Hpb Hstb q Hq) => [->|H]; last by right.
    left. rw emit_code_wins. lia.
Qed.

(** The function codes, and the main codes of the linked bodies. *)
Lemma segs_lcheck segs qs rest :
  Forall (fun s => seg_ok s \/ Forall (fun i => kok i) s) segs -> (1 <= qs)%Z ->
  placed qs (concat (map emit_code segs) ++ rest) ->
  (forall q, In q (starts qs (concat (map wins_code segs))) -> B q) ->
  forall q, In q (starts qs (concat (map wins_code segs))) ->
    q = (qs + isize (concat (map emit_code segs)))%Z \/ lcheck B 0 gd c q.
Proof.
elim: segs qs => [|seg segs IH] qs Hok Hqs Hp Hst q /=.
- case=> // <-. left. lia.
- move: Hok => /Forall_cons_iff [Hseg Hok].
  rw -app_assoc in Hp. move: (Hp) => /placed_app [_ Hp2].
  have Ew : isize (concat (wins_code seg)) = isize (emit_code seg) by rw emit_code_wins.
  have Hst2 : forall q, In q (starts (qs + isize (emit_code seg)) (concat (map wins_code segs))) -> B q.
  { move=> q' Hq'. apply: Hst. apply/in_starts_app. right. by rw Ew. }
  have Hq1 : (1 <= qs + isize (emit_code seg))%Z by have := isize_nonneg (emit_code seg); lia.
  have H2 : forall q, In q (starts (qs + isize (emit_code seg)) (concat (map wins_code segs))) ->
      q = (qs + isize (emit_code seg ++ concat (map emit_code segs)))%Z \/ lcheck B 0 gd c q.
  { move=> q' Hq'. case: (IH _ Hok Hq1 Hp2 Hst2 q' Hq') => [->|H]; last by right.
    left. rw isize_app. lia. }
  move/in_starts_app. rw Ew. case=> Hq; last exact: H2.
  have Hst1 : forall q, In q (starts qs (wins_code seg)) -> B q.
  { move=> q' Hq'. apply: Hst. apply/in_starts_app. by left. }
  case: Hseg => [Hseg|Hk].
  + case: (seg_lcheck seg qs _ Hseg Hqs Hp Hst1 q Hq) => [->|H]; last by right.
    apply: H2. exact: starts_head.
  + have Hp' : placed qs (concat (wins_code seg) ++ concat (map emit_code segs) ++ rest).
      by rw -emit_code_wins.
    case: (wins_lcheck (wins_code seg) qs _ (kok_wins seg Hk) Hp' Hst1 q Hq) => [->|H]; last by right.
    apply: H2. rw -Ew. exact: starts_head.
Qed.
End Win.

(** ** Positions and labels *)

Lemma in_wins_step1 f l w : In w (wins f l) -> exists l', l' <> [] /\ w = (step1 l').1.
Proof.
elim: f l => [|f IH] l //=. case: l => [//|i l] /= [<-|Hin].
- by exists (i :: l).
- exact: IH Hin.
Qed.

Lemma win_ldefs w : (exists l', l' <> [] /\ w = (step1 l').1) -> (exists x, w = [Ldef x]) \/ ldefs w = [].
Proof.
move=> [l' [Hne ->]]. case: l' Hne => [//|i l] _. have := step1_ldefs i l.
have [[x ->]|->] : (exists x, i = Klabel x) \/ deflabels [i] = [] by case: i; try (by right); by move=> x; left; exists x.
- move=> _. left. by exists x.
- by right.
Qed.

Lemma lp_app_noldef q w rest : ldefs w = [] -> label_positions q (w ++ rest) = label_positions (q + isize w) rest.
Proof.
elim: w q => [|it w IH] q; first by rw /= Z.add_0_r.
change (isize (it :: w)) with (item_size it + isize w)%Z.
case: it => [x|x y|x|x|x] H; cbn [app label_positions item_size ldefs] in H |- *; try discriminate H.
all: rw IH //; congr label_positions; lia.
Qed.

Lemma lp_starts W q0 : (forall w, In w W -> (exists x, w = [Ldef x]) \/ ldefs w = []) ->
  forall l p, In (l, p) (label_positions q0 (concat W)) -> In p (starts q0 W).
Proof.
elim: W q0 => [|w W IH] q0 HW l p //=.
have HW' : forall w', In w' W -> (exists x, w' = [Ldef x]) \/ ldefs w' = [] by move=> w' Hw'; apply: HW; right.
case: (HW w (or_introl erefl)) => [[x ->]|Hn] /=.
- case=> [[_ <-]|H]; [by left|right]. rw Z.add_0_r. exact: IH HW' _ _ H.
- rw lp_app_noldef // => H. right. exact: IH HW' _ _ H.
Qed.

Lemma assoc_label_in l tbl : assoc_label l tbl = 0%Z \/ exists l', In (l', assoc_label l tbl) tbl.
Proof.
elim: tbl => [|[l' p] tbl IH] /=; first by left.
case: Nat.eqb; first by right; exists l'; left.
case: IH => [->|[l'' H]]; [by left|right; exists l''; by right].
Qed.

Lemma starts_range q0 W q : In q (starts q0 W) -> (q0 <= q <= q0 + isize (concat W))%Z.
Proof.
elim: W q0 => [|w W IH] q0 /=; first by case=> // <-; lia.
move=> Hq. have := isize_nonneg w. have := isize_nonneg (concat W). rw isize_app.
case: Hq => [<-|/IH]; lia.
Qed.

Lemma assemble_length lbls pos its relocs ws r :
  assemble lbls pos its relocs = (ws, r) -> Z.of_nat (length ws) = isize its.
Proof.
elim: its pos relocs ws r => [|it its IH] pos relocs ws r /=; first by case=> <-.
case: it => [w|l b|l|rl|bm]; cbn [isize item_size].
- case E: assemble => [ws' r'] [<- _]. rw length_cons Nat2Z.inj_succ (IH _ _ _ _ E). lia.
- case E: assemble => [ws' r'] [<- _]. rw length_cons Nat2Z.inj_succ (IH _ _ _ _ E). lia.
- move=> /IH ->. lia.
- case: enter => id rl'. case E: assemble => [ws' r'] [<- _].
  rw length_cons Nat2Z.inj_succ (IH _ _ _ _ E). lia.
- move=> /IH ->. lia.
Qed.

Lemma concat_emit segs : concat (map emit_code segs) = concat (concat (map wins_code segs)).
Proof. elim: segs => [|seg segs IH] //=. by rw concat_app IH emit_code_wins. Qed.

(** ** The code after the program ([Emit.static_code]) *)

Lemma popstop_ofs_S n : popstop_ofs (S n) = (popstop_ofs n + Z.of_nat (length (popstop_frag n)))%Z.
Proof. by case: n => [|n] //; cbn [popstop_ofs popstop_frag length]; lia. Qed.

Lemma popstop_ofs_length n :
  Z.of_nat (length (concat (map popstop_frag (seq 0 n)))) = popstop_ofs n.
Proof.
elim: n => [|n IH] //; rw seq_S map_app concat_app length_app Nat2Z.inj_add IH popstop_ofs_S.
by cbn [map concat Nat.add]; rw app_nil_r.
Qed.

Lemma popstop_frags_length N : Z.of_nat (length (popstop_frags N)) = popstop_ofs (S N).
Proof. exact: popstop_ofs_length. Qed.

Lemma makeaccu_frags_length M : length (makeaccu_frags M) = 2 * M.
Proof.
rw /makeaccu_frags; elim: M => [|M IH] //; rw seq_S map_app concat_app length_app IH.
by cbn [map concat app length]; lia.
Qed.

(** The starts of the instructions of [static_code N M] placed at [e], but
    the first one ([stop]): the POP and the STOP of each fragment, and
    ACCUMULATE. The [M] MAKEACCU fragments, between them, are left out: only
    the re-entries of the conversion test run them, through the closures
    that [mk_fix_body] builds. *)
Definition static_starts (e : Z) (N M : nat) : list Z :=
  flat_map (fun n => [e + popstop_ofs n; e + popstop_ofs n + 2])%Z (seq 1 N) ++
  [(e + popstop_ofs (S N) + 2 * Z.of_nat M)%Z].

Section StaticCode.
Variables (c0 : list Z) (N M : nat) (L : list Z).
Let c := mkCode (c0 ++ static_code N M) L.
Let e := Z.of_nat (length c0).

Lemma fetch_popstop n k w : n <= N -> nth_error (popstop_frag n) k = Some w ->
  fetch c (e + popstop_ofs n + Z.of_nat k) = Some w.
Proof.
move=> Hn Hw; have Hk := nth_error_Some_length Hw.
have -> : c = mkCode ((c0 ++ concat (map popstop_frag (seq 0 n))) ++ popstop_frag n ++
                concat (map popstop_frag (seq (S n) (N - n))) ++ makeaccu_frags M ++ [op ACCUMULATE]) L.
{ rw /c /static_code /popstop_frags (_ : S N = n + S (N - n)); first lia.
  by rw seq_app map_app concat_app /= -!app_assoc. }
rw -popstop_ofs_length /e -!Nat2Z.inj_add -length_app /fetch; cbn [cwords].
case: Z.ltb_spec => ?; first lia.
rw Nat2Z.id nth_error_app2; first lia.
by rw Nat.add_comm Nat.add_sub nth_error_app1.
Qed.

Lemma decode_popstop n : 1 <= n <= N ->
  decode c (Cpos (e + popstop_ofs n)) = Some (Ipop n, e + popstop_ofs n + 2)%Z /\
  decode c (Cpos (e + popstop_ofs n + 2)) = Some (Istop, e + popstop_ofs n + 2 + 1)%Z.
Proof.
case: n => [|n] [Hn1 Hn]; first lia.
have H0 := fetch_popstop (S n) 0 _ Hn erefl; have H1 := fetch_popstop (S n) 1 _ Hn erefl.
have H2 := fetch_popstop (S n) 2 _ Hn erefl.
rw Z.add_0_r in H0; split; last by rw /decode H2 opcode_of_word_op.
rw /decode H0 opcode_of_word_op (fetch_count_nat _ (fun _ => 0%Z) _ _ H1).
by congr (Some (_, _)); lia.
Qed.

Lemma decode_stop : decode c (Cpos e) = Some (Istop, e + 1)%Z.
Proof.
have := fetch_popstop 0 0 _ (Nat.le_0_l N) erefl; rw !Z.add_0_r => H.
by rw /decode H opcode_of_word_op.
Qed.

(** The fragment [MAKEACCU n]: its opcode and its operand. *)
Lemma fetch_makeaccu n (p := (e + popstop_ofs (S N) + 2 * Z.of_nat n)%Z) : n < M ->
  fetch c p = Some (op MAKEACCU) /\ fetch c (p + 1) = Some (Z.of_nat n).
Proof.
move=> Hn; set l := (c0 ++ popstop_frags N) ++ makeaccu_frags n.
have Ep : p = Z.of_nat (length l).
{ by rw /l 2!length_app makeaccu_frags_length !Nat2Z.inj_add popstop_frags_length /p /e; lia. }
have -> : c = mkCode (l ++ [op MAKEACCU; Z.of_nat n] ++
                concat (map (fun n => [op MAKEACCU; Z.of_nat n]) (seq (S n) (M - S n))) ++ [op ACCUMULATE]) L.
{ rw /l /c /static_code /makeaccu_frags {1}(_ : M = n + S (M - S n)); first lia.
  by rw seq_app map_app concat_app /= -!app_assoc. }
clearbody l; rw Ep /fetch; cbn [cwords]; do 2 (case: Z.ltb_spec => ?; first lia).
rw Nat2Z.id (_ : Z.to_nat (Z.of_nat (length l) + 1) = length l + 1); first lia.
rw !(nth_error_app2 l); [lia|lia|by rw Nat.sub_diag Nat.add_comm Nat.add_sub].
Qed.

Lemma decode_accumulate (p := (e + popstop_ofs (S N) + 2 * Z.of_nat M)%Z) :
  decode c (Cpos p) = Some (Iaccumulate, p + 1)%Z.
Proof.
have -> : p = Z.of_nat (length ((c0 ++ popstop_frags N) ++ makeaccu_frags M)).
{ by rw 2!length_app makeaccu_frags_length !Nat2Z.inj_add popstop_frags_length /p /e; lia. }
rw /c /static_code !app_assoc; move: ((c0 ++ _) ++ _) => l; rw /decode /fetch.
case: Z.ltb_spec => ?; first lia.
by rw Nat2Z.id nth_error_app2 // Nat.sub_diag; cbn [nth_error]; rw opcode_of_word_op.
Qed.

Lemma static_decode q : In q (e :: static_starts e N M) ->
  exists d p, decode c (Cpos q) = Some (d, p) /\
    match d with
    | Istop | Iaccumulate => True
    | Ipop _ => In p (static_starts e N M)
    | _ => False
    end.
Proof.
have Hi : forall l, In q (e :: l) -> e = q \/ In q l by [].
move=> /Hi {Hi} [<-|]; first by exists Istop, (e + 1)%Z; rw decode_stop.
rw {1}/static_starts in_app_iff in_flat_map => -[[n [/in_seq Hn Hq]]|[<-|//]]; last first.
  by exists Iaccumulate; eexists; rw decode_accumulate.
have [H1 H2] := decode_popstop n ltac:(lia).
case: Hq => [<-|[<-|//]].
- exists (Ipop n), (e + popstop_ofs n + 2)%Z; split => //.
  apply/in_app_iff; left; apply/in_flat_map; exists n; split; first by apply/in_seq; lia.
  by right; left.
- by exists Istop; eexists; split; first exact: H2.
Qed.

Lemma static_lcheck (B : Z -> bool) gd q : (forall x, In x (static_starts e N M) -> B x) ->
  In q (e :: static_starts e N M) -> lcheck B 0 gd c q.
Proof.
move=> HB /static_decode [d [p [Hd H]]]; rw /lcheck Hd.
by case: d {Hd} H => // n /HB.
Qed.
End StaticCode.

Lemma static_starts_range e N M q :
  In q (static_starts e N M) -> (e <= q <= e + popstop_ofs (S N) + 2 * Z.of_nat M)%Z.
Proof.
have H0 m : (0 <= popstop_ofs m)%Z by case: m => [|m] //; rw /popstop_ofs; lia.
rw /static_starts in_app_iff in_flat_map => -[[n [/in_seq Hn Hq]]|[<-|//]]; last by have := H0 (S N); lia.
by case: n Hn Hq => [|n] Hn [<-|[<-|//]]; rw /popstop_ofs; lia.
Qed.

Lemma static_code_length N M :
  Z.of_nat (length (static_code N M)) = (popstop_ofs (S N) + 2 * Z.of_nat M + 1)%Z.
Proof.
by rw /static_code 2!length_app makeaccu_frags_length !Nat2Z.inj_add popstop_frags_length; cbn [length]; lia.
Qed.

(** ** Programs *)

Section Program.
Variables (ge : glob_env) (lam : lambda).

Definition prog_wins : list (list item) := concat (map wins_code (image_segments ge lam)).

Definition prog_saved : nat := max_saved (image_segments ge lam).

(** The instruction boundaries of the code image: the starts of the
    windows of the program and of the linked bodies
    ([Bytegen.image_segments]), and those of the instructions of
    [static_code], the code after them. *)
Definition image_bounds : list Z :=
  starts 0 prog_wins ++ static_starts (isize (prog_items ge lam)) prog_saved (ge_makeaccu ge).
Definition bset (q : Z) : bool := existsb (Z.eqb q) image_bounds.

Lemma bset_spec q :
  bset q <-> In q (starts 0 prog_wins) \/ In q (static_starts (isize (prog_items ge lam)) prog_saved (ge_makeaccu ge)).
Proof.
rw -in_app_iff /bset /is_true existsb_exists. split; first by move=> [x [Hx /Z.eqb_eq ->]].
move=> H. exists q. split=> //. exact: Z.eqb_refl.
Qed.

Lemma bset_0 : bset 0.
Proof. apply/bset_spec. left. exact: starts_head. Qed.

Lemma prog_items_wins : prog_items ge lam = concat prog_wins.
Proof. exact: concat_emit. Qed.

Lemma bset_lpos l : bset (prog_lpos ge lam l).
Proof.
apply/bset_spec. left. rw /prog_lpos.
case: (assoc_label_in l (label_positions 0 (prog_items ge lam))) => [->|[l' H]].
- exact: starts_head.
- move: H. rw prog_items_wins. apply: lp_starts => w.
  rw /prog_wins => /in_concat [W [/in_map_iff [seg [<- _]] Hw]].
  exact: win_ldefs (in_wins_step1 _ _ _ Hw).
Qed.

(** The code of the program and of the linked bodies, then [static_code]. *)
Lemma code_length : Z.of_nat (length (pg_code (compile_program ge lam))) =
  (isize (prog_items ge lam) + popstop_ofs (S prog_saved) + 2 * Z.of_nat (ge_makeaccu ge) + 1)%Z.
Proof.
rw /compile_program /to_memory. case E: assemble => [code relocs]; cbn [pg_code].
by rw length_app Nat2Z.inj_add (assemble_length _ _ _ _ _ _ E) static_code_length !Z.add_assoc.
Qed.

Lemma bset_range q : bset q -> (0 <= q <= Z.of_nat (length (pg_code (compile_program ge lam))))%Z.
Proof.
have H0 := isize_nonneg (prog_items ge lam).
have Hs : (0 <= popstop_ofs (S prog_saved))%Z by rw /popstop_ofs; lia.
rw code_length => /bset_spec [/starts_range|/static_starts_range]; rw -?prog_items_wins; lia.
Qed.

(** The bodies of the linked constants satisfy the compiler's side
    conditions, as the program does. *)
Definition link_wf : Prop := Forall (fun kb => link_ok kb /\ wf_branches kb.2) (ge_link ge).

Theorem compiled_lcheck n : wf_lam n lam -> wf_branches lam -> link_wf ->
  forall q, bset q -> lcheck bset 0 (pg_globals (compile_program ge lam)) (pg_code (compile_program ge lam)) q.
Proof.
move=> Hwf Hwb Hlk q Hq.
have Hlpos := bset_lpos.
move: Hq. rw /compile_program -/prog_saved.
case Em: to_memory => [code relocs]; cbn [pg_code pg_globals] => /bset_spec Hq.
have Hn : isize (prog_items ge lam) = Z.of_nat (length code).
{ by move: Em; rw /to_memory -/(prog_items ge lam) => /assemble_length ->. }
have Hpl := image_placed ge lam id n code relocs Hwf
  ltac:(by apply/Forall_forall => kb /(proj1 (Forall_forall _ _) Hlk) []) Em.
have {}Hpl := placed_prefix _ (mkCode code (image_lit ge lam)) (mkCode (code ++ static_code prog_saved (ge_makeaccu ge)) (image_lit ge lam)) _ _ _ _ _ (ex_intro _ (static_code _ _) erefl) erefl (prefix_refl _) Hpl.
(* the code after the program: [static_code] *)
have Hs : forall x, In x (isize (prog_items ge lam) :: static_starts (isize (prog_items ge lam)) prog_saved (ge_makeaccu ge)) ->
    lcheck bset 0 (globals ge relocs) (mkCode (code ++ static_code prog_saved (ge_makeaccu ge)) (image_lit ge lam)) x.
{ rw Hn => x; apply: static_lcheck => y Hy; apply/bset_spec; right; by rw Hn. }
case: Hq => [Hq|Hq]; last by apply: Hs; right.
have {Hs} Hend := Hs _ (or_introl erefl).
move: Hpl Hend; clear Hn Em; move: (mkCode (code ++ static_code prog_saved (ge_makeaccu ge)) (image_lit ge lam)) => {}code Hpl Hend.
have Hst : forall q, In q (starts 0 prog_wins) -> bset q by move=> q' Hq'; apply/bset_spec; left.
have [main [funs [Es [Hmain Hfuns]]]] := compile_segments_ok ge lam n Hwf Hwb.
(* the main code is not empty *)
have Hm1 : (1 <= isize (emit_code main))%Z.
{ move: (Es). rw /compile. case Ec: compile_lam => [cont st] /= [Em1 _].
  have [i [k [Ecode Hi]]] := compile_lam_head ge n empty_comp_env lam 0 [Kstop] init_cstate cont st erefl Hwf Ec.
  have [j [k' [Ej Hj]]] : exists j k', main = j :: k' /\ forall x, j <> Klabel x.
  { rw -Em1 Ecode /ensure_stack_capacity. case: Nat.ltb.
    - by exists (Kensurestackcapacity (cs_max st + stack_safety_margin)), (i :: k).
    - exists i, k. split=> // x Ex. by rw Ex in Hi. }
  rw Ej emit_code_step isize_app. have := step1_size j k' Hj.
  have := isize_nonneg (emit_code (step1 (j :: k')).2). lia. }
move: Hpl Hq Hst Hend. rw /prog_items /prog_wins /image_segments Es. cbn [map concat app].
have {}Hfuns : Forall (fun s => seg_ok s \/ Forall (fun i => kok i) s)
    (funs ++ link_segments ge (next_label ge lam) (ge_link ge)).
  apply: app_Forall; last exact: (link_segments_ok _ _ _ Hlk).
  by apply/Forall_forall => s Hs; left; move: Hfuns => /Forall_forall; apply.
move: Hfuns; clear Es; generalize (funs ++ link_segments ge (next_label ge lam) (ge_link ge)).
clear funs => funs Hfuns.
move=> Hpl Hq Hst Hend.
move: (Hpl) => /placed_app [Hpm Hpf].
have Hfuns' := segs_lcheck ge code (globals ge relocs) (prog_lpos ge lam) bset Hlpos funs
  (isize (emit_code main)) [] Hfuns Hm1.
rw app_nil_r in Hfuns'. rw (_ : (0 + isize (emit_code main) = isize (emit_code main))%Z) in Hpf; first lia.
move: Hfuns' => /(_ Hpf).
have Hstf : forall q, In q (starts (isize (emit_code main)) (concat (map wins_code funs))) -> bset q.
{ move=> q' Hq'. apply: Hst. apply/in_starts_app. right. by rw -emit_code_wins Z.add_0_l. }
move=> /(_ Hstf) Hf.
have H2 : forall q, In q (starts (isize (emit_code main)) (concat (map wins_code funs))) ->
    lcheck bset 0 (globals ge relocs) code q.
{ move=> q' Hq'. case: (Hf q' Hq') => [->|//]. by rw isize_app in Hend. }
move/in_starts_app: Hq => [Hq|Hq]; last by apply: H2; rw -emit_code_wins Z.add_0_l in Hq.
rw emit_code_wins in Hpl.
have Hstm : forall q, In q (starts 0 (wins_code main)) -> bset q.
{ move=> q' Hq'. apply: Hst. apply/in_starts_app. by left. }
case: (wins_lcheck ge code (globals ge relocs) (prog_lpos ge lam) bset Hlpos (wins_code main) 0
  (concat (map emit_code funs)) (kok_wins main Hmain) Hpl Hstm q Hq) => [->|//].
apply: H2. rw Z.add_0_l -emit_code_wins. exact: starts_head.
Qed.

(** Every MAKESWITCHBLOCK of the image saves a stack whose [popstop_code]
    is in the image. *)
Lemma decode_msb_fetch c q tl sl a n p :
  decode c (Cpos q) = Some (Imakeswitchblock tl sl a n, p) ->
  fetch c q = Some (op MAKESWITCHBLOCK).
Proof.
rw /decode; case Hf: fetch => [w|] //; case Ho: opcode_of_word => [o|] //.
rw (opcode_of_word_inv _ _ Ho); case: o {Ho} => //; cbv beta iota zeta.
all: repeat case: fetch_count => [?|] //; repeat case: fetch => [?|] //.
all: repeat case: fetch_count => [?|] //; repeat case: fetch_labels => [?|] //.
all: try by case: (_ && _).
by rw /grab_instr; case: Z.ltb.
Qed.

Lemma placed_msb lpos c gd W q0 :
  (forall w, In w W -> exists l', l' <> [] /\
     Forall (fun i => opk i /\ saved_size i <= prog_saved) l' /\ w = (step1 l').1) ->
  placed ge c gd lpos q0 (concat W) ->
  forall q tl sl a n p, In q (starts q0 W) ->
    decode c (Cpos q) = Some (Imakeswitchblock tl sl a n, p) ->
    q = (q0 + isize (concat W))%Z \/ n <= prog_saved.
Proof.
elim: W q0 => [|w W IH] q0 HW Hp q tl sl a n p; first by case=> // <-; left; rw /= Z.add_0_r.
cbn [starts concat].
move: Hp => /placed_app [Hw Hp] Hq Hd.
have {}IH := IH _ (fun w Hw => HW w (or_intror Hw)) Hp q tl sl a n p.
rw isize_app Z.add_assoc.
case: Hq => [Eq|Hq]; last exact: IH Hq Hd.
have [[|i l] [Hne [Hl Ew]]] := HW w (or_introl erefl); first by case: Hne.
move: Hl => /Forall_cons_iff [[Hi Hsz] _].
case: (step1_msb i l Hi) => [[x Ex]|[[w0 [its [E Hw0]]]|[tl' [sl' [a' [sz [Ei E]]]]]]].
- by apply: IH Hd; rw -Eq Ew Ex Z.add_0_r; exact: starts_head.
- right; exfalso; apply: Hw0.
  by move: Hw; rw Ew E Eq => -[]; rw (decode_msb_fetch _ _ _ _ _ _ _ Hd) => -[->].
- right; move: Hw; rw Ew E Ei -(app_nil_r (emit_instr _)) Eq => /decode_msb [id [_ [Hd' _]]].
  by move: Hd Hsz; rw Hd' Ei => -[_ _ _ <- _].
Qed.

Lemma saved_size_le seg : In seg (image_segments ge lam) ->
  Forall (fun i => saved_size i <= prog_saved) seg.
Proof.
move=> Hs; apply/Forall_forall => i Hi.
have H := proj1 (Forall_forall _ _) (proj1 (list_max_le _ _) (le_n prog_saved)).
by apply: H; apply: in_map; apply/in_concat; exists seg.
Qed.

Theorem compiled_msb_saved n : wf_lam n lam -> wf_branches lam -> link_wf ->
  forall q tl sl a sz p, bset q ->
    decode (pg_code (compile_program ge lam)) (Cpos q) = Some (Imakeswitchblock tl sl a sz, p) ->
    sz <= pg_popstop (compile_program ge lam).
Proof.
move=> Hwf Hwb Hlk q tl sl a sz p.
rw /compile_program -/prog_saved.
case Em: to_memory => [code relocs]; cbn [pg_code pg_popstop] => /bset_spec Hq Hd.
have Hn : isize (prog_items ge lam) = Z.of_nat (length code).
{ by move: Em; rw /to_memory -/(prog_items ge lam) => /assemble_length ->. }
have Hs : ~ In q (isize (prog_items ge lam) :: static_starts (isize (prog_items ge lam)) prog_saved (ge_makeaccu ge)).
{ by rw Hn => /(static_decode _ _ _ (image_lit ge lam)) [d [p' [Hd']]]; move: Hd'; rw Hd => -[<-]. }
case: Hq => [Hq|Hq]; last by case: Hs; right.
have Hpl := image_placed ge lam id n code relocs Hwf
  ltac:(by apply/Forall_forall => kb /(proj1 (Forall_forall _ _) Hlk) []) Em.
have {}Hpl := placed_prefix _ (mkCode code (image_lit ge lam)) (mkCode (code ++ static_code prog_saved (ge_makeaccu ge)) (image_lit ge lam)) _ _ _ _ _ (ex_intro _ (static_code _ _) erefl) erefl (prefix_refl _) Hpl.
rw prog_items_wins in Hpl Hs.
suff HW : forall w, In w prog_wins -> exists l', l' <> [] /\
    Forall (fun i => opk i /\ saved_size i <= prog_saved) l' /\ w = (step1 l').1.
{ by case: (placed_msb _ _ _ _ _ HW Hpl _ _ _ _ _ _ Hq Hd) => [E|//]; case: Hs; left; rw E. }
move=> w; rw /prog_wins => /in_concat [W [/in_map_iff [seg [<- Hseg]] Hw]].
apply: in_wins_Forall Hw; first by split => //; exact: Nat.le_0_l.
apply: Forall_and; last exact: saved_size_le.
have [main [funs [Es [Hmain Hfuns]]]] := compile_segments_ok ge lam n Hwf Hwb.
have Hk : forall l, Forall (fun i => kok i) l -> Forall (fun i => opk i) l.
{ by move=> l Hl; apply/Forall_forall => i /(proj1 (Forall_forall _ _) Hl); rw /opk => ->. }
move: Hseg; rw /image_segments Es => /in_app_iff [[<-|Hseg]|Hseg].
- exact: Hk.
- by apply: seg_ok_opk; move/Forall_forall: Hfuns; apply.
- by case: (proj1 (Forall_forall _ _) (link_segments_ok ge _ _ Hlk) _ Hseg) => [/seg_ok_opk|/Hk].
Qed.

(** The global data holds no code pointer into the program (given that
    the values the linker puts in the slots of the constants hold none,
    [ge_const_val]). *)
Lemma vb_sconst B v : vb B (value_of_sconst v).
Proof.
elim/sconst_ind_all: v => [t|t args IH|ui] //=; last first.
have Hargs : forallb (vb B) (map value_of_sconst args).
{ elim: args IH => [|a args IHa] //= /Forall_cons_iff [-> /IHa ->]. done. }
by rw /block_val; case: Nat.ltb => /=; rw Hargs.
Qed.

Lemma globals_vb B :
  (forall kn, vb B (ge_const_val ge kn)) -> forallb (vb B) (pg_globals (compile_program ge lam)).
Proof.
move=> Hk; rw /compile_program. case: to_memory => code relocs /=.
apply/forallb_forall => v /in_map_iff [r [<- _]].
case: r => [a|[k|s|ind|sv|ui|uu|bs]|kn|o] //=; [|exact: vb_sconst| | |exact: Hk].
- rw /value_of_annot /=. rw andbT. rw /value_of_reloc_table /=.
  by elim: (rtbl a) => [|[t ar] tbl IH] //=.
- by rw andbT; elim: uu => [|[|s|n] uu IH] //=.
- by elim: bs => [|b bs IH] //=; rw vb_sconst.
Qed.
End Program.
