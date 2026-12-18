(** * The code at the entry of a closure, as the L3 conversion test reads it

    [vconv.ml] reads the code of a closure ([rocq_is_accumulate_code],
    [rocq_kind_of_closure], [rocq_closure_arity], rocq_values.c:27-60;
    Refine/ConvL3.v). For a closure of a compiled program related to an L1
    closure ([vrel]: [vr_clos], [vr_partial]), its code is not
    ACCUMULATE, its kind is [VCfun] and its arity is the L1 arity. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Import Opcodes.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvL3Read.
From VMC.Lambda Require Import Syntax Eval Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.

(** ** Opcodes read through [is_op] *)

Lemma operand_fetch (c : list Z) q : Model.operand c q = Machine.fetch c q.
Proof.
rw /Model.operand /Machine.fetch; case: (Z.ltb_spec q 0) => Hq.
- by rw stdpp.decidable.bool_decide_false //; lia.
- rw stdpp.decidable.bool_decide_true //.
  by elim: c (Z.to_nat q) => [|x l IH] [|n] //=.
Qed.

Lemma is_op_fetch c q o : is_op c q o = true <-> Machine.fetch c q = Some (op o).
Proof. by rw /is_op operand_fetch stdpp.decidable.bool_decide_eq_true. Qed.

Lemma op_inj o1 o2 : op o1 = op o2 -> o1 = o2.
Proof.
rw /op => /Nat2Z.inj E; have := opcode_of_number_number o1.
by rw E opcode_of_number_number => -[].
Qed.

Lemma is_op_fetch_false c q o o' :
  Machine.fetch c q = Some (op o) -> o <> o' -> is_op c q o' = false.
Proof.
move=> Hf Hne; case E: (is_op c q o') => //; move: E => /is_op_fetch.
by rw Hf => -[] /op_inj.
Qed.

(** A word that decodes as an opcode is that opcode's number. *)
Lemma opcode_of_word_inv w o : Machine.opcode_of_word w = Some o -> w = op o.
Proof.
rw /Machine.opcode_of_word /op; case: Z.ltb_spec => // Hw H.
have E : forallb (fun k => match opcode_of_number k with
                           | Some o => Nat.eqb (opcode_number o) k | None => true end)
           (seq 0 opcode_count) = true by vm_compute.
have Hlt : (Z.to_nat w < opcode_count)%nat.
  by rw -all_opcodes_length; apply/nth_error_Some; move: H; rw /opcode_of_number => ->.
move/forallb_forall: E => /(_ (Z.to_nat w)); rw in_seq H => /(_ ltac:(lia)) /Nat.eqb_eq ->.
lia.
Qed.

(** The code of a function slot ([Sim.vr_slot]): MAKEACCU and its operand. *)
Lemma decode_makeaccu c p n q :
  Machine.decode c (Values.Cpos p) = Some (Machine.Imakeaccu n, q) ->
  Machine.fetch c p = Some (op MAKEACCU) /\ Machine.fetch_count c (p + 1) = Some n.
Proof.
rw /Machine.decode; case Hf: (Machine.fetch c p) => [w|] //=.
case Ho: (Machine.opcode_of_word w) => [o|] //=.
move: (opcode_of_word_inv _ _ Ho) => Ew; subst w.
destruct o => /=;
  repeat match goal with |- context [match ?x with _ => _ end] => let E := fresh "E" in case E: x => /= end;
  try discriminate.
all: move=> H; inversion H; subst; try (by split).
all: match goal with E : Machine.grab_instr _ = _ |- _ => move: E end.
all: rw /Machine.grab_instr; case: ifP => _ E1; inversion E1.
Qed.

(** The code at [q] does not start with any of the opcodes that
    [rocq_is_accumulate_code], [rocq_kind_of_closure] and
    [rocq_closure_arity] look for. *)
Definition entry_free (c : list Z) (q : Z) : Prop :=
  is_op c q RESTART = false /\ is_op c q GRAB = false /\ is_op c q GRABREC = false /\
  is_op c q ACCUMULATE = false /\ is_op c q MAKEACCU = false.

Lemma entry_free_closure c q sz :
  entry_free c q ->
  is_accumulate c q = false /\ kind_of_closure c q = VCfun /\ closure_arity c q sz = Some 1%Z.
Proof.
move=> [Hr [Hg [Hgr [Ha Hm]]]].
rw /is_accumulate /kind_of_closure /closure_arity Ha Hg Hr; cbv beta iota zeta.
by rw Hgr Hm.
Qed.

Lemma fetch_entry_free c q o :
  Machine.fetch c q = Some (op o) ->
  o <> RESTART -> o <> GRAB -> o <> GRABREC -> o <> ACCUMULATE -> o <> MAKEACCU ->
  entry_free c q.
Proof. by move=> Hf *; do !split; apply: is_op_fetch_false Hf _. Qed.

Lemma decode_entry_free c q d p :
  Machine.decode c (Values.Cpos q) = Some (d, p) ->
  d <> Machine.Irestart -> d <> Machine.Iaccumulate ->
  (forall n, d <> Machine.Igrab n) -> (forall n, d <> Machine.Igrabneg n) ->
  (forall n, d <> Machine.Igrabrec n) -> (forall n, d <> Machine.Imakeaccu n) ->
  entry_free c q.
Proof.
move=> Hd H1 H2 H3 H4 H5 H6; rw /entry_free; do !split.
all: case E: is_op => //; move: E => /is_op_fetch Hf.
all: move: Hd; rw /Machine.decode Hf SimEmit.opcode_of_word_op; cbv beta iota zeta.
- by move=> [] E; case: H1.
- case: Machine.fetch => // w [] E _; move: E; rw /Machine.grab_instr.
  by case: Z.ltb => E; [case: (H4 (Z.to_nat (- w)))|case: (H3 (Z.to_nat w))].
- by case: Machine.fetch_count => // n [] E _; case: (H5 n).
- by move=> [] E; case: H2.
- by case: Machine.fetch_count => // n [] E _; case: (H6 n).
Qed.

(** ** The first instruction of a function *)

Section Entry.
Variables (ge : glob_env) (c : Machine.code) (gd : list Values.value) (lpos : label -> Z).

(** [Sim.entry_decode], with the opcodes of [entry_free]. *)
Lemma entry_instr_free i k q :
  entry_instr i -> SimEmit.placed ge c gd lpos q (emit_code (i :: k)) -> entry_free c q.
Proof.
move=> Hi; rw SimEmit.emit_code_step.
case Eg: (if i is Kgetglobal _ then true else false).
  (* a global constant: GETGLOBAL *)
  case: i Hi Eg => // kn _ _ /SimEmit.placed_app [Hpl _].
  have [id [_ Hd]] := SimEmit.decode_getglobal ge c gd lpos _ _ Hpl.
  exact: decode_entry_free Hd _ _ _ _ _ _.
have [[cs [Ei Hcs]]|Hnc] : (exists cs, i = Kconst cs /\
      match cs with Const_b0 _ => False | _ => True end) \/
    (forall cs, i = Kconst cs -> exists t, cs = Const_b0 t).
  clear Eg; case: i {Hi} => //; try by (right => ? ?; discriminate).
  case=> [t|s0|ind|v];
    [right => cs [<-]; by exists t|left; by eexists|left; by eexists|left; by eexists].
- subst i; case: cs Hcs {Hi} => // [s0|ind|v] _ /SimEmit.placed_app [Hpl _].
  all: have [id [_ Hd]] := SimEmit.decode_getglobal ge c gd lpos _ _ Hpl.
  all: exact: decode_entry_free Hd _ _ _ _ _ _.
- case Ecr: (if i is Kclosurerec _ _ _ _ then true else false).
    case: i Hi Hnc Ecr Eg => // nfv init lt lb _ _ _ _.
    rw SimEmit.step1_ctrl // => /SimEmit.placed_app [Hpl _].
    move: Hpl; cbn [emit_instr app SimEmit.placed] => -[Hf _].
    exact: fetch_entry_free Hf _ _ _ _ _.
  case Ecc: (if i is Kclosurecofix _ _ _ _ then true else false).
    case: i Hi Hnc Ecr Ecc Eg => // nfv init lt lb _ _ _ _ _.
    rw SimEmit.step1_ctrl // => /SimEmit.placed_app [Hpl _].
    move: Hpl; cbn [emit_instr app SimEmit.placed] => -[Hf _].
    exact: fetch_entry_free Hf _ _ _ _ _.
  have [d Hd] : exists d, SimEmit.dinstr lpos i = Some d /\ SimEmit.instr_ok i /\
      (SimEmit.step1 (i :: k)).1 = emit_instr i /\ d <> Machine.Irestart /\
      d <> Machine.Iaccumulate /\ (forall n, d <> Machine.Igrab n) /\
      (forall n, d <> Machine.Igrabneg n) /\ (forall n, d <> Machine.Igrabrec n) /\
      (forall n, d <> Machine.Imakeaccu n).
    destruct i; try (by []); try (by discriminate Eg); try (by discriminate Ecc);
      try (eexists; by repeat split).
    case: c0 Hi Hnc => [k'|s0|ind|v] /= Hk Hnc;
      [by eexists; repeat split => //; rw /= ?Hk
      |by case: (Hnc _ erefl) => ? Ec; discriminate Ec
      |by case: (Hnc _ erefl) => ? Ec; discriminate Ec
      |by case: (Hnc _ erefl) => ? Ec; discriminate Ec].
  move: Hd => [Hd [Hok [E [N1 [N2 [N3 [N4 [N5 N6]]]]]]]]; rw E => Hpl.
  have [Hd' _] := SimEmit.decode_instr ge c gd lpos i d q _ Hd Hok Hpl.
  exact: decode_entry_free Hd' N1 N2 N3 N4 N5 N6.
Qed.

(** The words of [add_grab] for an arity other than 1: RESTART before the
    label, GRAB [n - 1] at it. *)
Lemma add_grab_words n lbl X q :
  SimEmit.placed ge c gd lpos q (emit_code (add_grab n lbl X)) -> n <> 1 ->
  Machine.fetch c (lpos lbl - 1) = Some (op RESTART) /\
  Machine.fetch c (lpos lbl) = Some (op GRAB) /\
  Machine.fetch c (lpos lbl + 1) = Some (Z.of_nat n - 1)%Z.
Proof.
move=> Hpl /Nat.eqb_neq Hn; move: Hpl; rw /add_grab Hn.
rw SimEmit.emit_code_step SimEmit.step1_ctrl // => /SimEmit.placed_app [H1 H2].
have E1 : SimEmit.step1 (Klabel lbl :: Kgrab (Z.of_nat n - 1) :: X) =
  ([Ldef lbl], Kgrab (Z.of_nat n - 1) :: X) by [].
move: H2; rw SimEmit.emit_code_step E1 => /SimEmit.placed_app [[El _] H2].
move: H2; rw SimEmit.emit_code_step SimEmit.step1_ctrl // => /SimEmit.placed_app [H2 _].
move: H1 H2 El; cbn [fst emit_instr SimEmit.placed SimEmit.isize item_size].
move=> -[H1 _] -[H2 [H3 _]] El.
split; first by have -> : (lpos lbl - 1 = q)%Z by lia.
by match type of H2 with Machine.fetch c ?a = _ => have -> : lpos lbl = a by lia end.
Qed.


(** The words of [add_grabrec] for an arity other than 1: RESTART at
    [lbl + 2], GRAB [n - 1] at [lbl + 3]. *)
Lemma add_grabrec_words r N lbl X q :
  SimEmit.placed ge c gd lpos q (emit_code (add_grabrec r N lbl X)) -> N <> 1 ->
  Machine.fetch c (lpos lbl + 2) = Some (op RESTART) /\
  Machine.fetch c (lpos lbl + 3) = Some (op GRAB) /\
  Machine.fetch c (lpos lbl + 4) = Some (Z.of_nat N - 1)%Z.
Proof.
move=> Hpl /Nat.eqb_neq Hn; move: Hpl; rw /add_grabrec Hn /=.
move=> [_ [El [_ [_ [H3 [H4 [H5 _]]]]]]]. rw El.
split; [|split]; [move: H3|move: H4|move: H5];
  match goal with |- Machine.fetch c ?a = _ -> Machine.fetch c ?b = _ => have -> : b = a by lia end; done.
Qed.

(** The words of [add_grabrec] when GRAB follows the RESTART at [lbl + 2]. *)
Lemma add_grabrec_words' r N lbl X q :
  SimEmit.placed ge c gd lpos q (emit_code (add_grabrec r N lbl X)) -> ~~ ((N =? 1) && (r <? N)) ->
  Machine.fetch c (lpos lbl + 2) = Some (op RESTART) /\
  Machine.fetch c (lpos lbl + 3) = Some (op GRAB) /\
  Machine.fetch c (lpos lbl + 4) = Some (Z.of_nat N - 1)%Z.
Proof.
move=> Hpl /negbTE Hn; move: Hpl; rw /add_grabrec Hn /=.
move=> [_ [El [_ [_ [H3 [H4 [H5 _]]]]]]]. rw El.
split; [|split]; [move: H3|move: H4|move: H5];
  match goal with |- Machine.fetch c ?a = _ -> Machine.fetch c ?b = _ => have -> : b = a by lia end; done.
Qed.

(** The words of [add_grabrec] for a body of arity 1 recursive on its
    argument: the RESTART at [lbl + 2] is followed by the body. *)
Lemma add_grabrec_short r N lbl X q :
  SimEmit.placed ge c gd lpos q (emit_code (add_grabrec r N lbl X)) -> (N =? 1) && (r <? N) ->
  Machine.fetch c (lpos lbl + 2) = Some (op RESTART) /\
  SimEmit.placed ge c gd lpos (lpos lbl + 3) (emit_code X).
Proof.
move=> Hpl Hn; split.
- move: Hpl; rw /add_grabrec Hn /= => -[El [_ [_ [H3 _]]]].
  by rw El; move: H3; have -> : (q + 2 = q + 1 + 1)%Z by lia.
- move: Hpl; rw /add_grabrec Hn => Hpl.
  move: Hpl => /placed_lbl [El Hpl0].
  move: Hpl0 => /placed_ctrl Hc0; have [_ Hpl1] := Hc0 _ erefl erefl erefl.
  move: Hpl1 => /placed_ctrl Hc1; have [_ Hpl2] := Hc1 _ erefl erefl erefl.
  move: Hpl2; rw El.
  by have -> : (q + SimEmit.isize (emit_instr (Kgrabrec 0)) + SimEmit.isize (emit_instr Krestart) =
                q + 3)%Z by rw /=; lia.
Qed.

(** The code of a function of arity 1 starts with none of the opcodes of
    [entry_free] ([Sim.fun_entry_decode]). *)
Lemma fun_entry_free n b lbl FVT m :
  fun_code ge c gd lpos n b lbl FVT -> wf_lam (n + m) b -> n = 1 -> entry_free c (lpos lbl).
Proof.
move=> [st [body [st' [mx [_ [Hc [_ [[q Hpl] _]]]]]]]] Hwf En.
have [H1 _] := add_grab_layout ge c gd lpos id noslot _ _ _ _ Hpl.
have {}Hpl := H1 En; move: Hpl; rw /ensure_stack_capacity; case: Nat.ltb => Hpl.
- move: Hpl; rw SimEmit.emit_code_step SimEmit.step1_ctrl // => /SimEmit.placed_app [Hpl _].
  move: Hpl; cbn [emit_instr SimEmit.placed Zn] => -[Hf _].
  exact: fetch_entry_free Hf _ _ _ _ _.
- have [i [k [Eb Hi]]] := compile_lam_head ge _ (comp_env_fun n) _ _ _ _ _ _ isT Hwf Hc.
  by rw Eb in Hpl; apply: entry_instr_free Hi Hpl.
Qed.

(** The body of a function of a block of fixpoints, after its
    [ensure_stack_capacity], starts with none of the opcodes of
    [entry_free]. *)
Lemma fix_body_entry_free ndef N b sz st body st' mx q m :
  compile_lam ge (comp_env_fix ndef N) b sz [Kreturn sz] st = (body, st') -> wf_lam m b ->
  SimEmit.placed ge c gd lpos q (emit_code (ensure_stack_capacity mx body)) -> entry_free c q.
Proof.
move=> Hc Hwf; rw /ensure_stack_capacity; case: Nat.ltb => Hpl.
- move: Hpl; rw SimEmit.emit_code_step SimEmit.step1_ctrl // => /SimEmit.placed_app [Hpl _].
  move: Hpl; cbn [emit_instr SimEmit.placed Zn] => -[Hf _].
  exact: fetch_entry_free Hf _ _ _ _ _.
- have [i [k [Eb Hi]]] := compile_lam_head ge _ (comp_env_fix ndef N) _ _ _ _ _ _ (rec_ok_fix _ _) Hwf Hc.
  by rw Eb in Hpl; apply: entry_instr_free Hi Hpl.
Qed.

End Entry.

(** ** Closures related to L1 closures *)

Section Code.
Variable (ge : glob_env).

Lemma vrel_clos_pos (R : rside) sl X h v p info env w :
  rs_vrel ge R sl (sn_W X) v (Values.Vclos (Values.Cpos p) info env) ->
  rrepr R X h (Values.Vclos (Values.Cpos p) info env) w ->
  (forall ρ defs i args, v <> Vfix ρ defs i args) ->
  exists ρ n b, v = Vclos ρ n b /\ 0 < n /\
    is_accumulate (rs_prog ge R) p = false /\ kind_of_closure (rs_prog ge R) p = VCfun /\
    closure_arity (rs_prog ge R) p (2 + length env) = Some (Z.of_nat n).
Proof.
rw /rs_vrel /rrepr => Hv Hr Hnofix.
inversion Hv; subst; try block_val_absurd.
- (* vr_clos *)
  match goal with H : fun_code _ _ _ _ _ _ _ _, H' : is_true (wf_lam _ _) |- _ =>
    rename H into Hf; rename H' into Hwf end.
  have [? [? [? [? [_ [_ [_ [[q Hpl] [_ Hn]]]]]]]]] := Hf.
  exists ρ, n, b; do 2 split => //.
  case: (Nat.eq_dec n 1) => [En|Hn1].
  + have := entry_free_closure _ _ (2 + #|env|) (fun_entry_free _ _ _ _ _ _ _ _ _ Hf Hwf En).
    by move=> [-> [-> ->]]; subst n.
  + have [_ [Hg Ha]] := add_grab_words _ _ _ _ _ _ _ _ Hpl Hn1.
    have HG : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) lbl) GRAB = true by apply/is_op_fetch.
    have HA := is_op_fetch_false _ _ _ ACCUMULATE Hg ltac:(discriminate).
    have HR := is_op_fetch_false _ _ _ RESTART Hg ltac:(discriminate).
    rw /is_accumulate HA /kind_of_closure HG /closure_arity HR HG operand_fetch Ha.
    by do 2 split => //; congr Some; lia.
- (* vr_partial *)
  match goal with H : fun_code _ _ _ _ _ _ _ _ |- _ => rename H into Hf end.
  match goal with H : Forall2 _ vs ws |- _ => rename H into Hws end.
  match goal with H : vs <> [] |- _ => rename H into Hvs end.
  have [? [? [? [? [_ [_ [_ [[q Hpl] [_ Hn]]]]]]]]] := Hf.
  exists (List.rev vs ++ ρ), n, b; split => //.
  have Hlen := Forall2_length Hws.
  have Hv0 : #|vs| <> 0 by move/length_zero_iff_nil.
  split; first lia.
  have [Hrs [Hg Ha]] := add_grab_words _ _ _ _ _ _ _ _ Hpl ltac:(lia).
  have E1 : (prog_lpos ge (rs_lam R) lbl - 1 + 1 = prog_lpos ge (rs_lam R) lbl)%Z by lia.
  have E2 : (prog_lpos ge (rs_lam R) lbl - 1 + 2 = prog_lpos ge (rs_lam R) lbl + 1)%Z by lia.
  have HR : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) lbl - 1) RESTART = true by apply/is_op_fetch.
  have HG : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) lbl) GRAB = true by apply/is_op_fetch.
  have HA := is_op_fetch_false _ _ _ ACCUMULATE Hrs ltac:(discriminate).
  have HG' := is_op_fetch_false _ _ _ GRAB Hrs ltac:(discriminate).
  have HGR := is_op_fetch_false _ _ _ GRABREC Hg ltac:(discriminate).
  have HM := is_op_fetch_false _ _ _ MAKEACCU Hg ltac:(discriminate).
  rw /is_accumulate HA /kind_of_closure HG' HR E1 HGR HM /closure_arity HR E1 HG E2.
  rw operand_fetch Ha.
  change (#|_ :: ws|) with (S #|ws|).
  by do 2 split => //; congr Some; lia.
- (* vr_fix_partial *) by exfalso; apply: Hnofix.
- (* vr_fix_grab: GRAB in a fixpoint body, the closure of the RESTART at
     [lbl + 2] *)
  match goal with H : fix_code _ _ _ _ _ _ _ _ |- _ => rename H into Hfc end.
  match goal with H : Forall2 _ vs ws |- _ => rename H into Hws end.
  match goal with H : vs <> [] |- _ => rename H into Hvs end.
  match goal with
  | Hd : nth_error _ _ = Some ?d, Hl : nth_error _ _ = Some ?l, Hdec : decompose_Llam _ = (?ids, _) |- _ =>
      have [ids' [b' [l' [st [body [st' [mx [Hd' [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] :=
        (proj1 (proj2 (proj2 Hfc))) _ _ Hd;
      rw Hdec in Hd'; case: Hd' => ? ?; subst ids' b';
      rw Hl in Hl'; case: Hl' => ?; subst l'
  end.
  have Hlen := Forall2_length Hws.
  have Hv0 : #|vs| <> 0 by move/length_zero_iff_nil.
  eexists _, n, _; split; first reflexivity. split; first lia.
  match goal with H : (n + #|vs|)%nat = #|?ids| |- _ => rename H into HN end.
  have [HR [HG Ha]] := add_grabrec_words _ _ _ _ _ _ _ _ _ Hpl ltac:(lia).
  have HA := is_op_fetch_false _ _ _ ACCUMULATE HR ltac:(discriminate).
  have HG' := is_op_fetch_false _ _ _ GRAB HR ltac:(discriminate).
  have HR' : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 2) RESTART = true by apply/is_op_fetch.
  have HGG : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 3) GRAB = true by apply/is_op_fetch.
  have HGR := is_op_fetch_false _ _ _ GRABREC HG ltac:(discriminate).
  have HM := is_op_fetch_false _ _ _ MAKEACCU HG ltac:(discriminate).
  have E1 : (prog_lpos ge (rs_lam R) l + 2 + 1 = prog_lpos ge (rs_lam R) l + 3)%Z by lia.
  have E2 : (prog_lpos ge (rs_lam R) l + 2 + 2 = prog_lpos ge (rs_lam R) l + 4)%Z by lia.
  rw /is_accumulate HA /kind_of_closure HG' HR' E1 HGR HM /closure_arity HR' E1 HGG E2.
  rw operand_fetch Ha.
  change (#|_ :: ws|) with (S #|ws|).
  by do 2 split => //; congr Some; lia.
- (* vr_fix_body: the body closure of [mk_fix_body]'s copy, the RESTART at
     [lbl + 2] *)
  match goal with H : fix_code _ _ _ _ _ _ _ _ |- _ => rename H into Hfc end.
  match goal with H : Forall2 _ vs ws |- _ => rename H into Hws end.
  match goal with H : is_true (wf_lam _ (Lfix _ _)) |- _ => rename H into Hwfx end.
  match goal with
  | Hd : nth_error _ _ = Some ?d, Hl : nth_error _ _ = Some ?l, Hdec : decompose_Llam _ = (?ids, _) |- _ =>
      have [ids' [b' [l' [st [body [st' [mx [Hd' [Hl' [_ [Hcomp [_ [_ [q Hpl]]]]]]]]]]]]]] :=
        (proj1 (proj2 (proj2 Hfc))) _ _ Hd;
      rw Hdec in Hd'; case: Hd' => ? ?; subst ids' b';
      rw Hl in Hl'; case: Hl' => ?; subst l';
      have [ids0 [b0 [Hdec0 Hwfb]]] := wf_fix_def _ _ _ _ _ Hwfx Hd;
      rw Hdec in Hdec0; case: Hdec0 => ? ?; subst ids0 b0
  end.
  have Hlen := Forall2_length Hws.
  eexists _, n, _; split; first reflexivity. split; first lia.
  match goal with H : (n + #|vs|)%nat = #|?ids| |- _ => rename H into HN end.
  case Hsh: ((#|ids| =? 1) && (lf_rarg d <? #|ids|)).
  + (* arity 1, recursive on its argument: the body follows the RESTART *)
    have [HR HX] := add_grabrec_short _ _ _ _ _ _ _ _ _ Hpl Hsh.
    have [HR3 [HG3 [HGR3 [HA3 HM3]]]] := fix_body_entry_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcomp Hwfb HX.
    move: Hsh => /andP [/Nat.eqb_eq E1 _].
    have Evs : #|vs| = 0 by lia.
    have En : n = 1 by lia.
    have HA := is_op_fetch_false _ _ _ ACCUMULATE HR ltac:(discriminate).
    have HG := is_op_fetch_false _ _ _ GRAB HR ltac:(discriminate).
    have HR' : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 2) RESTART = true by apply/is_op_fetch.
    have E3 : (prog_lpos ge (rs_lam R) l + 2 + 1 = prog_lpos ge (rs_lam R) l + 3)%Z by lia.
    rw /is_accumulate HA /kind_of_closure HG HR' E3 HGR3 HM3 /closure_arity HR' E3 HG3.
    change (#|_ :: ws|) with (S #|ws|).
    by rw -Hlen Evs En.
  + have [HR [HGG Ha]] := add_grabrec_words' _ _ _ _ _ _ _ _ _ Hpl ltac:(by rw Hsh).
    have HA := is_op_fetch_false _ _ _ ACCUMULATE HR ltac:(discriminate).
    have HG' := is_op_fetch_false _ _ _ GRAB HR ltac:(discriminate).
    have HR' : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 2) RESTART = true by apply/is_op_fetch.
    have HGG' : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 3) GRAB = true by apply/is_op_fetch.
    have HGR := is_op_fetch_false _ _ _ GRABREC HGG ltac:(discriminate).
    have HM := is_op_fetch_false _ _ _ MAKEACCU HGG ltac:(discriminate).
    have E1 : (prog_lpos ge (rs_lam R) l + 2 + 1 = prog_lpos ge (rs_lam R) l + 3)%Z by lia.
    have E2 : (prog_lpos ge (rs_lam R) l + 2 + 2 = prog_lpos ge (rs_lam R) l + 4)%Z by lia.
    rw /is_accumulate HA /kind_of_closure HG' HR' E1 HGR HM /closure_arity HR' E1 HGG' E2.
    rw operand_fetch Ha.
    change (#|_ :: ws|) with (S #|ws|).
    by do 2 (split => //); congr Some; lia.
- (* vr_cofix_body: the body closure of [mk_cofix_body], the RESTART
     before the GRAB of the body *)
  match goal with H : cofix_code _ _ _ _ _ _ _ _ |- _ => rename H into Hcc end.
  match goal with H : Forall2 _ vs ws |- _ => rename H into Hws end.
  match goal with
  | Hd : nth_error _ _ = Some (?ty, ?bd), Hl : nth_error _ _ = Some ?l,
    Hdec : decompose_Llam _ = (?ids, _) |- _ =>
      have [ids' [b' [l' [st [body [st' [mx [Hd' [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] :=
        (proj1 (proj2 (proj2 Hcc))) _ _ _ Hd;
      rw Hdec in Hd'; case: Hd' => ? ?; subst ids' b';
      rw Hl in Hl'; case: Hl' => ?; subst l'
  end.
  have Hlen := Forall2_length Hws.
  eexists _, n, _; split; first reflexivity. split; first lia.
  match goal with H : (n + #|vs|)%nat = #|?ids| |- _ => rename H into HN end.
  match goal with H : nth_error _ _ = Some ?l |- _ =>
    match type of Hpl with context [add_grab _ l _] => rename l into lb end end.
  have [Hrs [Hg Ha]] := add_grab_words _ _ _ _ _ _ _ _ Hpl ltac:(lia).
  have E1 : (prog_lpos ge (rs_lam R) lb - 1 + 1 = prog_lpos ge (rs_lam R) lb)%Z by lia.
  have E2 : (prog_lpos ge (rs_lam R) lb - 1 + 2 = prog_lpos ge (rs_lam R) lb + 1)%Z by lia.
  have HR : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) lb - 1) RESTART = true by apply/is_op_fetch.
  have HG : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) lb) GRAB = true by apply/is_op_fetch.
  have HA := is_op_fetch_false _ _ _ ACCUMULATE Hrs ltac:(discriminate).
  have HG' := is_op_fetch_false _ _ _ GRAB Hrs ltac:(discriminate).
  have HGR := is_op_fetch_false _ _ _ GRABREC Hg ltac:(discriminate).
  have HM := is_op_fetch_false _ _ _ MAKEACCU Hg ltac:(discriminate).
  rw /is_accumulate HA /kind_of_closure HG' HR E1 HGR HM /closure_arity HR E1 HG E2.
  rw operand_fetch Ha.
  change (#|_ :: _ :: ws|) with (S (S #|ws|)).
  by do 2 split => //; congr Some; lia.
Qed.

End Code.
