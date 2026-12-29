(** * Head normal forms of words read as L1 values

    [whd_val3] (Refine/ConvL3.v, [Vmvalues.whd_val]) on a word that
    represents an L1 value ready for the comparison ([conv_ready]) reads
    as that value ([whd_reads]); the stack of an accumulator is ready;
    the arity [rocq_closure_arity] reads from a closure is its L1 arity. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvL3Read ConvL3Code.
From VMC.Lambda Require Import Syntax Eval Conv Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section Whd.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.
Variables (ge : glob_env) (D : odec).

(** The stack [whd_accu] builds on a ready stack is ready (by recursion
    on the atom: [ar_switch] gives the readiness of the scrutinee and the
    clauses of [switch_ready]; there is no fixpoint atom; a projection
    atom only adds its index; a sort consumes its instance, a constant
    and an inductive type keep it in front of their stack). *)
Lemma accu_ready_gen k : forall a args stk,
  conv_ready Σ k (Vaccu a args) -> Forall (zip_ready Σ k) stk ->
  stack_ready Σ k (whd_accu a args stk).1 (whd_accu a args stk).2.
Proof.
have Hst : forall a' stk', Forall (zip_ready Σ k) stk' -> stack_ready Σ k a' stk'.
  move=> a' stk' H; case: a' => [n|?????|s|ind|?????|??|kn] //;
  case: stk' H => [|[[|[] vs]|? ? ? ?|? ? ? ?|?] stk'] H //=;
  move=> H0; inversion H0 as [|? ? Hz Hs0]; subst; constructor => //= v Hv; apply: Hz; by right.
have Hpush : forall args stk, (forall v, In v args -> conv_ready Σ k v) ->
    Forall (zip_ready Σ k) stk ->
    Forall (zip_ready Σ k) (match args with [] => stk | _ :: _ => Zapp args :: stk end).
  by move=> [|v args] stk H1 H2 //; constructor.
fix IH 1 => a args stk Hr Hs.
inversion Hr as [| | |k' a' args' Ha Hargs Happ|]; subst; clear Happ Hr.
case: a Ha Hargs => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs|n acc|kn] Ha Hargs /=.
- exact: Hpush Hargs Hs.
- move: Hargs => /= Hargs.
  case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''|?|? ?] Ha //=.
  all: inversion Ha; subst.
  by apply: IH => //; constructor => //; exact: Hpush.
- case: args Hargs => [|v args] Hargs /=.
  + case: stk Hs => [|[[|[] vs]|? ? ? ?|? ? ? ?|?] stk] Hs //=.
    move=> H0; inversion H0 as [|? ? Hz Hs0]; subst; apply: Hpush => // w Hw; apply: Hz; by right.
  + case: v Hargs => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u|? ?] Hargs /=;
      try exact: (Hpush (_ :: _) stk Hargs Hs).
    exact: Hpush.
- case: args Hargs => [|v args] Hargs /=; first exact: (Hst (Aind ind) stk Hs).
  case: v Hargs => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u|? ?] Hargs /=;
    try exact: (Hpush (_ :: _) stk Hargs Hs).
  by constructor => //=; exact: Hargs.
- move: Hargs => /= Hargs.
  case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''|?|? ?] Ha //=.
  all: by inversion Ha.
- move: Hargs => /= Hargs.
  case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''|ρ' defs' i' args''|?|? ?] Ha //=.
  all: inversion Ha; subst.
  by apply: IH => //; constructor => //; exact: Hpush.
- case: args Hargs => [|v args] Hargs /=; first exact: (Hst (Aconst kn) stk Hs).
  case: v Hargs => [? ? ?|?|? ?|? ?|? ? ? ?|? ? ? ?|u|? ?] Hargs /=;
    try exact: (Hpush (_ :: _) stk Hargs Hs).
  by constructor => //=; exact: Hargs.
Qed.

Lemma accu_ready k a args lh lstk :
  conv_ready Σ k (Vaccu a args) -> whd_accu a args [] = (lh, lstk) ->
  stack_ready Σ k lh lstk.
Proof.
move=> Hr Hw. have := accu_ready_gen k a args [] Hr (Forall_nil _).
by rw Hw.
Qed.

(** An L1 closure is related to an L2 closure with a code position. *)
Lemma vrel_clos_shape (R : rside) sl X ρ n b x :
  rs_vrel ge R sl (sn_W X) (Vclos ρ n b) x ->
  exists p info env, x = Values.Vclos (Values.Cpos p) info env.
Proof. rw /rs_vrel => H; inversion H; subst; by do 3 eexists. Qed.

(** The closure block a closure value is represented by. *)
Lemma rrepr_clos (R : rside) X h p info env w :
  rrepr R X h (Values.Vclos (Values.Cpos p) info env) w ->
  closure_of h w = Some (p, 2 + length env).
Proof.
move=> H; inversion H as [| | |cp info' env' b c ws Hb Hc Hws| | | | | | | | | ]; subst.
rw /closure_of Hb stdpp.decidable.bool_decide_eq_true_2 //=.
move: Hc => /= ->. by have -> := Forall2_length Hws.
Qed.

Lemma clos_arity_reads (R : rside) sl X h f ρ n b a :
  side_ok ge D (ccode Σ) R -> rreads ge R sl X h f (Vclos ρ n b) ->
  closure_arity3 (rs_side ge R) h f = Some a -> a = Z.of_nat n /\ 0 < n.
Proof.
move=> Hok [x [Hx Hv]].
have [p [info [env Ex]]] := vrel_clos_shape R sl X ρ n b x Hv. subst x.
have [ρ' [n' [b' [[_ <- _] [Hn [_ [_ Har]]]]]]] := vrel_clos_pos ge R sl X h _ p info env f Hv Hx ltac:(by move=> ????).
rw /closure_arity3 (rrepr_clos R X h p info env f Hx) /= /rs_side /= Har.
by move=> [<-].
Qed.

(** ** Reading accumulators *)

(** Inversions of the representation of a block and of a payload. *)
Lemma rrepr_block (R : rside) X h t vs b :
  rrepr R X h (Values.Vblock t vs) (Model.WPtr b) ->
  exists ws, base.lookup b h = Some (Model.Block t ws) /\ Forall2 (rrepr R X h) vs ws.
Proof. rw /rrepr => H; inversion H; subst; by eauto. Qed.

Lemma rrepr_foreign (R : rside) X h key w :
  rrepr R X h (Values.Vforeign key) w -> w = rs_fw R key.
Proof. rw /rrepr => H; by inversion H. Qed.

(** Fields related in L2 and represented in L3 read as the L1 fields. *)
Lemma reads_of (R : rside) sl X h vs xs ws :
  Forall2 (rs_vrel ge R sl (sn_W X)) vs xs -> Forall2 (rrepr R X h) xs ws -> Forall2 (rreads ge R sl X h) ws vs.
Proof.
move=> H; elim: H ws => [|v x vs' xs' Hvx _ IH] ws Hw; inversion Hw; subst; constructor.
- by exists x.
- exact: IH.
Qed.

Lemma reads_ofU (R : rside) sl X h vs xs ws :
  Forall2 (fun v x => rs_vrel ge R sl (sn_W X) v x \/ uinst_rel ge v x) vs xs ->
  Forall2 (rrepr R X h) xs ws -> Forall2 (rreadsU ge R sl X h) ws vs.
Proof.
move=> H; elim: H ws => [|v x vs' xs' Hvx _ IH] ws Hw; inversion Hw; subst; constructor.
- by exists x.
- exact: IH.
Qed.

(** The atom and the arguments of an accumulator block. *)
(** An accumulator that is not a bare slot is not a function of a block. *)
Lemma vrel_accu_not_infix (R : rside) sl X la args x :
  rs_vrel ge R sl (sn_W X) (Vaccu la args) x -> ~ slot sl (Vaccu la args) ->
  forall cps env j, x <> Values.Vinfix cps env j.
Proof.
move=> Hv Hns cps env j Ex; subst x; inversion Hv; subst.
by apply: Hns; eexists; split.
Qed.

Lemma accu_fields (R : rside) sl X h x b la args f0 f1 ba args3 :
  rrepr R X h x (Model.WPtr b) -> rs_vrel ge R sl (sn_W X) (Vaccu la args) x ->
  (forall cps env j, x <> Values.Vinfix cps env j) ->
  base.lookup b h = Some (Model.Block Model.Closure_tag (f0 :: f1 :: Model.WPtr ba :: args3)) ->
  exists wa, rs_arel ge R sl (sn_W X) la wa /\ rrepr R X h wa (Model.WPtr ba) /\
    Forall2 (rreadsU ge R sl X h) args3 args.
Proof.
rw /rs_vrel => Hx Hv Hni Hb; inversion Hv as [| | | | a' args' wa ws Ha Hargs| | | | | | | |]; subst;
  last by case: (Hni _ _ _ erefl).
move: Hx; rw /rrepr /Values.accu_of => Hx.
inversion Hx as [| | |cp info env b' c ws' Hb' Hc Hws| | | | | | | | | ]; subst.
move: Hb'; rw Hb => -[*]; subst.
inversion Hws as [|? ? ? ? Hwa Hrest]; subst.
exists wa; split => //; split => //. exact: reads_ofU Hargs Hrest.
Qed.

(** What the block of an atom holds. *)
Definition atom_shape (R : rside) sl (X : snap) (h : heap) (la : atom) (T : Z) (fs : list Model.word) : Prop :=
  match la with
  | Arel n => T = 0%Z /\ ((exists key, fs = [rs_fw R key] /\ rs_ak R key = n /\
        forall kn, key <> ge_const_key ge kn) \/
      exists bk, fs = [Model.WPtr bk] /\
        base.lookup bk h = Some (Model.Block Values.relkey_tag [Model.WInt (Z.of_nat n)]))
  | Asort s => T = 2%Z /\ fs = [rs_fw R (ge_sort_key ge s)]
  | Aind ind => T = 1%Z /\ fs = [rs_fw R (ge_ind_key ge ind)]
  | Aconst kn => T = 0%Z /\ fs = [rs_fw R (ge_const_key ge kn)]
  | Aswitch acc ci ρ pt brs => T = 5%Z /\ exists wacc xz a' z, fs = [a'; z] /\
      rs_vrel ge R sl (sn_W X) acc wacc /\ rrepr R X h wacc a' /\ rrepr R X h xz z /\
      rs_arel ge R sl (sn_W X) (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [wacc; xz])
  | Afix acc ρ defs i args => T = 4%Z /\ exists wacc a' bf c0 inf wf fargs,
      fs = [a'; Model.WPtr bf] /\ rs_vrel ge R sl (sn_W X) acc wacc /\ rrepr R X h wacc a' /\
      base.lookup bf h =
        Some (Model.Block Model.Closure_tag (Model.WCode c0 :: Model.WInt inf :: wf :: fargs)) /\
      rreads ge R sl X h wf (Vfix ρ defs i []) /\ Forall2 (rreads ge R sl X h) fargs args
  | Aproj n acc => T = 3%Z /\ exists wacc a',
      fs = [Model.WInt (Z.of_nat n); a'] /\ rs_vrel ge R sl (sn_W X) acc wacc /\ rrepr R X h wacc a'
  end.

Lemma atom_shape_of (R : rside) sl X h la wa ba T fs :
  rs_arel ge R sl (sn_W X) la wa -> rrepr R X h wa (Model.WPtr ba) ->
  base.lookup ba h = Some (Model.Block T fs) -> atom_shape R sl X h la T fs.
Proof using Type.
move=> Ha Hr Hb; inversion Ha; subst;
  move/rrepr_block: Hr => [ws0 [Hb' Hws]]; move: Hb'; rw Hb => -[-> ->] /=.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  move/rrepr_foreign: Hf => ->. split => //. by left; exists k.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- (* [Aid (ConstKey kn)]: the payload is the foreign word of the constant's key *)
  inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  by move/rrepr_foreign: Hf => ->.
- (* [Aid (RelKey n)] of the atom table: the payload is a block of tag 2 *)
  inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil; subst.
  split => //; right.
  inversion Hf as [| |? ? bk ws1 Hbk Htg Hfs| | | | | | | | | | ]; subst.
  inversion Hfs as [|? ? ? ? Hi Hnil1]; subst. inversion Hnil1; subst. inversion Hi; subst.
  (* the level, an operand of MAKEACCU, is below [2 ^ 31]: its immediate
     reads back as itself *)
  exists bk; split => //. rw -(PrimInt.imm_of_int_nat n); [exact: Hbk|lia].
- inversion Hws as [|? ? ? ? Hf Hnil]; subst. inversion Hnil as [|? ? ? ? Hz Hnil']; subst.
  inversion Hnil'; subst. split => //. by do 4 eexists; eauto.
- (* a fixpoint stuck on its recursive argument: GRABREC's [ATOM_FIX_TAG] block *)
  inversion Hws as [|? a' ? ? Hacc Hnil]; subst. inversion Hnil as [|? z ? ? Hz Hnil']; subst.
  inversion Hnil'; subst. split => //.
  inversion Hz as [| | |cp info env bf c0 ws1 Hbf Hc0 Hws1| | | | | | | | | ]; subst.
  inversion Hws1 as [|? wf ? fargs Hwf Hfargs]; subst.
  exists wacc, a', bf, c0, Values.closure_info, wf, fargs; split => //.
  split; first by match goal with H : vrelW _ _ _ _ _ _ _ acc wacc |- _ => exact: H end.
  do 2 (split => //); split.
  + eexists; split; first exact: Hwf.
    match goal with Hfc : fix_code _ _ _ _ _ _ _ _ _, Hmo : mode_ok _ _,
                    Hwl : is_true (wf_lamM _ _ (Lfix _ _)), Huf : univ_fv _ _ _ _ |- _ =>
      by apply: Sim.vr_fix (Hfc) (Hmo) (Hwl) _ (Huf) end.
  + match goal with Ha : Forall2 _ args ws |- _ => exact: reads_of R sl X h _ _ _ Ha Hfargs end.
- (* a projection stuck on an accumulator: PROJ's [ATOM_PROJ_TAG] block *)
  inversion Hws as [|? wn ? ? Hn Hnil]; subst. inversion Hnil as [|? a' ? ? Hacc Hnil']; subst.
  inversion Hnil'; subst. inversion Hn; subst. split => //.
  (* the index, an operand of PROJ, is below [2 ^ 31] *)
  rw PrimInt.imm_of_int_nat; last lia.
  by exists wacc, a'.
Qed.

(** The arguments of an accumulator pushed on a stack. *)
Lemma push_reads (R : rside) sl X h args3 args stk3 stk :
  Forall2 (rreadsU ge R sl X h) args3 args -> Forall2 (zip_reads ge R sl X h) stk3 stk ->
  Forall2 (zip_reads ge R sl X h) (ConvL3.push_args args3 stk3) (Conv.push_args args stk).
Proof. by case=> [|w v ws vs Hwv Hwsvs] Hs //=; constructor => //=; constructor. Qed.

End Whd.

End PrimTable.
