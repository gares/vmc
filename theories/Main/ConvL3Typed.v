(** * The L3 conversion test refines [conv_val_m] on typed values

    [ConvL3Sound.conv3_refines] assumes [conv_ready] of the two values:
    every re-entry of the comparison has an L1 run, recursively. Here that
    hypothesis is replaced by [vready] (Main/ReadyDefs.v), which follows
    from typing ([ReadyClos.typed_vready]): each re-entry of the L3
    derivation is an L3 run that reached [final], so its L1 run exists
    as soon as L1 does not go wrong there (Main/ConvL3Back.v), and typing
    gives that (Main/ReadyClos.v for closures, Main/ReadySwitch.v for
    stuck matches); the results are typed again, hence [vready].

    The fragment the model reads, which [conv_ready] also asserted, is
    obtained as follows: no fixpoint value is ever read as a head normal
    form (its word is a GRABREC closure, [whd_val3_nofix]); stuck matches
    are stuck on accumulators ([vready], from [swok], which evaluation
    keeps); the non-constant constructors of a matched inductive type
    have tags below [last_non_constant_constructor_tag] ([wf_lam] of the
    compiled match, recorded by [Sim.switch_code], and
    [ReadySwitch.sw_branch_reentry]).

    [conv3_refines_typed] is [conv3_refines] with [vready] in place of
    [conv_ready]. The proof follows [conv3_refines_all] node by node. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICWeakeningTyp PCUICGeneration.
From VMC.Machine Require Values Machine.
From VMC.Machine Require Import Opcodes.
From VMC.Compile Require SimEmit.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram SimBack Progress.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvM ConvL3Read ConvL3Code ConvL3Whd
  ConvL3Reentry ConvL3Sound ReadyDefs ReadyClos ReadySwitch ConvL3Back.
From VMC.Lambda Require Import Syntax Eval ConvLift Conv.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** ** Readiness is kept under more fresh variables *)

Scheme vready_mut := Induction for vready Sort Prop
  with aready_mut := Induction for aready Sort Prop.

Section Weaken.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Variable (sl : nat -> Prop).

Lemma typed_at_weaken K j v : typed_at Σ sl K v -> ok K v -> typed_at Σ sl (K + j) v.
Proof.
move=> [Ξ [t [HK [Hd [[T HT] Hsl]]]]] Ho.
have Hw : wf_local Σ (Ξ ,,, sprop_ctx j) by apply: wf_local_sprop; exact: typing_wf_local HT.
exists (Ξ ,,, sprop_ctx j), (lift j 0 t).
split; first by rw app_context_length sprop_ctx_length HK; lia.
split; first by have := den_liftk Σ K 0 j v t; rw !Nat.add_0_r; apply.
split; last exact: slots_ok_app Σ wfΣ sl _ _ Hw Hsl.
exists (lift0 j T).
by have := weakening Σ Ξ (sprop_ctx j) _ _ wfΣ Hw HT; rw sprop_ctx_length.
Qed.

Lemma fix_typed_weaken K j ρ defs i args :
  fix_typed Σ sl K ρ defs i args -> fix_typed Σ sl (K + j) ρ defs i args.
Proof.
move=> [Ht [Ho Hs]]; split; first exact: typed_at_weaken.
split => //; move: Ho; rw /ok => /andP [-> Hl].
exact: (levels_lt_mono_all K (K + j) ltac:(lia)).1 _ Hl.
Qed.

Lemma vready_weaken_all K j :
  (forall v, vready Σ sl K v -> vready Σ sl (K + j) v) /\
  (forall a, aready Σ sl K a -> aready Σ sl (K + j) a).
Proof.
have H := vready_mut _ Σ sl K (fun v _ => vready Σ sl (K + j) v) (fun a _ => aready Σ sl (K + j) a).
have H' := aready_mut _ Σ sl K (fun v _ => vready Σ sl (K + j) v) (fun a _ => aready Σ sl (K + j) a).
split; [apply: H|apply: H'].
all: try (by move=> ρ n b Hc; constructor; exact: clos_typed_weaken Hc).
all: try (by move=> *; constructor).
all: try (by move=> tag vs _ IH; constructor).
all: try (by move=> a args _ IHa _ IH; constructor).
all: try (by move=> ρ defs i args Hf _ IH; constructor => //; exact: fix_typed_weaken).
all: try (by move=> acc ρ defs i args _ IH Hns Hf _ IHa; constructor => //; exact: fix_typed_weaken).
all: by move=> a args ci ρ pt brs _ IH Hns Hs; constructor => //; exact: sw_typed_weaken Hs.
Qed.

Lemma vready_weaken K j v : vready Σ sl K v -> vready Σ sl (K + j) v.
Proof. exact: (vready_weaken_all K j).1. Qed.

Lemma vready_fresh K k : vready Σ sl K (fresh_var k).
Proof. by constructor => //; constructor. Qed.

End Weaken.

(** ** Fixpoints have no head normal form in the model

    A block of mutual fixpoints is represented by a pointer to the code
    of one of its functions, which starts with GRABREC ([add_grabrec]),
    and a fixpoint partially applied by a closure whose code is the
    RESTART before it: [rocq_kind_of_closure] says [VCfix] or
    [VCfix_partial], for which [whd_val3] (as [Vmvalues.whd_val] on 9.3.1
    restricted to the comparison of [vconv.ml] modelled here) has no
    rule; a pointer into the middle of the block ([WInfix]) has none
    either. So the comparison never reads a fixpoint value. *)

Lemma add_grabrec_entry ge c gd lpos r N lbl X q :
  SimEmit.placed ge c gd lpos q (emit_code (add_grabrec r N lbl X)) ->
  VMC.Machine.Machine.fetch c (lpos lbl) = Some (Emit.op GRABREC) /\
  (~~ ((N =? 1) && (r <? N)) -> VMC.Machine.Machine.fetch c (lpos lbl - 1) = Some (Emit.op RESTART)).
Proof.
rw /add_grabrec; case: ifP => H /=.
- by move=> [El [Hg _]]; rw El; split => // /negP.
- move=> [Hr [El [Hg _]]]; rw El; split => //.
  by move=> _; have -> : (q + 1 - 1 = q)%Z by lia.
Qed.

Section Fix.
Variables (ge : glob_env).

Lemma whd_val3_nofix (R : rside) sl h w ρ defs i args d :
  rreads ge R sl h w (Vfix ρ defs i args) -> whd_val3 (rs_side ge R) h w d -> False.
Proof.
move=> [x [Hx Hv]] Hw; move: Hv; rw /rs_vrel => Hv.
inversion Hv as [| | | | |? ? ? lbls FVT fvs tcs Hfc Hwf HFV
                 |? ? ? ? lbls FVT fvs tcs ws dd l Hfc Hwf HFV Hd Hl Hne Hle Hws| | |]; subst.
- (* a block of fixpoints: a pointer to the code of function [i] *)
  move: Hx; rw /rrepr /fixv => Hx.
  inversion Hx as [| | | | | | |cps env i' b cs ws Hb Hcs Henv Hi|]; subst.
  clear Hv Hx; case: i Hi Hb Hw Hfc Hwf HFV => [|i] Hi Hb Hw Hfc Hwf HFV; last first.
    have Hne : (3 * Z.of_nat (S i))%Z <> 0%Z by lia.
    by move: Hw; rw /Model.ptr_word (stdpp.decidable.bool_decide_false _ Hne) => Hw; inversion Hw.
  have E0 : (3 * Z.of_nat 0)%Z = 0%Z by [].
  move: Hw; rw /Model.ptr_word (stdpp.decidable.bool_decide_true _ E0) => Hw.
  move: Hi; rw !length_map => Hi.
  case Elb: lbls Hcs Hi => [|l0 lbls'] Hcs Hi; first by move: Hi => /=; lia.
  rw /= in Hcs.
  inversion Hcs as [|? c0 ? cs' Hc0 Hcs']; subst.
  have [Hlen [_ [Hall _]]] := Hfc.
  have [d0 Ed0] : exists d0, nth_error defs 0 = Some d0.
    case E: (nth_error defs 0) => [d1|]; first by exists d1.
    by move/nth_error_None: E; rw -Hlen /=; lia.
  have [ids [b0 [l [st [body [st' [mx [_ [Hl [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Ed0.
  case: Hl => ?; subst l.
  have [Hg _] := add_grabrec_entry _ _ _ _ _ _ _ _ _ Hpl.
  have Ec0 : c0 = prog_lpos ge (rs_lam R) l0 by assumption.
  subst c0.
  set cc := prog_lpos ge (rs_lam R) l0.
  have [fs' Efs] : exists fs', Model.rec_funs (cc :: cs') ++ ws = Model.WCode cc :: fs'.
    have := Model.rec_funs_code (cc :: cs') ws 0 ltac:(rw /=; lia).
    by case: (Model.rec_funs _ ++ ws) => [|x fs'] //= [->]; exists fs'.
  rw Efs in Hb.
  inversion Hw as [| |b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
    subst; move: Hb1; rw Hb => -[].
  + by rw /Model.Closure_tag.
  + by move=> Et _; subst t1; case: Hpt => _ [].
  + move=> Ec _; subst c1; move: Hk1; rw /kind_of_closure.
    rw (is_op_fetch_false _ _ _ GRAB Hg) //.
    rw (is_op_fetch_false _ _ _ RESTART Hg) //.
    by rw (proj2 (is_op_fetch _ _ _) Hg).
  + move=> Ec _; subst c1.
    by move: Hia; rw /is_accumulate (is_op_fetch_false _ _ _ ACCUMULATE Hg).
- (* a partial application: the closure of the RESTART before the code *)
  move: Hx; rw /rrepr => Hx.
  inversion Hx as [| | |cp info env b c0 ws0 Hb Hc Hws0| | | | |]; subst.
  rw /= in Hc; subst c0.
  have [_ [_ [Hall _]]] := Hfc.
  have [ids [b0 [l' [st [body [st' [mx [Hdec [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd.
  rw Hl in Hl'; case: Hl' => ?; subst l'.
  have [Hg Hr] := add_grabrec_entry _ _ _ _ _ _ _ _ _ Hpl.
  have Hr' : VMC.Machine.Machine.fetch (rs_prog ge R) (prog_lpos ge (rs_lam R) l - 1) = Some (Emit.op RESTART).
    apply: Hr; apply/negP => /andP [/Nat.eqb_eq E1 /Nat.ltb_lt E2].
    have : 0 < #|args| by case: (args) Hne => [|? ?] //= _; lia.
    lia.
  have E : (prog_lpos ge (rs_lam R) l - 1 + 1 = prog_lpos ge (rs_lam R) l)%Z by lia.
  inversion Hw as [| |b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
    subst; move: Hb1; rw Hb => -[].
  + by rw /Model.Closure_tag.
  + by move=> Et _; subst t1; case: Hpt => _ [].
  + move=> Ec _; subst c1; move: Hk1; rw /kind_of_closure.
    rw (is_op_fetch_false _ _ _ GRAB Hr') // (proj2 (is_op_fetch _ _ _) Hr') E.
    by rw (proj2 (is_op_fetch _ _ _) Hg).
  + move=> Ec _; subst c1.
    by move: Hia; rw /is_accumulate (is_op_fetch_false _ _ _ ACCUMULATE Hr').
Qed.

End Fix.

(** ** The stack of an accumulator, and head normal forms *)

Section Whd.
Context {cf : checker_flags} (Σ : global_env_ext).
Variables (ge : glob_env) (D : odec) (sl : nat -> Prop).

Definition zip_vready (k : nat) (z : zipper) : Prop :=
  match z with
  | Zapp vs => forall v, In v vs -> vready Σ sl k v
  | Zswitch ci ρ pt brs => sw_typed Σ sl k ci ρ pt brs
  | Zfix ρ defs i args => fix_typed Σ sl k ρ defs i args /\ forall v, In v args -> vready Σ sl k v
  end.

Lemma vready_accu_inv k a args :
  vready Σ sl k (Vaccu a args) -> aready Σ sl k a /\ forall v, In v args -> vready Σ sl k v.
Proof. by move=> H; inversion H. Qed.

Lemma aready_switch_inv k a args ci ρ pt brs :
  aready Σ sl k (Aswitch (Vaccu a args) ci ρ pt brs) ->
  vready Σ sl k (Vaccu a args) /\ ~ slot sl (Vaccu a args) /\ sw_typed Σ sl k ci ρ pt brs.
Proof. by move=> H; inversion H. Qed.

Lemma aready_fix_inv k acc ρ defs i args : aready Σ sl k (Afix acc ρ defs i args) ->
  vready Σ sl k acc /\ ~ slot sl acc /\ fix_typed Σ sl k ρ defs i args /\
  forall v, In v args -> vready Σ sl k v.
Proof. by move=> H; inversion H. Qed.

Lemma accu_vready_gen k : forall a args stk,
  vready Σ sl k (Vaccu a args) -> Forall (zip_vready k) stk ->
  Forall (zip_vready k) (whd_accu a args stk).2.
Proof.
fix IH 1 => a args stk Hr Hs.
have [Ha Hargs] := vready_accu_inv _ _ _ Hr.
have Hs' : Forall (zip_vready k) (match args with [] => stk | _ :: _ => Zapp args :: stk end).
  by case: (args) Hargs => [|v args'] Hargs //; constructor.
clear Hr Hargs; case: a Ha Hs' => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs] Ha Hs' /=; try by [].
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''] Ha //=.
  have [Hr' [_ Hsw]] := aready_switch_inv _ _ _ _ _ _ _ Ha.
  by apply: IH => //; constructor.
- case: acc Ha => [ρ' n' b'|n'|t' vs'|a'' args''|ρ' defs' i' args''] Ha //=.
  have [Hr' [_ [Hft Hfa]]] := aready_fix_inv _ _ _ _ _ _ Ha.
  by apply: IH => //; constructor.
Qed.

Lemma accu_vready k a args lh lstk :
  vready Σ sl k (Vaccu a args) -> whd_accu a args [] = (lh, lstk) -> Forall (zip_vready k) lstk.
Proof.
move=> Hr Hw. have := accu_vready_gen k a args [] Hr (Forall_nil _).
by rw Hw.
Qed.


(** [ConvL3Whd.whd_accu3_reads] with [vready]. *)
Lemma whd_accu3_reads_r (R : rside) h w stk3 a3 stk3' :
  whd_accu3 h w stk3 a3 stk3' ->
  forall k la args x stk, rrepr R h x w -> rs_vrel ge R sl (Vaccu la args) x ->
  (forall cps env j, x <> Values.Vinfix cps env j) ->
  vready Σ sl k (Vaccu la args) -> Forall2 (zip_reads ge R sl h) stk3 stk ->
  atom_reads ge R h a3 (whd_accu la args stk).1 /\
  Forall2 (zip_reads ge R sl h) stk3' (whd_accu la args stk).2.
Proof.
elim=> [b f0 f1 ba args3 s3 p Hb Hba|b f0 f1 ba args3 s3 p Hb Hba
       |b f0 f1 ba args3 s3 p Hb Hba Hnil|b f0 f1 ba args3 s3 a' z a0 s3' Hb Hba _ IH]
  k la args x stk Hx Hv Hni Hr Hs;
  have [wa [Ha [Hwa Hargs]]] := accu_fields ge R sl h x b la args f0 f1 ba args3 Hx Hv Hni Hb;
  have := atom_shape_of ge R sl h la wa ba _ _ Ha Hwa Hba;
  have Hp := push_reads ge R sl h args3 args s3 stk Hargs Hs;
  case: la Hr Ha {Hv} => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs] Hr Ha //= [Ht Hsh] //.
- case: Hsh => [[key [[->] Hk]]|[bk [[->] Hbk]]];
    (split; [by [left; exists key|right; exists bk] | exact: Hp]).
- case: Hsh => ->. by split => //; exact: Hp.
- case: Hsh => ->. rw Hnil in Hp. by split => //; exact: Hp.
- move: Hsh => [wacc [xz [a1 [z1 [Ez [Hacc [Hwacc [Hxz Hsw]]]]]]]].
  case: Ez => ? ?; subst a1 z1.
  inversion Hr as [| | |? ? Har _|]; subst.
  inversion Har as [| | |a'' args'' ci0 ρ0 pt0 brs0 Hr' Hns' _|]; subst.
  apply: (IH k a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl _ _ _ Hacc Hns'.
  + constructor => //=. by exists (Vaccu a'' args''), wacc, xz.
Qed.

(** [ConvL3Whd.whd_val3_reads] with [vready]. *)
Lemma whd_val3_reads_r (R : rside) h w v k d :
  side_ok ge D R -> rreads ge R sl h w v -> vready Σ sl k v ->
  whd_val3 (rs_side ge R) h w d -> whd_reads ge R sl h d v.
Proof.
move=> Hok Hrd Hr Hw; have [x [Hx Hv]] := Hrd.
case: v Hv Hr Hrd => [ρ n b|n|t vs|la args|ρ defs i args] Hv Hr Hrd.
- have [p [info [env Ex]]] := vrel_clos_shape ge R sl ρ n b x Hv. subst x.
  have [ρ' [n' [b' [Ev [Hn [Hacc [Hk _]]]]]]] := vrel_clos_pos ge R sl h _ p info env w Hv Hx
    ltac:(by move=> ????).
  move: (Hx); rw /rrepr => Hx'.
  inversion Hx' as [| | |cp info' env' b0 c ws Hb Hc Hws| | | | |]; subst.
  move: Hc => /= ?; subst c. rw /Model.Closure_tag in Hb.
  inversion Hw as [n0|t0 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
    subst; rw Hb in Hb1; case: Hb1 => *; subst; try done.
  + by exfalso; case: Hpt => _ [H _]; apply: H.
  + split; first by eexists; split; eassumption.
    by exists ρ, n, b.
  + by move: Hia; rw /rs_side /= Hacc.
- move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv; subst. inversion Hx; subst. inversion Hw; subst.
  rw /= Nat2Z.id. split => //. lia.
- move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [|t' vs' ws Ht Hne Hvs| | | | | | | |]; subst.
  rw /last_non_constant_constructor_tag in Ht.
  inversion Hx as [|t0|t0 fs b0 ws' Hb Hws| | | | | |]; subst.
  + (* an atom: [vr_block] has fields *)
    by inversion Hvs; subst.
  + have Hrd' := reads_of ge R sl h _ _ _ Hvs Hws.
    inversion Hw as [n0|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
      subst; rw Hb in Hb1; case: Hb1 => *; subst.
    * have -> : t = 0 by lia.
      inversion Hrd' as [|? vd ? vs1 Hd Hrd1]; subst.
      inversion Hrd1 as [|? vc ? vs2 Hc Hrd2]; subst. inversion Hrd2; subst.
      by exists vd, vc.
    * exists vs. rw Nat2Z.id. split => //. split => //. case: Hpt => ? _. lia.
    * unfold Model.Closure_tag in *. lia.
    * unfold Model.Closure_tag in *. lia.
- have Hx0 := Hx. move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [| | | |a' args' wa ws Ha Hargs| | | |n0 cps env j p q Hsn Hj Hdec|]; subst.
  + move: Hx; rw /Values.accu_of => Hx.
    inversion Hx as [| | |cp info env b0 c ws' Hb Hc Hws| | | | |]; subst.
    move: Hc => /= ?; subst c. rw /Model.Closure_tag in Hb.
    inversion Hw as [n0|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
      subst; rw Hb in Hb1; case: Hb1 => *; subst; try done.
    * by exfalso; case: Hpt => _ [H _]; apply: H.
    * move: Hia. rw /rs_side /= /is_accumulate /is_op stdpp.decidable.bool_decide_eq_true_2 //.
      exact: (so_acc _ _ _ Hok).
    * have [H1 H2] := whd_accu3_reads_r R h _ _ _ _ Hwa k la args _ [] Hx0 Hv
        ltac:(by move=> ????) Hr (Forall2_nil _).
      split; first by eexists; split; eassumption.
      exists la, args, (whd_accu la args []).1, (whd_accu la args []).2.
      by rw -surjective_pairing.
  + (* a function slot: its code is MAKEACCU, which [whd_val3] does not read
       as a function nor as an accumulator *)
    exfalso; have [Hf _] := decode_makeaccu _ _ _ _ Hdec.
    inversion Hx as [| | | | | | |cps' env' j' b cs ws' Hb Hcs Henv Hi|]; subst.
    have [c0 [Hc0 Hrc]] := Forall2_nth_error_Some _ _ Hcs Hj.
    rw /Repr.repr_cp in Hrc; subst c0.
    have Hc0' : stdpp.base.lookup_total j cs = p by rw (lookup_total_nth _ _ _ Hc0).
    have Hj' : (j < length cs)%nat by rw -(Forall2_length Hcs); apply/nth_error_Some; rw Hj.
    have Hfj := Model.rec_funs_code cs ws' j Hj'.
    have HM : is_op (rs_prog ge R) p MAKEACCU = true by apply/is_op_fetch.
    have Hnot o : o <> MAKEACCU -> is_op (rs_prog ge R) p o = false.
      by move=> Ho; apply: is_op_fetch_false Hf _ => E; apply: Ho.
    have HG : is_op (rs_prog ge R) p GRAB = false by apply: Hnot.
    have HR : is_op (rs_prog ge R) p RESTART = false by apply: Hnot.
    have HGR : is_op (rs_prog ge R) p GRABREC = false by apply: Hnot.
    have HA : is_op (rs_prog ge R) p ACCUMULATE = false by apply: Hnot.
    move: Hw; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => [E0|N0] Hw;
      last by inversion Hw.
    have Ej : j = 0%nat by lia.
    subst j; move: Hc0' Hfj; rw (_ : (3 * 0 = 0)%nat) // => Hc0' Hfj.
    inversion Hw as [n1|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa];
      subst; move: Hb1; rw Hb => Hb1.
    * by inversion Hb1.
    * by inversion Hb1; subst; case: Hpt => _ [].
    * injection Hb1 => Efs; move: Hfj; rw Efs => -[Ec]; subst c1.
      by move: Hk1; rw /kind_of_closure HG HR HGR HM.
    * injection Hb1 => Efs; move: Hfj; rw Efs => -[Ec]; subst c1.
      by move: Hia; rw /is_accumulate HA.
- by exfalso; apply: (whd_val3_nofix ge R sl h w ρ defs i args d).
Qed.

End Whd.

(** ** The refinement *)

Section Sound.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Variables (ge : glob_env) (D : odec).

#[local] Abbreviation Am := (fun f vs v => apply_ok f vs v /\ machine_apply ge f vs v).

Lemma vready_block sl k t vs : vready Σ sl k (Vblock t vs) -> forall v, In v vs -> vready Σ sl k v.
Proof. by move=> H; inversion H. Qed.

(** The values of the re-entries are ready. *)
Lemma vready_of_typed sl K v :
  (typed_at Σ sl K v /\ ok K v /\ fixok v /\ swok v) \/
  (exists ρ n b, v = Vclos ρ n b /\ clos_typed Σ sl K ρ n b) -> vready Σ sl K v.
Proof.
case=> [[Ht [Ho [Hf Hs]]]|[ρ [n [b [-> Hc]]]]]; last by constructor.
exact: typed_vready Σ wfΣ sl K v Ht Ho Hf Hs.
Qed.

(** The non-constant branches of a compiled match are fewer than
    [last_non_constant_constructor_tag] ([wf_lam]). *)
Lemma arel_switch_nc (R : rside) sl acc ci ρ pt brs x :
  rs_arel ge R sl (Aswitch acc ci ρ pt brs) x ->
  #|nonconstant_branches brs| < last_non_constant_constructor_tag.
Proof.
move=> H; inversion H as [| | | |? ? ? ? ? ? typ p annot saved envv r sz FV lc lb rest _ _ Hst Hrec Hfv Hpl Hlc
  Hlb Hsz Hsc|]; subst.
have [sc [an [branch [szb [Hwf _]]]]] := Hsc.
by move: Hwf => /andP [/andP [/andP [/andP [/andP [_ _] /Nat.ltb_lt Hnb] _] _] _].
Qed.

(** [apply_whd3]: one fresh variable, the eta case. *)
Lemma eta_side_r (R : rside) sl h k d h' r v :
  side_ok ge D R -> rgd ge R h -> vready Σ sl k v ->
  whd_reads ge R sl h d v -> apply_whd3 D (rs_side ge R) h k d h' r ->
  exists w, Am v [fresh_var k] w /\ rreads ge R sl h' r w /\ rgd ge R h' /\
    vready Σ sl (S k) w /\ is_fun3 d = is_clos v.
Proof.
move=> Hok Hg Hy Hd Ha.
have [f [Hf [Haf [E Hw]]]] : exists f, rreads ge R sl h f v /\
    apply_fresh3 D (rs_side ge R) h f k 1 h' r /\
    is_fun3 d = is_clos v /\ exists w, apply_sl sl v [fresh_var k] w /\ vready Σ sl (S k) w.
{ case: Ha Hd => [f h1 r1 Haf|w0 a stk h1 r1 Haf] /=.
  - move=> [Hr [ρ [n [b Ev]]]]; subst v; exists f; do 3 (split => //).
    inversion Hy as [ρ' n' b' Hc| | | |]; subst.
    have [Hnw Hres] := clos_reentry Σ wfΣ sl k ρ n b 1 Hc ltac:(lia) ltac:(case: Hc; lia).
    have [w Hw] := back_apply3 ge D R sl h f _ k 1 h1 r1 Hok Hr Hg Haf ltac:(lia) Hnw.
    exists w; split => //; rw -Nat.add_1_r; apply: Hres.
    exact: (eval_sl_ok sl).2.2 _ _ _ Hw.
  - move=> [Hr [la [args [lh [lstk [Ev _]]]]]]; subst v; exists w0; do 3 (split => //).
    exists (Vaccu la (args ++ [fresh_var k])); split; first by apply: sl_apply_accu.
    inversion Hy as [| | |a' args' Ha' Hargs|]; subst.
    rw -Nat.add_1_r; apply: rd_accu; first exact: (vready_weaken_all Σ wfΣ sl k 1).2.
    move=> v; rw in_app_iff => -[Hv|[<-|//]]; first exact: vready_weaken Σ wfΣ sl _ _ _ (Hargs _ Hv).
    exact: vready_fresh. }
have [w [Hok1 Hy']] := Hw.
have [Hr' Hg'] := reentry_apply ge D R sl h f v k 1 h' r w Hok Hf Hg Haf Hok1.
exists w; split; last by [].
have Hok1' := (eval_sl_ok sl).2.2 _ _ _ Hok1.
by split => //; apply: machine_apply_of_ok.
Qed.

(** [decompose_vfun2] on one side: [m] fresh variables. *)
Lemma fun_side_r (R : rside) sl h k f ρ n b m h' r :
  side_ok ge D R -> rgd ge R h -> vready Σ sl k (Vclos ρ n b) ->
  rreads ge R sl h f (Vclos ρ n b) -> 0 < m -> m <= n ->
  apply_fresh3 D (rs_side ge R) h f k m h' r ->
  exists w, Am (Vclos ρ n b) (fresh k m) w /\ rreads ge R sl h' r w /\ rgd ge R h' /\
    vready Σ sl (k + m) w.
Proof.
move=> Hok Hg Hy Hf Hm Hmn Haf.
inversion Hy as [ρ' n' b' Hc| | | |]; subst.
have [Hnw Hres] := clos_reentry Σ wfΣ sl k ρ n b m Hc Hm Hmn.
have [w Hw] := back_apply3 ge D R sl h f _ k m h' r Hok Hf Hg Haf Hm Hnw.
have [Hr' Hg'] := reentry_apply ge D R sl h f _ k m h' r w Hok Hf Hg Haf Hw.
have Hw' := (eval_sl_ok sl).2.2 _ _ _ Hw.
exists w; split; first by split => //; apply: machine_apply_of_ok.
by do 2 (split => //); apply: Hres.
Qed.

#[local] Abbreviation Em := (fun ρ t v => eval_ok ρ t v /\ machine_type ge ρ t v).
#[local] Abbreviation Bm :=
  (fun ρ brs a v => run_switch_ok ρ brs a v /\ machine_branch ge ρ brs a v).
#[local] Abbreviation Tm := (fun ρ t v => eval_ok ρ t v /\ machine_fixtype ge ρ t v).

Variables (R1 R2 : rside).
Hypotheses (HR1 : side_ok ge D R1) (HR2 : side_ok ge D R2)
  (Hrtbl : forall ci, ge_rtbl ge (ci_ind ci) = Conv.rtbl Σ ci).

#[local] Abbreviation sw_reads R sl h ci ρ pt brs zw sw3 rt tc :=
  (exists acc xacc xz, rs_arel ge R sl (Aswitch acc ci ρ pt brs)
       (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
     rrepr R h xz zw /\ read_switch h zw sw3 /\ read_annot h (s3_annot sw3) rt tc).

Theorem conv3_refines_typed_all :
  (forall k h1 w1 h2 w2, conv3 (compare_sort Σ Conv) D (rs_side ge R1) (rs_side ge R2) k h1 w1 h2 w2 ->
   forall sl v1 v2, rreads ge R1 sl h1 w1 v1 -> rreads ge R2 sl h2 w2 v2 -> rgd ge R1 h1 -> rgd ge R2 h2 ->
   vready Σ sl k v1 -> vready Σ sl k v2 -> conv_val_m ge Σ k v1 v2).
Proof.
apply: (conv3_mut (compare_sort Σ Conv) D (rs_side ge R1) (rs_side ge R2)
  (fun k h1 w1 h2 w2 _ => forall sl v1 v2, rreads ge R1 sl h1 w1 v1 -> rreads ge R2 sl h2 w2 v2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 -> vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_val_with Σ Am Em Bm Tm k v1 v2)
  (fun k h1 d1 h2 d2 _ => forall sl v1 v2, whd_reads ge R1 sl h1 d1 v1 -> whd_reads ge R2 sl h2 d2 v2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 -> vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_whd_with Σ Am Em Bm Tm k v1 v2)
  (fun k h1 f1 h2 f2 _ => forall sl v1 v2, rreads ge R1 sl h1 f1 v1 -> rreads ge R2 sl h2 f2 v2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 -> vready Σ sl k v1 -> vready Σ sl k v2 ->
     conv_fun_with Σ Am Em Bm Tm k v1 v2)
  (fun k h1 a1 s1 h2 a2 s2 _ => forall sl la1 ls1 la2 ls2,
     atom_reads ge R1 h1 a1 la1 -> Forall2 (zip_reads ge R1 sl h1) s1 ls1 ->
     atom_reads ge R2 h2 a2 la2 -> Forall2 (zip_reads ge R2 sl h2) s2 ls2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
     conv_atom_with Σ Am Em Bm Tm k la1 ls1 la2 ls2)
  (fun k h1 s1 h2 s2 _ => forall sl ls1 ls2,
     Forall2 (zip_reads ge R1 sl h1) s1 ls1 -> Forall2 (zip_reads ge R2 sl h2) s2 ls2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     Forall (zip_vready Σ sl k) ls1 -> Forall (zip_vready Σ sl k) ls2 ->
     conv_stack_with Σ Am Em Bm Tm k ls1 ls2)
  (fun k h1 sw1 tc1 h2 sw2 tc2 rt _ => forall sl lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2,
     rt = rtbl_z lrt -> incl lrt (Conv.rtbl Σ ci1) -> Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 ->
     sw_reads R1 sl h1 ci1 ρ1 pt1 brs1 zw1 sw1 rt1 tc1 ->
     sw_reads R2 sl h2 ci2 ρ2 pt2 brs2 zw2 sw2 rt2 tc2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     sw_typed Σ sl k ci1 ρ1 pt1 brs1 -> sw_typed Σ sl k ci2 ρ2 pt2 brs2 ->
     conv_branches_with Σ Am Em Bm Tm k ρ1 brs1 ρ2 brs2 lrt)
  (fun k h1 ws1 h2 ws2 _ => forall sl vs1 vs2,
     Forall2 (rreads ge R1 sl h1) ws1 vs1 -> Forall2 (rreads ge R2 sl h2) ws2 vs2 ->
     rgd ge R1 h1 -> rgd ge R2 h2 ->
     (forall v, In v vs1 -> vready Σ sl k v) -> (forall v, In v vs2 -> vready Σ sl k v) ->
     conv_args_with Σ Am Em Bm Tm k vs1 vs2)).
- (* c3_whd *)
  move=> k h1 w1 h2 w2 d1 d2 Hd1 Hd2 _ IH sl v1 v2 Hr1 Hr2 Hg1 Hg2 Hy1 Hy2.
  apply: cvw_whd; apply: (IH sl) => //.
  + exact: whd_val3_reads_r Σ ge D sl R1 h1 w1 v1 k d1 HR1 Hr1 Hy1 Hd1.
  + exact: whd_val3_reads_r Σ ge D sl R2 h2 w2 v2 k d2 HR2 Hr2 Hy2 Hd2.
- (* cw3_prod *)
  move=> k h1 d1 c1 h2 d2 c2 _ IHd _ IHc sl v1 v2 [vd1 [vc1 [-> [Hd1 Hc1]]]]
    [vd2 [vc2 [-> [Hd2 Hc2]]]] Hg1 Hg2 Hy1 Hy2.
  have R1y := vready_block _ _ _ _ Hy1; have R2y := vready_block _ _ _ _ Hy2.
  apply: cww_prod.
  + by apply: (IHd sl) => //; [apply: R1y|apply: R2y]; left.
  + by apply: (IHc sl) => //; [apply: R1y|apply: R2y]; right; left.
- (* cw3_fun *)
  move=> k h1 f1 h2 f2 _ IH sl v1 v2 [Hr1 [ρ1 [n1 [b1 E1]]]] [Hr2 [ρ2 [n2 [b2 E2]]]] Hg1 Hg2 Hy1 Hy2.
  subst v1 v2; apply: cww_fun; exact: (IH sl).
- (* cw3_const *)
  by move=> k h1 h2 n sl v1 v2 [-> _] [-> _] *; apply: cww_const.
- (* cw3_block *)
  move=> k h1 h2 tag fs1 fs2 _ IH sl v1 v2 [vs1 [-> [Ht Hf1]]] [vs2 [-> [_ Hf2]]] Hg1 Hg2 Hy1 Hy2.
  apply: cww_block; first lia.
  apply: (IH sl) => //; [exact: vready_block Hy1|exact: vready_block Hy2].
- (* cw3_accu *)
  move=> k h1 w1 a1 s1 h2 w2 a2 s2 _ IH sl v1 v2
    [_ [la1 [args1 [lh1 [ls1 [E1 [Ew1 [Ha1 Hs1]]]]]]]]
    [_ [la2 [args2 [lh2 [ls2 [E2 [Ew2 [Ha2 Hs2]]]]]]]] Hg1 Hg2 Hy1 Hy2.
  subst v1 v2.
  have Hs1' := accu_vready Σ sl _ _ _ _ _ Hy1 Ew1; have Hs2' := accu_vready Σ sl _ _ _ _ _ Hy2 Ew2.
  apply: cww_accu Ew1 Ew2 _.
  exact: (IH sl).
- (* cw3_eta *)
  move=> k h1 d1 h2 d2 h1' r1 h2' r2 Hx Ha1 Ha2 _ IH sl v1 v2 Hd1 Hd2 Hg1 Hg2 Hy1 Hy2.
  have [w1 [HA1 [Hr1 [Hg1' [Hy1' E1]]]]] := eta_side_r R1 sl h1 k d1 h1' r1 v1 HR1 Hg1 Hy1 Hd1 Ha1.
  have [w2 [HA2 [Hr2 [Hg2' [Hy2' E2]]]]] := eta_side_r R2 sl h2 k d2 h2' r2 v2 HR2 Hg2 Hy2 Hd2 Ha2.
  have Hx' : xorb (is_clos v1) (is_clos v2) by move: Hx; rw E1 E2.
  exact: (cww_eta _ _ _ _ _ _ _ _ w1 w2 Hx' HA1 HA2 (IH sl _ _ Hr1 Hr2 Hg1' Hg2' Hy1' Hy2')).
- (* cf3 *)
  move=> k h1 f1 h2 f2 a1 a2 h1' r1 h2' r2 Hw1 Hw2 Ha1 Ha2 Hm Hap1 Hap2 _ IH sl v1 v2 Hr1 Hr2 Hg1 Hg2
    Hy1 Hy2.
  have [_ [ρ1 [n1 [b1 E1]]]] := whd_val3_reads_r Σ ge D sl R1 h1 f1 v1 k _ HR1 Hr1 Hy1 Hw1.
  have [_ [ρ2 [n2 [b2 E2]]]] := whd_val3_reads_r Σ ge D sl R2 h2 f2 v2 k _ HR2 Hr2 Hy2 Hw2.
  subst v1 v2.
  have [Ea1 Hn1] := clos_arity_reads ge D R1 sl h1 f1 ρ1 n1 b1 a1 HR1 Hr1 Ha1.
  have [Ea2 Hn2] := clos_arity_reads ge D R2 sl h2 f2 ρ2 n2 b2 a2 HR2 Hr2 Ha2.
  have Em : Z.to_nat (Z.min a1 a2) = Nat.min n1 n2 by subst; lia.
  rw Em in Hap1 Hap2 IH.
  have [w1 [HA1 [Hr1' [Hg1' Hy1']]]] := fun_side_r R1 sl h1 k f1 ρ1 n1 b1 (Nat.min n1 n2) h1' r1 HR1
    Hg1 Hy1 Hr1 ltac:(lia) ltac:(lia) Hap1.
  have [w2 [HA2 [Hr2' [Hg2' Hy2']]]] := fun_side_r R2 sl h2 k f2 ρ2 n2 b2 (Nat.min n1 n2) h2' r2 HR2
    Hg2 Hy2 Hr2 ltac:(lia) ltac:(lia) Hap2.
  apply: (cfw_fun _ _ _ _ _ _ _ _ _ _ _ _ w1 w2) HA1 HA2 _.
  exact: (IH sl).
- (* ca3_ind *)
  move=> k h1 p1 s1 h2 p2 s2 ind Hp1 Hp2 Hc _ IH sl la1 ls1 la2 ls2 Ha1 Hz1 Ha2 Hz2 Hg1 Hg2 Hy1 Hy2.
  case: la1 Ha1 => // ind1 /= E1; case: la2 Ha2 => // ind2 /= E2.
  subst p1 p2.
  have <- := so_ind ge D R1 HR1 _ _ Hp1; have <- := so_ind ge D R2 HR2 _ _ Hp2.
  apply: caw_ind; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl).
- (* ca3_rel *)
  move=> k h1 p1 s1 h2 p2 s2 n Hp1 Hp2 Hc _ IH sl la1 ls1 la2 ls2 Ha1 Hz1 Ha2 Hz2 Hg1 Hg2 Hy1 Hy2.
  case: la1 Ha1 => // l1 /= Ha1; case: la2 Ha2 => // l2 /= Ha2.
  have E1 := atom_reads_rel ge D R1 _ _ _ _ HR1 Ha1 Hp1.
  have E2 := atom_reads_rel ge D R2 _ _ _ _ HR2 Ha2 Hp2; subst l1 l2.
  apply: caw_rel; first exact: compare_stack_reads Hc Hz1 Hz2.
  exact: (IH sl).
- (* ca3_sort *)
  move=> k h1 p1 s1 h2 p2 s2 so1 so2 Hp1 Hp2 Hs sl la1 ls1 la2 ls2 Ha1 Hz1 Ha2 Hz2 Hg1 Hg2 Hy1 Hy2.
  case: la1 Ha1 => // s1' /= E1; case: la2 Ha2 => // s2' /= E2; subst p1 p2.
  have E1 := so_sort ge D R1 HR1 _ _ Hp1; have E2 := so_sort ge D R2 HR2 _ _ Hp2; subst.
  exact: caw_sort.
- (* cs3_nil *)
  by move=> k h1 h2 sl ls1 ls2 H1 H2; inversion H1; inversion H2; subst => *; apply: csw_nil.
- (* cs3_app *)
  move=> k h1 a1 s1 h2 a2 s2 _ IHa _ IHs sl ls1 ls2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // vs1 /= Hz1 /Forall_cons_iff [Hr1 Hy1].
  case: l2 Hz2 Hy2 => // vs2 /= Hz2 /Forall_cons_iff [Hr2 Hy2].
  by apply: csw_app; [apply: (IHa sl)|apply: (IHs sl)].
- (* cs3_switch *)
  move=> k h1 z1 s1 h2 z2 s2 sw1 sw2 rt1 rt2 tc1 tc2 h1' vt1 h2' vt2 Hsw1 Hsw2 Han1 Han2 Ert
    Ht1 Ht2 _ IHt _ IHb _ IHs sl ls1 ls2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  subst rt2.
  inversion H1 as [|? l1 ? ls1' Hz1 H1']; subst; clear H1.
  inversion H2 as [|? l2 ? ls2' Hz2 H2']; subst; clear H2.
  case: l1 Hz1 Hy1 => // ci1 ρ1 pt1 brs1 /= [acc1 [xacc1 [xz1 [Har1 Hrz1]]]] /Forall_cons_iff [Hs1 Hy1].
  case: l2 Hz2 Hy2 => // ci2 ρ2 pt2 brs2 /= [acc2 [xacc2 [xz2 [Har2 Hrz2]]]] /Forall_cons_iff [Hs2 Hy2].
  have Er1 := read_annot_rtbl ge D R1 _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Han1.
  have Er2 := read_annot_rtbl ge D R2 _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Han2.
  rw Hrtbl in Er1; rw Hrtbl in Er2.
  have Ec : Conv.rtbl Σ ci1 = Conv.rtbl Σ ci2 by apply: rtbl_z_inj; rw -Er1 -Er2.
  have [Hnw1 Hvt1] := sw_type_reentry Σ wfΣ sl k ci1 ρ1 pt1 brs1 Hs1.
  have [Hnw2 Hvt2] := sw_type_reentry Σ wfΣ sl k ci2 ρ2 pt2 brs2 Hs2.
  have [vt1' Hev1] := back_type3 ge D R1 _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Hg1 Ht1 Hnw1.
  have [vt2' Hev2] := back_type3 ge D R2 _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Hg2 Ht2 Hnw2.
  have [Hrt1 Hgt1] := reentry_type ge D R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1 Hsw1 Hg1 Ht1 Hev1.
  have [Hrt2 Hgt2] := reentry_type ge D R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2 Hsw2 Hg2 Ht2 Hev2.
  have Hev1' := (eval_sl_ok sl).1 _ _ _ Hev1; have Hev2' := (eval_sl_ok sl).1 _ _ _ Hev2.
  apply: (csw_switch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vt1' vt2') => //.
  + by split => //; apply: machine_type_of_ok.
  + by split => //; apply: machine_type_of_ok.
  + apply: (IHt sl) => //; apply: vready_of_typed.
    * by case: (Hvt1 _ Hev1') => [H|[n [b H]]]; [left|right; exists ρ1, n, b].
    * by case: (Hvt2 _ Hev2') => [H|[n [b H]]]; [left|right; exists ρ2, n, b].
  + apply: (IHb sl (Conv.rtbl Σ ci1) ci1 ρ1 pt1 brs1 z1 rt1 ci2 ρ2 pt2 brs2 z2 rt1 Er1
      (incl_refl _) Ec _ _ Hg1 Hg2 Hs1 Hs2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
  + exact: (IHs sl).
- (* cb3_nil *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 sl [|[? ?] ?] // *; apply: cbw_nil.
- (* cb3_cons *)
  move=> k h1 sw1 tc1 h2 sw2 tc2 tag ar rt h1a a1 h1' r1 h2a a2 h2' r2 Hb1 Hb2 Has1 Has2 _ IHc _ IHb
    sl lrt ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Elrt Hin Ec
    [acc1 [xacc1 [xz1 [Har1 [Hrz1 [Hsw1 Han1]]]]]] [acc2 [xacc2 [xz2 [Har2 [Hrz2 [Hsw2 Han2]]]]]]
    Hg1 Hg2 Hs1 Hs2.
  have [lt [la [lrt' [E [Et [Ea Ert]]]]]] := rtbl_z_cons _ _ _ _ Elrt; subst lrt tag ar.
  have Hin1 : In (lt, la) (Conv.rtbl Σ ci1) by apply: Hin; left.
  have Hin2 : In (lt, la) (Conv.rtbl Σ ci2) by rw -Ec.
  have [Hsafe1 [Htb1 Hres1]] := sw_branch_reentry Σ wfΣ sl k ci1 ρ1 pt1 brs1 lt la Hs1 Hin1.
  have [Hsafe2 [Htb2 Hres2]] := sw_branch_reentry Σ wfΣ sl k ci2 ρ2 pt2 brs2 lt la Hs2 Hin2.
  have Htag1 : 0 < la -> lt < last_non_constant_constructor_tag.
    by move=> /Htb1 H; have := arel_switch_nc R1 _ _ _ _ _ _ _ Har1; lia.
  have Htag2 : 0 < la -> lt < last_non_constant_constructor_tag.
    by move=> /Htb2 H; have := arel_switch_nc R2 _ _ _ _ _ _ _ Har2; lia.
  have [w1 Hw1] := back_branch3 ge D R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1
    Hsw1 Han1 Hg1 Htag1 Hb1 Has1 Hsafe1.
  have [w2 Hw2] := back_branch3 ge D R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2
    Hsw2 Han2 Hg2 Htag2 Hb2 Has2 Hsafe2.
  have [Hr1 Hg1'] := reentry_branch ge D R1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR1 Har1 Hrz1
    Hsw1 Han1 Hg1 Htag1 Hb1 Has1 Hw1.
  have [Hr2 Hg2'] := reentry_branch ge D R2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR2 Har2 Hrz2
    Hsw2 Han2 Hg2 Htag2 Hb2 Has2 Hw2.
  have Hw1' := run_switch_sl_ok _ _ _ _ _ Hw1; have Hw2' := run_switch_sl_ok _ _ _ _ _ Hw2.
  apply: (cbw_cons _ _ _ _ _ _ _ _ _ _ _ _ _ w1 w2).
  + by split => //; apply: machine_branch_of_ok.
  + by split => //; apply: machine_branch_of_ok.
  + rw Nat2Z.id in IHc; apply: (IHc sl) => //; apply: vready_of_typed; left;
      [exact: Hres1 Hw1'|exact: Hres2 Hw2'].
  + apply: (IHb sl lrt' ci1 ρ1 pt1 brs1 zw1 rt1 ci2 ρ2 pt2 brs2 zw2 rt2 Ert
      (fun x Hx => Hin x (or_intror Hx)) Ec _ _ Hg1 Hg2 Hs1 Hs2).
    * by exists acc1, xacc1, xz1; repeat split.
    * by exists acc2, xacc2, xz2; repeat split.
- (* ca3_nil *)
  by move=> k h1 h2 sl vs1 vs2 H1 H2; inversion H1; inversion H2; subst => *; apply: cargsw_nil.
- (* ca3_cons *)
  move=> k h1 w1 ws1 h2 w2 ws2 _ IHw _ IHws sl vs1 vs2 H1 H2 Hg1 Hg2 Hy1 Hy2.
  inversion H1 as [|? v1 ? vs1' Hr1 H1']; subst; clear H1.
  inversion H2 as [|? v2 ? vs2' Hr2 H2']; subst; clear H2.
  apply: cargsw_cons.
  + by apply: (IHw sl) => //; [apply: Hy1|apply: Hy2]; left.
  + by apply: (IHws sl) => // v Hv; [apply: Hy1|apply: Hy2]; right.
Qed.

Theorem conv3_refines_typed k h1 w1 h2 w2 v1 v2 :
  conv3 (compare_sort Σ Conv) D (rs_side ge R1) (rs_side ge R2) k h1 w1 h2 w2 ->
  rreads ge R1 noslot h1 w1 v1 -> rreads ge R2 noslot h2 w2 v2 -> rgd ge R1 h1 -> rgd ge R2 h2 ->
  vready Σ noslot k v1 -> vready Σ noslot k v2 -> conv_val_m ge Σ k v1 v2.
Proof. move=> H; exact: (conv3_refines_typed_all k h1 w1 h2 w2 H noslot). Qed.

End Sound.
