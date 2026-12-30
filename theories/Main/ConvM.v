(** * The conversion test with its re-entries backed by machine runs

    [Conv.conv_val] (the L1 model of [Vconv.conv_val]) has three kinds of
    re-entry premises: [apply] (in [cw_eta] and [cf_fun]: [Vm.apply_whd],
    [Vm.decompose_vfun2]), [eval] of the return-type code ([cs_switch]:
    [Vm.type_of_switch]) and [run_switch] ([cb_cons]:
    [Vm.branch_of_switch]). [conv_val_with A E B] is the same relation with
    those premises replaced by [A], [E] and [B]; [conv_val] is
    [conv_val_with apply eval run_switch] ([conv_with_conv]). The
    conversion problem [pb] ([Conv] or [Cumul]) is the first index of
    [conv_val_with], [conv_whd_with], [conv_fun_with] and
    [conv_atom_with], at the places where [Conv.conv_val] has it, and the
    theorems below hold for every [pb] (their conclusion is [pbηp pb],
    Spec/CumulEta.v).

    [conv_val_m] instantiates them with an L1 run that the VM can carry
    out ([apply_ok], [eval_ok], [run_switch_ok]: the block arities agree)
    together with the fact that every C run of the corresponding re-entry
    returns a word reading as that result ([machine_apply],
    [machine_type], [machine_branch]): for any program the values come
    from (compiled from some [lam], related by [vrel]/[arel]), any L3 state
    representing the state vm.ml starts the interpreter in
    ([apply_state], [type_state], [branch_state], Main/Reentry.v), with
    the global data loaded, any run of [vm_step_full] to a final state
    returns a word that represents an L2 value related to the L1 result.

    - [conv_m_conv]: [conv_val_m] implies [conv_val] (so
      [vm_conv_sound_m], the main theorem with [conv_val_m] as the
      comparison, follows from [Main.vm_conv_sound]);
    - [conv_ok_m]: a comparison whose re-entries are [_ok] runs
      ([conv_val_ok]) is a [conv_val_m] comparison: every re-entry is
      backed by machine runs ([apply_reentry_l3], [type_reentry_l3],
      [branch_reentry_l3]).

    Fixpoints ([Conv.conv_fix], rules [cw_fix] and [cs_fix]):
    [conv_val_with] has them ([cww_fix], [csw_fix], [conv_fix_with]),
    with a fourth re-entry premise [T] for the types, which
    [Vm.reduce_fix] runs in the environment of the last function of the
    block ([machine_fixtype], ReentryFix.v); the bodies
    ([Conv.fix_bodies]) are closures compared through [A]: in the VM
    ([mk_fix_body]) they are closures over a copy of the block whose code
    pointers are [MAKEACCU] fragments, the functions being the fresh
    variables of the comparison ([fix_body_vrel]: the VM's closure
    represents [fix_bodies]' with the function slots of [Sim.vr_slot]);
    [machine_apply] covers their runs for any slots, under the typing
    assumption that the run inspects none ([apply_sl]). The re-entry of eta on a
    fixpoint ([apply_whd] on [Vfix]) is [apply_state] as for closures
    (9.3.1's [fix_self] is the fixpoint itself, Sim.v's [entry]). Also,
    the comparison itself is still the
    L1 relation on L1 values (the L3 model of [vconv.ml] on words,
    Refine/ConvL3.v, closes this gap), and the machine states of the
    re-entries are related to the values compared only through
    [repr_state] (the L3 loading of [apply_state] etc. from the words the
    previous runs returned is a hypothesis of [machine_*]). *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Arith.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICEquality.
From VMC.Spec Require Import ConvEta CumulEta.
From VMC.Machine Require Values Machine.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Compile Require SimBack.
From VMC.Repr Require Model ModelCofix ModelInt63 ModelParrayStep.
From VMC.Refine Require Repr.
From VMC.Main Require Import Slice VrelMono Reentry ReentrySwitch ReentryFix Main.
From VMC.Lambda   Require Import Syntax Translate Optimize Denote OtrInst OptimizeCorrect Eval Conv VmInv Ctable.
From stdpp Require relations.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
Coercion Machine.cwords : Machine.code >-> list.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Conversion with abstract re-entries *)

Section With.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.
Variables (A : value -> list value -> value -> Prop) (E : env -> lambda -> value -> Prop)
  (B : env -> lam_branches -> value -> value -> Prop).
(** The types of a block of fixpoints, run in its environment
    ([Vm.reduce_fix]). *)
Variable (T : env -> lambda -> value -> Prop).
(** The types of a block of cofixpoints, run in its environment, and its
    bodies as [Vmvalues.mk_cofix_body] gives them ([Conv.cofix_body_val]:
    in the environment of the fresh variables of the block)
    ([Vm.reduce_cofix]). *)
Variable (TC : env -> lambda -> value -> Prop).
Variable (CB : env -> lambda * lambda -> value -> Prop).

Inductive conv_val_with : conv_pb -> nat -> value -> value -> Prop :=
| cvw_whd pb k v1 v2 :
    conv_whd_with pb k v1 v2 -> conv_val_with pb k v1 v2

with conv_whd_with : conv_pb -> nat -> value -> value -> Prop :=
| cww_prod pb k vd1 vc1 vd2 vc2 :
    conv_val_with Conv k vd1 vd2 -> conv_fun_with pb k vc1 vc2 ->
    conv_whd_with pb k (Vblock 0 [vd1; vc1]) (Vblock 0 [vd2; vc2])
| cww_fun pb k ρ1 n1 b1 ρ2 n2 b2 :
    conv_fun_with Conv k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2) ->
    conv_whd_with pb k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)
| cww_int pb k i :
    conv_whd_with pb k (Vint i) (Vint i)
| cww_block pb k tag vs1 vs2 :
    0 < tag -> conv_args_with k vs1 vs2 ->
    conv_whd_with pb k (Vblock tag vs1) (Vblock tag vs2)
| cww_accu pb k a1 args1 a2 args2 h1 stk1 h2 stk2 :
    whd_accu a1 args1 [] = (h1, stk1) -> whd_accu a2 args2 [] = (h2, stk2) ->
    conv_atom_with pb k h1 stk1 h2 stk2 ->
    conv_whd_with pb k (Vaccu a1 args1) (Vaccu a2 args2)
| cww_eta pb k v1 v2 w1 w2 :
    xorb (is_clos v1) (is_clos v2) ->
    A v1 [fresh_var k] w1 -> A v2 [fresh_var k] w2 ->
    conv_val_with Conv (S k) w1 w2 ->
    conv_whd_with pb k v1 v2
(** [Conv.cw_eta_cofix]: a pair typing excludes. *)
| cww_eta_cofix pb k v1 v2 :
    xorb (is_clos v1) (is_clos v2) -> cofix_sat v1 \/ cofix_sat v2 ->
    conv_whd_with pb k v1 v2
| cww_fix pb k ρ1 defs1 i args1 ρ2 defs2 args2 :
    conv_fix_with k ρ1 defs1 ρ2 defs2 -> conv_args_with k args1 args2 ->
    conv_whd_with pb k (Vfix ρ1 defs1 i args1) (Vfix ρ2 defs2 i args2)
| cww_cofix pb k ρ1 defs1 i args1 ρ2 defs2 args2 :
    conv_cofix_with k ρ1 defs1 ρ2 defs2 -> conv_args_with k args1 args2 ->
    conv_whd_with pb k (Vcofix ρ1 defs1 i args1) (Vcofix ρ2 defs2 i args2)
(** [Conv.cw_array]: the elements, then the defaults. *)
| cww_array pb k es1 d1 es2 d2 :
    conv_args_with k es1 es2 -> conv_val_with Conv k d1 d2 ->
    conv_whd_with pb k (Varr es1 d1) (Varr es2 d2)

with conv_fun_with : conv_pb -> nat -> value -> value -> Prop :=
| cfw_fun pb k ρ1 n1 b1 ρ2 n2 b2 w1 w2 :
    A (Vclos ρ1 n1 b1) (fresh k (Nat.min n1 n2)) w1 ->
    A (Vclos ρ2 n2 b2) (fresh k (Nat.min n1 n2)) w2 ->
    conv_val_with pb (k + Nat.min n1 n2) w1 w2 ->
    conv_fun_with pb k (Vclos ρ1 n1 b1) (Vclos ρ2 n2 b2)

with conv_atom_with : conv_pb -> nat -> atom -> list zipper -> atom -> list zipper -> Prop :=
| caw_ind pb k ind stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack_with k stk1 stk2 ->
    conv_atom_with pb k (Aind ind) stk1 (Aind ind) stk2
| caw_rel pb k l stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack_with k stk1 stk2 ->
    conv_atom_with pb k (Arel l) stk1 (Arel l) stk2
| caw_const pb k kn stk1 stk2 :
    compare_stack stk1 stk2 -> conv_stack_with k stk1 stk2 ->
    conv_atom_with pb k (Aconst kn) stk1 (Aconst kn) stk2
| caw_sort pb k s1 s2 stk1 stk2 :
    compare_sort Σ pb s1 s2 ->
    conv_atom_with pb k (Asort s1) stk1 (Asort s2) stk2
| caw_const_inst pb k kn u1 args1 stk1 u2 args2 stk2 :
    compare_stack (Zapp (Vuinst u1 :: args1) :: stk1) (Zapp (Vuinst u2 :: args2) :: stk2) ->
    cmp_universe_instance (compare_universe Σ Conv)
      (Instance.of_level_instance u1) (Instance.of_level_instance u2) ->
    conv_stack_with k stk1 stk2 -> conv_args_with k args1 args2 ->
    conv_atom_with pb k (Aconst kn) (Zapp (Vuinst u1 :: args1) :: stk1) (Aconst kn) (Zapp (Vuinst u2 :: args2) :: stk2)
| caw_ind_inst pb k ind u1 args1 stk1 u2 args2 stk2 :
    compare_stack (Zapp (Vuinst u1 :: args1) :: stk1) (Zapp (Vuinst u2 :: args2) :: stk2) ->
    cmp_universe_instance (compare_universe Σ Conv)
      (Instance.of_level_instance u1) (Instance.of_level_instance u2) ->
    conv_stack_with k stk1 stk2 -> conv_args_with k args1 args2 ->
    conv_atom_with pb k (Aind ind) (Zapp (Vuinst u1 :: args1) :: stk1) (Aind ind) (Zapp (Vuinst u2 :: args2) :: stk2)

with conv_stack_with : nat -> list zipper -> list zipper -> Prop :=
| csw_nil k : conv_stack_with k [] []
| csw_app k args1 stk1 args2 stk2 :
    conv_args_with k args1 args2 -> conv_stack_with k stk1 stk2 ->
    conv_stack_with k (Zapp args1 :: stk1) (Zapp args2 :: stk2)
| csw_switch k ci1 ρ1 pt1 brs1 stk1 ci2 ρ2 pt2 brs2 stk2 vt1 vt2 :
    rtbl Σ ci1 = rtbl Σ ci2 ->
    E ρ1 pt1 vt1 -> E ρ2 pt2 vt2 -> conv_val_with Conv k vt1 vt2 ->
    conv_branches_with k ρ1 brs1 ρ2 brs2 (rtbl Σ ci1) ->
    conv_stack_with k stk1 stk2 ->
    conv_stack_with k (Zswitch ci1 ρ1 pt1 brs1 :: stk1) (Zswitch ci2 ρ2 pt2 brs2 :: stk2)
| csw_fix k ρ1 defs1 i args1 stk1 ρ2 defs2 args2 stk2 :
    conv_fix_with k ρ1 defs1 ρ2 defs2 -> conv_args_with k args1 args2 ->
    conv_stack_with k stk1 stk2 ->
    conv_stack_with k (Zfix ρ1 defs1 i args1 :: stk1) (Zfix ρ2 defs2 i args2 :: stk2)
| csw_proj k n stk1 stk2 :
    conv_stack_with k stk1 stk2 ->
    conv_stack_with k (Zproj n :: stk1) (Zproj n :: stk2)

with conv_branches_with : nat -> env -> lam_branches -> env -> lam_branches ->
                          list (nat * nat) -> Prop :=
| cbw_nil k ρ1 brs1 ρ2 brs2 : conv_branches_with k ρ1 brs1 ρ2 brs2 []
| cbw_cons k ρ1 brs1 ρ2 brs2 tag a rt w1 w2 :
    B ρ1 brs1 (branch_arg k tag a) w1 ->
    B ρ2 brs2 (branch_arg k tag a) w2 ->
    conv_val_with Conv (k + a) w1 w2 ->
    conv_branches_with k ρ1 brs1 ρ2 brs2 rt ->
    conv_branches_with k ρ1 brs1 ρ2 brs2 ((tag, a) :: rt)

with conv_args_with : nat -> list value -> list value -> Prop :=
| cargsw_nil k : conv_args_with k [] []
| cargsw_cons k v1 v2 vs1 vs2 :
    conv_val_with Conv k v1 v2 -> conv_args_with k vs1 vs2 ->
    conv_args_with k (v1 :: vs1) (v2 :: vs2)

(** [Conv.conv_fix]: the types by [T], the bodies ([fix_bodies]: closures
    over the slots [k ..]) compared as closures, i.e. applied to fresh
    variables by [A] ([cww_fun]). *)
with conv_fix_with : nat -> env -> list lfixdef -> env -> list lfixdef -> Prop :=
| cfixw k ρ1 defs1 ρ2 defs2 vts1 vts2 :
    map lf_rarg defs1 = map lf_rarg defs2 ->
    Forall2 (fun d vt => T ρ1 (lf_type d) vt) defs1 vts1 ->
    Forall2 (fun d vt => T ρ2 (lf_type d) vt) defs2 vts2 ->
    conv_args_with k vts1 vts2 ->
    conv_args_with (k + #|defs1|) (fix_bodies k ρ1 defs1) (fix_bodies k ρ2 defs2) ->
    conv_fix_with k ρ1 defs1 ρ2 defs2

(** [Conv.conv_cofix]: the types by [TC], the bodies by [CB]. *)
with conv_cofix_with : nat -> env -> list (lambda * lambda) -> env -> list (lambda * lambda) ->
                       Prop :=
| ccofixw k ρ1 defs1 ρ2 defs2 vts1 vts2 vbs1 vbs2 :
    #|defs1| = #|defs2| ->
    Forall2 (fun d vt => TC ρ1 d.1 vt) defs1 vts1 ->
    Forall2 (fun d vt => TC ρ2 d.1 vt) defs2 vts2 ->
    conv_args_with k vts1 vts2 ->
    Forall2 (CB (List.rev (fresh k #|defs1|) ++ ρ1)) defs1 vbs1 ->
    Forall2 (CB (List.rev (fresh k #|defs2|) ++ ρ2)) defs2 vbs2 ->
    conv_args_with (k + #|defs1|) vbs1 vbs2 ->
    conv_cofix_with k ρ1 defs1 ρ2 defs2.

Scheme conv_val_with_mut := Induction for conv_val_with Sort Prop
  with conv_whd_with_mut := Induction for conv_whd_with Sort Prop
  with conv_fun_with_mut := Induction for conv_fun_with Sort Prop
  with conv_atom_with_mut := Induction for conv_atom_with Sort Prop
  with conv_stack_with_mut := Induction for conv_stack_with Sort Prop
  with conv_branches_with_mut := Induction for conv_branches_with Sort Prop
  with conv_args_with_mut := Induction for conv_args_with Sort Prop
  with conv_fix_with_mut := Induction for conv_fix_with Sort Prop
  with conv_cofix_with_mut := Induction for conv_cofix_with Sort Prop.

(** Two constructor blocks compared as [whd_val] reads them
    ([ConvL3Read.nest_fields]: the same tag up to 245, and for nested
    blocks the tag in field 0 before the fields). *)
Lemma conv_whd_with_nest pb k tag1 tag2 vs1 vs2 :
  0 < tag1 -> (Z.of_nat tag1 < 2 ^ 62)%Z -> (Z.of_nat tag2 < 2 ^ 62)%Z ->
  Nat.min tag1 last_non_constant_constructor_tag = Nat.min tag2 last_non_constant_constructor_tag ->
  conv_args_with k
    (if tag1 <? last_non_constant_constructor_tag then vs1
     else Vint (tag_int (tag1 - last_non_constant_constructor_tag)) :: vs1)
    (if tag2 <? last_non_constant_constructor_tag then vs2
     else Vint (tag_int (tag2 - last_non_constant_constructor_tag)) :: vs2) ->
  conv_whd_with pb k (Vblock tag1 vs1) (Vblock tag2 vs2).
Proof.
move=> H0 Hb1 Hb2; rw /last_non_constant_constructor_tag.
case: (Nat.ltb_spec tag1 245) => H1; case: (Nat.ltb_spec tag2 245) => H2 Em Ha; try lia.
- have Et : tag2 = tag1 by lia.
  by subst tag2; apply: cww_block.
- inversion Ha as [|? ? ? ? ? Hv Ha']; subst.
  inversion Hv as [? ? ? ? Hw]; subst.
  have Et : tag2 = tag1.
    have Ei : tag_int (tag1 - 245) = tag_int (tag2 - 245).
      by inversion Hw; subst; try congruence;
        match goal with H : is_true (xorb _ _) |- _ => rw /= in H end.
    have Hb1' : (Z.of_nat (tag1 - 245) < 2 ^ 62)%Z by lia.
    have Hb2' : (Z.of_nat (tag2 - 245) < 2 ^ 62)%Z by lia.
    by have := tag_int_inj _ _ (VMC.Util.Arith.lt_2_62_wB _ Hb1') (VMC.Util.Arith.lt_2_62_wB _ Hb2') Ei; lia.
  by subst tag2; apply: cww_block.
Qed.

End With.

Section Mono.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.

(** Weakening the re-entry premises. *)
Lemma conv_with_mono A E B T TC CB A' E' B' T' TC' CB' pb k v1 v2 :
  (forall f vs v, A f vs v -> A' f vs v) -> (forall ρ t v, E ρ t v -> E' ρ t v) ->
  (forall ρ brs a v, B ρ brs a v -> B' ρ brs a v) -> (forall ρ t v, T ρ t v -> T' ρ t v) ->
  (forall ρ t v, TC ρ t v -> TC' ρ t v) -> (forall ρ d v, CB ρ d v -> CB' ρ d v) ->
  conv_val_with Σ A E B T TC CB pb k v1 v2 -> conv_val_with Σ A' E' B' T' TC' CB' pb k v1 v2.
Proof.
move=> HA HE HB HT HTC HCB.
apply: (conv_val_with_mut Σ A E B T TC CB
  (fun pb k v1 v2 _ => conv_val_with Σ A' E' B' T' TC' CB' pb k v1 v2)
  (fun pb k v1 v2 _ => conv_whd_with Σ A' E' B' T' TC' CB' pb k v1 v2)
  (fun pb k v1 v2 _ => conv_fun_with Σ A' E' B' T' TC' CB' pb k v1 v2)
  (fun pb k h1 s1 h2 s2 _ => conv_atom_with Σ A' E' B' T' TC' CB' pb k h1 s1 h2 s2)
  (fun k s1 s2 _ => conv_stack_with Σ A' E' B' T' TC' CB' k s1 s2)
  (fun k ρ1 b1 ρ2 b2 rt _ => conv_branches_with Σ A' E' B' T' TC' CB' k ρ1 b1 ρ2 b2 rt)
  (fun k vs1 vs2 _ => conv_args_with Σ A' E' B' T' TC' CB' k vs1 vs2)
  (fun k ρ1 d1 ρ2 d2 _ => conv_fix_with Σ A' E' B' T' TC' CB' k ρ1 d1 ρ2 d2)
  (fun k ρ1 d1 ρ2 d2 _ => conv_cofix_with Σ A' E' B' T' TC' CB' k ρ1 d1 ρ2 d2)).
all: try by intros; econstructor; eauto.
- move=> k0 ρ1 defs1 ρ2 defs2 vts1 vts2 Hr Ht1 Ht2 _ IH1 _ IH2.
  apply: (cfixw _ _ _ _ _ _ _ _ _ _ _ _ vts1 vts2) => //.
  + by elim: Ht1 => [|d vt ds vts Hdv _ IH]; constructor => //; apply: HT.
  + by elim: Ht2 => [|d vt ds vts Hdv _ IH]; constructor => //; apply: HT.
- move=> k0 ρ1 defs1 ρ2 defs2 vts1 vts2 vbs1 vbs2 Hl Ht1 Ht2 _ IH1 Hb1 Hb2 _ IH2.
  apply: (ccofixw _ _ _ _ _ _ _ _ _ _ _ _ vts1 vts2 vbs1 vbs2) => //.
  + by elim: Ht1 => [|d vt ds vts Hdv _ IH]; constructor => //; apply: HTC.
  + by elim: Ht2 => [|d vt ds vts Hdv _ IH]; constructor => //; apply: HTC.
  + by apply: List.Forall2_impl Hb1 => d w; exact: HCB.
  + by apply: List.Forall2_impl Hb2 => d w; exact: HCB.
Qed.

(** [conv_val] is [conv_val_with apply eval run_switch eval eval
    cofix_body_val], with the table [ccode Σ]. *)
Lemma conv_with_conv pb k v1 v2 :
  conv_val_with Σ (apply (ccode Σ)) (eval (ccode Σ)) (run_switch (ccode Σ)) (eval (ccode Σ))
    (eval (ccode Σ)) (cofix_body_val (ccode Σ))
    pb k v1 v2 -> conv_val Σ pb k v1 v2.
Proof.
apply: (conv_val_with_mut Σ (apply (ccode Σ)) (eval (ccode Σ)) (run_switch (ccode Σ))
  (eval (ccode Σ)) (eval (ccode Σ)) (cofix_body_val (ccode Σ))
  (fun pb k v1 v2 _ => conv_val Σ pb k v1 v2)
  (fun pb k v1 v2 _ => conv_whd Σ pb k v1 v2) (fun pb k v1 v2 _ => conv_fun Σ pb k v1 v2)
  (fun pb k h1 s1 h2 s2 _ => conv_atom Σ pb k h1 s1 h2 s2) (fun k s1 s2 _ => conv_stack Σ k s1 s2)
  (fun k ρ1 b1 ρ2 b2 rt _ => conv_branches Σ k ρ1 b1 ρ2 b2 rt)
  (fun k vs1 vs2 _ => conv_args Σ k vs1 vs2)
  (fun k ρ1 d1 ρ2 d2 _ => conv_fix Σ k ρ1 d1 ρ2 d2)
  (fun k ρ1 d1 ρ2 d2 _ => conv_cofix Σ k ρ1 d1 ρ2 d2)).
all: by intros; econstructor; eauto.
Qed.

End Mono.

(** ** The bodies of a block of cofixpoints, on the machine

    The state [Vmvalues.mk_cofix_body] starts the interpreter in for the
    body [j] of a block of cofixpoints (vmvalues.ml:594-606,
    [ConvL3.mk_cofix_body3]): the closure [e], a copy of the closure of
    the body ([Sim.cofix_clos]) whose accumulators are the fresh variables
    [rels] of the comparison and whose code is that of the body [j] (at
    the label [lb]), is applied to the fresh accumulator [self]: the new
    cell [#|σ|] of the store, of atom [[cofix_tag | Val_unit]] and without
    arguments. *)
Definition cofix_body_state (lpos : label -> Z) (stop : Z) (lb : label) (rels fvs : list Values.value)
    (tcs : list Values.codeptr) (rest : Values.stack) (σ : Values.store) : Machine.state :=
  apply_state stop
    (Values.Vclos (Values.Cpos (lpos lb)) Values.closure_info (rels ++ fvs ++ [Values.Vcodes tcs]))
    [Values.Vref #|σ|] rest
    (σ ++ [Values.mkCell (Values.Vblock Values.atom_cofix_tag [val_unit]) []]).

(** [Conv.cofix_body_val] with a body whose evaluation inspects no slot
    of [sl] ([eval_sl]). *)
Inductive cofix_body_sl (G : ctable) (sl : nat -> Prop) (ρ' : env) : lambda * lambda -> value -> Prop :=
| cbs_fun ty bd ids b :
    decompose_Llam bd = (ids, b) -> ids <> [] ->
    cofix_body_sl G sl ρ' (ty, bd) (Vclos ρ' #|ids| b)
| cbs_val ty bd b v :
    decompose_Llam bd = ([], b) -> eval_sl G sl ρ' b v ->
    cofix_body_sl G sl ρ' (ty, bd) v.

Section CofixBody.
Variables (ge : glob_env) (c : Machine.code) (gd : list Values.value) (lpos : label -> Z)
  (ak : nat -> nat).
Variable (sl : nat -> Prop).
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak sl G W).

#[local] Abbreviation vrel := (vrelW ge c gd lpos ak sl).
#[local] Abbreviation store_inv := (store_invW ge c gd lpos ak sl G).

(** L1 → L2 for the body [j] of a block of cofixpoints as
    [mk_cofix_body] runs it: in the world extended with the self
    accumulator ([Sim.self_mark]), the body closure is related by
    [Sim.vr_cofix_body]; with parameters, GRAB returns its partial
    application to the self accumulator, otherwise the body runs and its
    continuation memoises its value in the self accumulator. *)
Lemma cofix_body_reentry_gs md ρ k defs i lbls tcs FVT fvs j ty bd lb rels v stop rest σ :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel W v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error lbls j = Some lb ->
  Forall2 (vrel W) (fresh k #|defs|) rels ->
  cofix_body_sl G sl (List.rev (fresh k #|defs|) ++ ρ) (ty, bd) v -> stop_at c stop ->
  store_inv W σ ->
  exists W' s', wle W W' /\
    Dyn.gstar (off:=0) c gd (cofix_body_state lpos stop lb rels fvs tcs rest σ) s' /\
    Machine.step_rel c gd s' (Machine.Halt s') /\ vrel W' v (Machine.st_accu s') /\ store_inv W' (Machine.st_store s').
Proof.
move=> Hcc Hmo Hwf HFV Huf Hd Hl Hrels Hcb [q Hq] Hσ.
set ρ' := List.rev (fresh k #|defs|) ++ ρ in Hcb *.
set ls := #|σ|.
set W1 := W ++ [self_mark].
set e := Values.Vclos (Values.Cpos (lpos lb)) Values.closure_info (rels ++ fvs ++ [Values.Vcodes tcs]).
set σ1 := σ ++ [Values.mkCell (Values.Vblock Values.atom_cofix_tag [val_unit]) []].
have HW1 : wle W W1 by exists [self_mark].
have Hlen : #|W| = #|σ| := store_invW_length _ _ _ _ _ _ _ _ _ Hσ.
have Hσ1 : store_inv W1 σ1.
  apply: (store_invW_app _ _ _ _ _ _ _ _ _ _ _ Hσ); constructor => //.
  by right; split => //; split => //; left.
have Hls : nth_error W1 ls = Some self_mark.
  by rw /W1 /ls nth_error_app2 Hlen ?Nat.sub_diag //; lia.
have Hj : j < #|defs| by apply/nth_error_Some; rw Hd.
have Hwfj : wf_lamM md #|ρ| (Lcofix j defs).
  by move: Hwf => /= /andP [_ H]; apply/andP; split => //; apply/Nat.ltb_lt.
have HFV1 : fv_relW ge c gd lpos ak sl W1 ρ fvs FVT.
  move=> q0 j0 Hq0; have [v0 [w0 [A [B C]]]] := HFV q0 j0 Hq0.
  by exists v0, w0; do 2 (split => //); exact: vrelW_mono HW1 C.
have Hrels1 := Forall2_vrelW_mono _ _ _ _ _ _ _ _ _ _ HW1 Hrels.
have Hlf : #|fresh k #|defs| | = #|defs| by rw length_fresh.
have Hst : cofix_body_state lpos stop lb rels fvs tcs rest σ =
    at_fun (lpos lb) e (Values.Vref ls :: [] ++ []) (Values.frame (Values.Cpos stop) val_unit 0 ++ rest) e σ1 by [].
inversion Hcb as [ty' bd' ids b Hb Hne|ty' bd' b v' Hb Hev]; subst; clear Hcb.
- have Hcb : cofix_body_at ge c gd lpos ak sl W1 md ρ' #|ids| b lb e ls.
    by exists ρ, defs, j, lbls, FVT, fvs, tcs, ty, bd, ids, (fresh k #|defs|), rels.
  have Hlt : #|@nil value| < #|ids| by case: (ids) Hne => //= *; lia.
  have [w [s' [Hs [Hvw [Es' Hσ']]]]] := partial_cofix_ret (off:=0) ge c gd lpos ak sl G W1 ρ' #|ids| b lb e ls
    [] [] [] (Values.Cpos stop) val_unit 0 rest e σ1 Hcb (Forall2_nil _) Hlt Hσ1.
  rw /= Nat.sub_0_r in Hvw.
  exists W1, s'; split => //; split; first by rw Hst.
  by rw Es'; split; first by apply: Machine.SR_stop; exact: Hq.
- have Hcb : cofix_body_at ge c gd lpos ak sl W1 md ρ' #|@nil aname| b lb e ls.
    by exists ρ, defs, j, lbls, FVT, fvs, tcs, ty, bd, [], (fresh k #|defs|), rels.
  have IH := (proj1 (sim_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs)) _ _ _ Hev W1 HW1.
  have [W2 [w [s' [HW2 [Hs [Hvw [Es' Hσ']]]]]]] := call_cofix_body (off:=0) ge c gd lpos ak sl G W1 ρ' 0 b lb
    e ls [] [] [] (Values.Cpos stop) val_unit 0 rest e v σ1 IH Hcb (Forall2_nil _) erefl
    (fun H => False_ind _ (H erefl)) Hσ1.
  exists W2, s'; split; first exact: wle_trans HW1 HW2.
  split; first by rw Hst.
  by rw Es'; split; first by apply: Machine.SR_stop; exact: Hq.
Qed.

(** L2 → L1, the converse of [cofix_body_reentry_gs] for a body without
    parameters: if the machine started by [mk_cofix_body] reaches a state
    where it cannot continue ([SimBack.final]), and the body does not go
    wrong in the environment [List.rev (fresh k #|defs|) ++ ρ], then it
    evaluates. The run enters the body with the self accumulator as its
    one argument ([Sim.cofix_body_pre]), then [SimBack.back_sl] follows
    the code of the body, in the world extended with the self
    accumulator. *)
Lemma cofix_body_back md ρ k defs i lbls tcs FVT fvs j ty bd b lb rels stop rest σ s' :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel W v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error lbls j = Some lb -> decompose_Llam bd = ([], b) ->
  Forall2 (vrel W) (fresh k #|defs|) rels ->
  ~ SimBack.wrong G sl (List.rev (fresh k #|defs|) ++ ρ) b ->
  store_inv W σ ->
  Machine.star c gd (cofix_body_state lpos stop lb rels fvs tcs rest σ) s' -> SimBack.final c gd s' ->
  exists v, eval_sl G sl (List.rev (fresh k #|defs|) ++ ρ) b v.
Proof.
move=> Hcc Hmo Hwf HFV Huf Hd Hl Hb Hrels Hnw Hσ Hs Hfin.
have [n Hn] := SimBack.fin_of_star _ _ _ _ Hs Hfin.
set ρ' := List.rev (fresh k #|defs|) ++ ρ in Hnw *.
set ls := #|σ|.
set W1 := W ++ [self_mark].
set e := Values.Vclos (Values.Cpos (lpos lb)) Values.closure_info (rels ++ fvs ++ [Values.Vcodes tcs]).
set σ1 := σ ++ [Values.mkCell (Values.Vblock Values.atom_cofix_tag [val_unit]) []].
have HW1 : wle W W1 by exists [self_mark].
have Hlen : #|W| = #|σ| := store_invW_length _ _ _ _ _ _ _ _ _ Hσ.
have Hσ1 : store_inv W1 σ1.
  apply: (store_invW_app _ _ _ _ _ _ _ _ _ _ _ Hσ); constructor => //.
  by right; split => //; split => //; left.
have Hls : nth_error W1 ls = Some self_mark.
  by rw /W1 /ls nth_error_app2 Hlen ?Nat.sub_diag //; lia.
have HFV1 : fv_relW ge c gd lpos ak sl W1 ρ fvs FVT.
  move=> q0 j0 Hq0; have [v0 [w0 [A [B C]]]] := HFV q0 j0 Hq0.
  by exists v0, w0; do 2 (split => //); exact: vrelW_mono HW1 C.
have Hrels1 := Forall2_vrelW_mono _ _ _ _ _ _ _ _ _ _ HW1 Hrels.
have Hj : j < #|defs| by apply/nth_error_Some; rw Hd.
have Hwfj : wf_lamM md #|ρ| (Lcofix j defs).
  by move: Hwf => /= /andP [_ H]; apply/andP; split => //; apply/Nat.ltb_lt.
have Hcb : cofix_body_at ge c gd lpos ak sl W1 md ρ' 0 b lb e ls.
  by exists ρ, defs, j, lbls, FVT, fvs, tcs, ty, bd, [], (fresh k #|defs|), rels;
    do 9 (split => //); split; first by rw length_fresh.
have [r [FVT' [st [body [st' [s2 [Hs2 [Hcomp [Hok [Hpre [Hfuns [Hcenv [Hmob [Hwfb [Hm Henv]]]]]]]]]]]]]]] :=
  Sim.cofix_body_pre (off:=0) ge c gd lpos ak sl W1 ρ' 0 b lb e ls [] [] []
    (Values.frame (Values.Cpos stop) val_unit 0 ++ rest) e σ1 Hcb (Forall2_nil _) erefl.
have Hst : cofix_body_state lpos stop lb rels fvs tcs rest σ =
    at_fun (lpos lb) e (Values.Vref ls :: [] ++ []) (Values.frame (Values.Cpos stop) val_unit 0 ++ rest)
      e σ1 by [].
rw Hst in Hn.
exact: (proj1 (SimBack.back_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs n)) ρ' b Hnw W1 md r (0 + 1) (cont_cofix 0)
  body st st' FVT' 1 s2 _ HW1 Hmob Hwfb Hcomp Hok Hpre Hfuns Hcenv Hm Henv Hσ1 (Nat.le_0_l _)
  ltac:(by []) (SimBack.shape_none (cont_cofix 0) _ erefl) (SimBack.fin_star _ _ _ _ _ Hn Hs2).
Qed.

(** Every ACCUMULATE of that run meets [Dyn.accu_env_ok], when the body,
    if it has no parameters, does not go wrong. *)
Lemma cofix_body_back_accu_ok md ρ k defs i lbls tcs FVT fvs j ty bd lb rels stop rest σ :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel W v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error lbls j = Some lb ->
  Forall2 (vrel W) (fresh k #|defs|) rels ->
  (forall b, decompose_Llam bd = ([], b) -> ~ SimBack.wrong G sl (List.rev (fresh k #|defs|) ++ ρ) b) ->
  stop_at c stop -> store_inv W σ ->
  VMC.Refine.Sim.accu_ok c gd (cofix_body_state lpos stop lb rels fvs tcs rest σ).
Proof.
move=> Hcc Hmo Hwf HFV Huf Hd Hl Hrels Hnw Hstop Hσ.
apply: accu_ok_of_not_bad => s Hs Hb.
have [v Hcb] : exists v, cofix_body_sl G sl (List.rev (fresh k #|defs|) ++ ρ) (ty, bd) v.
{ case Eb: (decompose_Llam bd) => [[|id ids] b].
  - have [v Hv] := cofix_body_back md ρ k defs i lbls tcs FVT fvs j ty bd b lb rels stop rest σ s Hcc Hmo Hwf
      HFV Huf Hd Hl Eb Hrels (Hnw _ Eb) Hσ Hs (SimBack.final_bad _ _ _ Hb).
    by exists v; apply: cbs_val Eb Hv.
  - by eexists; apply: cbs_fun Eb _. }
have [W' [s' [_ [Hs' [Hh _]]]]] := cofix_body_reentry_gs md ρ k defs i lbls tcs FVT fvs j ty bd lb rels v
  stop rest σ Hcc Hmo Hwf HFV Huf Hd Hl Hrels Hcb Hstop Hσ.
exact: not_bad_of_dyn _ _ _ _ (Dyn.gstar_halt_dyn _ _ _ _ Hs' Hh) Hs Hb.
Qed.

End CofixBody.

(** ** Re-entries backed by machine runs *)

Section Machine.
Variable (ge : glob_env).
Context {cf : checker_flags} (Σ : global_env_ext).
(** The global data of the constants ([Slice.const_gd_ok]). *)
Hypothesis (Hgdc : const_gd_ok ge).
Context {UB : univs_bounded Σ} {GG : ge_global ge}.
Local Abbreviation apply_sl := (apply_sl (ccode Σ)).
Local Abbreviation eval_sl := (eval_sl (ccode Σ)).
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation run_switch_ok := (run_switch_ok (ccode Σ)).
Local Abbreviation run_switch := (run_switch (ccode Σ)).

(** The conclusion of the premises below: the word [r] the run returned
    reads as [v] in a snapshot [X'] of the final heap [h] ([Slice.snap_inv])
    whose world extends that of [X]. *)
Definition machine_post (sl : nat -> Prop) (ak : nat -> nat) (acc_pc : Z) (fw : nat -> Model.word)
    (lam : lambda) (gdp : Model.iroots) (X : snap) (h : mheap) (r : Model.word) (v : value)
    : Prop :=
  let P := compile_program ge lam in
  exists X' w, wle (sn_W X) (sn_W X') /\
    snap_inv ge ak acc_pc fw (ccode Σ) lam gdp sl X' h /\
    Repr.repr_val acc_pc fw (sn_m X') h w r /\
    vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl (sn_W X') v w.

(** Every run of the loop for [apply_varray wf ws] ([apply_state]), for
    L2 values related to [f] and [vs] in any compiled program and any
    snapshot [X] of the heap the run starts with (the world of the
    cofixpoint cells, the L2 store and the map of the locations,
    [Slice.snap_inv]), returns a word that reads as [v] in a snapshot of
    the final heap. The values may hold function slots [sl] (the closures
    of [Vm.reduce_fix]'s bodies, [Sim.vr_fix_body], over the copy of the
    block whose functions are [MAKEACCU] fragments, [Sim.vr_slot]), which
    the application does not inspect ([apply_sl]: the VM relies on typing
    for it). The loop is the one of the C loop, with primitive arrays
    ([ModelParrayStep.vm_step_pa]). *)
Definition machine_apply (f : value) (vs : list value) (v : value) : Prop :=
  forall sl ak acc_pc fw lam gdp X wf ws stop rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl (sn_W X) in
    snap_inv ge ak acc_pc fw (ccode Σ) lam gdp sl X (Model.st_heap σ0) ->
    apply_sl sl f vs v ->
    vrelP f wf -> Forall2 vrelP vs ws -> stop_at (pg_code P) stop ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw (sn_m X) σ0 (apply_state stop wf ws rest (sn_sto X)) ->
    relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (Machine.clit (pg_code P)) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    machine_post sl ak acc_pc fw lam gdp X (Model.st_heap σ1) r v.

(** Every run of [type_of_switch] on a switch accumulator of a match
    with environment [ρ] and return-type code [pt] returns a word that
    reads as [v]. *)
Definition machine_type (ρ : env) (pt : lambda) (v : value) : Prop :=
  forall acc ci brs ak acc_pc fw lam gdp X wacc z sw rest σ0 σ1 r,
    let P := compile_program ge lam in
    snap_inv ge ak acc_pc fw (ccode Σ) lam gdp noslot X (Model.st_heap σ0) ->
    arelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (sn_W X)
      (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [wacc; z]) ->
    vswitch_of z = Some sw ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw (sn_m X) σ0 (type_state sw rest (sn_sto X)) ->
    relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (Machine.clit (pg_code P)) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    machine_post noslot ak acc_pc fw lam gdp X (Model.st_heap σ1) r v.

(** Every run of [apply_switch] on a switch accumulator of a match with
    environment [ρ] and branches [brs], with an argument related to [a],
    returns a word that reads as [v]. *)
Definition machine_branch (ρ : env) (brs : lam_branches) (a v : value) : Prop :=
  forall acc ci pt ak acc_pc fw lam gdp X wacc z sw tc stop popstop warg rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (sn_W X) in
    snap_inv ge ak acc_pc fw (ccode Σ) lam gdp noslot X (Model.st_heap σ0) ->
    arelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (sn_W X)
      (Aswitch acc ci ρ pt brs) (Values.Vblock Values.atom_switch_tag [wacc; z]) ->
    vswitch_of z = Some sw -> Machine.is_tailrec_switch (sw_annot sw) = Some tc ->
    stop_at (pg_code P) stop -> popstop_at (pg_code P) #|sw_stk sw| (popstop #|sw_stk sw|) ->
    vrelP a warg ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw (sn_m X) σ0 (branch_state stop popstop sw tc warg rest (sn_sto X)) ->
    relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (Machine.clit (pg_code P)) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    machine_post noslot ak acc_pc fw lam gdp X (Model.st_heap σ1) r v.

Lemma machine_apply_of_ok f vs v : apply_ok f vs v -> machine_apply f vs v.
Proof.
move=> _ sl ak acc_pc fw lam gdp X wf ws stop rest σ0 σ1 r P vrelP Hsnap Happ Hf Hvs Hstop Hacc H32
  Hload Hrun Hfin.
exact: (apply_reentry_sl_l3 ge ak acc_pc fw (ccode Σ) Hgdc sl lam gdp X f vs v wf ws stop rest σ0 σ1
  r Hsnap Happ Hf Hvs Hstop Hacc H32 Hload Hrun Hfin).
Qed.

(** The fresh variables [k ..] are [Sim.slot_env]'s slots, in reverse. *)
Lemma fresh_map k n : fresh k n = map (fun j => Vaccu (Arel (k + j)) []) (seq 0 n).
Proof.
elim: n k => [|n IH] k //=. rw IH -seq_shift map_map Nat.add_0_r /fresh_var.
congr cons. apply: map_ext => j. by rw Nat.add_succ_r.
Qed.

Lemma slot_env_fresh k n : slot_env k n = List.rev (fresh k n).
Proof. by rw /slot_env fresh_map. Qed.

(** The bodies of [Vm.reduce_fix] ([mk_fix_body], vmvalues.ml:558-569):
    in a compiled program, the closure [[code_j + 2 | 2 | last function of
    the copy]] over the copy of a block whose code pointers are the
    [MAKEACCU (k + j)] fragments [cps] ([slots_code], the slots [k ..])
    represents the body [j] of [Conv.fix_bodies k ρ defs], which the
    comparison applies to fresh variables ([machine_apply]). *)
Lemma fix_body_vrel lam ak sl W md ρ defs i lbls FVT fvs tcs j d ids b l k cps
    (P := compile_program ge lam)
    (vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl W) :
  fix_code ge (pg_code P) (pg_globals P) (prog_lpos ge lam) md defs lbls tcs FVT ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelP v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some d -> decompose_Llam (lf_body d) = (ids, b) -> nth_error lbls j = Some l ->
  0 < #|ids| -> slots_code (pg_code P) sl k #|defs| cps ->
  nth_error (fix_bodies k ρ defs) j = Some (fix_body_val (List.rev (fresh k #|defs|) ++ ρ) d) /\
  vrelP (fix_body_val (List.rev (fresh k #|defs|) ++ ρ) d)
    (Values.Vclos (Values.Cpos (prog_lpos ge lam l + 2)) Values.closure_info
       [Values.Vinfix cps (fvs ++ [Values.Vcodes tcs]) (#|defs| - 1)]).
Proof.
move=> Hfc Hmo Hwf HFV Huf Hd Hb Hl Hn Hsl; split; first by rw /fix_bodies nth_error_map Hd.
rw /fix_body_val Hb -slot_env_fresh.
have Hj : j < #|defs| by apply/nth_error_Some; rw Hd.
apply: (vr_fix_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hfc
  Hmo (wf_fix_other _ _ _ _ Hwf Hj) HFV Huf Hd Hb Hl _ Hn (Forall2_nil _) Hsl).
by rw Nat.add_0_r.
Qed.

(** Every run of the type of the function [j] of a block of fixpoints
    ([Vm.reduce_fix], [fixtype_state]: the type code in the environment of
    the last function of the block), for a block related to the block
    [defs] closed by [ρ] in any compiled program, returns a word that reads
    as [v]. *)
Definition machine_fixtype (ρ : env) (t : lambda) (v : value) : Prop :=
  forall sl ak acc_pc fw lam gdp X md defs i lbls tcs FVT fvs j d tc rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl (sn_W X) in
    snap_inv ge ak acc_pc fw (ccode Σ) lam gdp sl X (Model.st_heap σ0) ->
    eval_sl sl ρ t v ->
    fix_code ge (pg_code P) (pg_globals P) (prog_lpos ge lam) md defs lbls tcs FVT ->
    mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelP v w) ->
    univ_fv ge ρ FVT fvs ->
    nth_error defs j = Some d -> t = lf_type d -> nth_error tcs j = Some tc ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw (sn_m X) σ0
      (fixtype_state tc (fixv (prog_lpos ge lam) lbls fvs tcs (#|defs| - 1)) rest (sn_sto X)) ->
    relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (Machine.clit (pg_code P)) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    machine_post sl ak acc_pc fw lam gdp X (Model.st_heap σ1) r v.

Lemma machine_fixtype_of_ok ρ t v : eval_ok ρ t v -> machine_fixtype ρ t v.
Proof.
move=> _ sl ak acc_pc fw lam gdp X md defs i lbls tcs FVT fvs j d tc rest σ0 σ1 r P vrelP Hsnap Hev Hfc
  Hmo Hwf HFV Huf Hd Et Htc Hacc H32 Hload Hrun Hfin; subst t.
exact: (fixtype_reentry_l3 ge ak acc_pc fw (ccode Σ) Hgdc sl lam gdp X md ρ defs i lbls tcs FVT fvs j d
  tc v rest σ0 σ1 r Hsnap Hfc Hmo Hwf HFV Huf Hd Htc Hev Hacc H32 Hload Hrun Hfin).
Qed.

(** ** Cofixpoints ([Vm.reduce_cofix], vm.ml:99-107)

    Every run of the type of the cofixpoint [j] of a block of cofixpoints
    ([fixtype_state]: the type code in the environment of the closure of a
    body of the block, [Sim.cofix_clos], whose accumulators are the cells
    [l0 ..] of the store), for a block related to the block [defs] closed
    by [ρ] in any compiled program, returns a word that reads as [v]. *)
Definition machine_cofixtype (ρ : env) (t : lambda) (v : value) : Prop :=
  forall sl ak acc_pc fw lam gdp X md defs i lbls tcs FVT fvs l0 lb j ty bd tc rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl (sn_W X) in
    snap_inv ge ak acc_pc fw (ccode Σ) lam gdp sl X (Model.st_heap σ0) ->
    eval_sl sl ρ t v ->
    cofix_code ge (pg_code P) (pg_globals P) (prog_lpos ge lam) md defs lbls tcs FVT ->
    mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelP v w) ->
    univ_fv ge ρ FVT fvs ->
    nth_error defs j = Some (ty, bd) -> t = ty -> nth_error tcs j = Some tc ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    Repr.repr_state acc_pc fw (sn_m X) σ0
      (fixtype_state tc (cofix_clos (prog_lpos ge lam) #|defs| l0 fvs tcs lb) rest (sn_sto X)) ->
    relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (Machine.clit (pg_code P)) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    machine_post sl ak acc_pc fw lam gdp X (Model.st_heap σ1) r v.

Lemma machine_cofixtype_of_ok ρ t v : eval_ok ρ t v -> machine_cofixtype ρ t v.
Proof.
move=> _ sl ak acc_pc fw lam gdp X md defs i lbls tcs FVT fvs l0 lb j ty bd tc rest σ0 σ1 r P vrelP
  Hsnap Hev Hfc Hmo Hwf HFV Huf Hd Et Htc Hacc H32 Hload Hrun Hfin; subst t.
exact: (cofixtype_reentry_l3 ge ak acc_pc fw (ccode Σ) Hgdc sl lam gdp X md ρ defs i lbls tcs FVT fvs
  l0 lb j ty bd tc v rest σ0 σ1 r Hsnap Hfc Hmo Hwf HFV Huf Hd Htc Hev Hacc H32 Hload Hrun Hfin).
Qed.

(** [Conv.cofix_body_val] with a body the VM can run ([eval_ok]). *)
Inductive cofix_body_ok (ρ' : env) : lambda * lambda -> value -> Prop :=
| cbo_fun ty bd ids b :
    decompose_Llam bd = (ids, b) -> ids <> [] ->
    cofix_body_ok ρ' (ty, bd) (Vclos ρ' #|ids| b)
| cbo_val ty bd b v :
    decompose_Llam bd = ([], b) -> eval_ok ρ' b v ->
    cofix_body_ok ρ' (ty, bd) v.

Lemma cofix_body_of_ok ρ' d v : cofix_body_ok ρ' d v -> cofix_body_val (ccode Σ) ρ' d v.
Proof.
case=> [ty bd ids b Hb Hne|ty bd b w Hb He]; first exact: cbv_fun.
exact: cbv_val Hb ((eval_ok_eval (ccode Σ)).1 _ _ _ He).
Qed.

(** Every run of the body [j] of a block of cofixpoints as
    [Vmvalues.mk_cofix_body] starts it ([cofix_body_state]), for a block
    related to the block [defs] closed by [ρ] in any compiled program and
    fresh variables [rels] related to those of the comparison (the
    environment [ρ'] of the body is [List.rev (fresh k #|defs|) ++ ρ]),
    returns a word that reads as [v]: the closure of the body applied to
    its self accumulator when the body has parameters, its value
    otherwise ([Conv.cofix_body_val], here [cofix_body_sl]: the value of
    a body without parameters inspects no slot, as [machine_fixtype]).
    The map [m0] of the locations is that of the snapshot extended with
    the location of the new cell; the global data read in it as in the
    snapshot ([repr_gd]). The world of the snapshot after the run gives
    the self accumulator the mark [Sim.self_mark]. *)
Definition machine_cofix_body (ρ' : env) (d : lambda * lambda) (v : value) : Prop :=
  forall sl ak acc_pc fw lam gdp X m0 md ρ k defs i lbls tcs FVT fvs j lb rels stop rest σ0 σ1 r,
    let P := compile_program ge lam in
    let vrelP := vrelW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak sl (sn_W X) in
    snap_inv ge ak acc_pc fw (ccode Σ) lam gdp sl X (Model.st_heap σ0) ->
    ρ' = List.rev (fresh k #|defs|) ++ ρ ->
    cofix_code ge (pg_code P) (pg_globals P) (prog_lpos ge lam) md defs lbls tcs FVT ->
    mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
    (forall q j, nth_error FVT q = Some (FVrel j) ->
       exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrelP v w) ->
    univ_fv ge ρ FVT fvs ->
    nth_error defs j = Some d -> nth_error lbls j = Some lb ->
    Forall2 vrelP (fresh k #|defs|) rels -> cofix_body_sl (ccode Σ) sl ρ' d v ->
    stop_at (pg_code P) stop ->
    prog_acc acc_pc (pg_code P) -> prog_int32 (pg_code P) ->
    repr_gd acc_pc fw (pg_globals P) gdp m0 (Model.st_heap σ0) ->
    Repr.repr_state acc_pc fw m0 σ0
      (cofix_body_state (prog_lpos ge lam) stop lb rels fvs tcs rest (sn_sto X)) ->
    relations.rtc (ModelParrayStep.vm_step_pa (pg_code P) (Machine.clit (pg_code P)) acc_pc gdp) σ0 σ1 ->
    Model.final (pg_code P) σ1 r ->
    machine_post sl ak acc_pc fw lam gdp X (Model.st_heap σ1) r v.

Lemma machine_cofix_body_of_ok ρ' d v : cofix_body_ok ρ' d v -> machine_cofix_body ρ' d v.
Proof.
move=> _ sl ak acc_pc fw lam gdp X m0 md ρ k defs i lbls tcs FVT fvs j lb rels stop rest σ0 σ1 r P vrelP
  Hsnap Eρ Hcc Hmo Hwf HFV Huf Hd Hl Hrels Hcb Hstop Hacc H32 Hgd0 Hload Hrun Hfin; subst ρ'.
case: d Hd Hcb => ty bd Hd Hcb.
have Hcs := const_slots_mono ge _ _ _ ak noslot sl (fun n (H : noslot n) => False_ind _ H) _ (ccode Σ)
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap).
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hsnap.
have [W' [s' [HW [Hs [Hh [Hv Hsto']]]]]] :=
  cofix_body_reentry_gs ge _ _ _ ak sl (ccode Σ) (sn_W X) Hcs md ρ k defs i lbls tcs FVT fvs j ty bd lb
    rels v stop rest (sn_sto X) Hcc Hmo Hwf HFV Huf Hd Hl Hrels Hcb Hstop Hsto.
have Hok := accu_ok_of_halt _ _ _ _ Hs Hh.
have [m' [Hr' [Hgd' Hv']]] := l3_co_of_l2_halt acc_pc fw _ _ gdp _ _ _ _ _ _ Hacc H32
  (compile_program_tailcall ge Hgdc lam) (Dyn.gstar_star _ _ _ _ Hs) Hh Hok Hload Hgd0 Hrun Hfin.
exists (mk_snap W' (Machine.st_store s') m'), (Machine.st_accu s'); split => //.
split => //.
exact: (snap_inv_final ge ak acc_pc fw (ccode Σ) lam gdp sl (sn_W X) W' m' σ1 s' HW
  (si_consts _ _ _ _ _ _ _ _ _ _ Hsnap) Hsto' Hr' Hgd').
Qed.

Lemma machine_type_of_ok ρ pt v : eval_ok ρ pt v -> machine_type ρ pt v.
Proof.
move=> Hev acc ci brs ak acc_pc fw lam gdp X wacc z sw rest σ0 σ1 r P Hsnap Har Hz Hacc H32
  Hload Hrun Hfin.
exact: (type_reentry_l3 ge ak acc_pc fw (ccode Σ) Hgdc lam gdp X acc ci ρ pt brs wacc z sw v rest
  σ0 σ1 r Hsnap Har Hz Hev Hacc H32 Hload Hrun Hfin).
Qed.

Lemma machine_branch_of_ok ρ brs a v : run_switch_ok ρ brs a v -> machine_branch ρ brs a v.
Proof.
move=> Hrs acc ci pt ak acc_pc fw lam gdp X wacc z sw tc stop popstop warg rest σ0 σ1 r P vrelP
  Hsnap Har Hz Htc Hstop Hpop Ha Hacc H32 Hload Hrun Hfin.
exact: (branch_reentry_l3 ge ak acc_pc fw (ccode Σ) Hgdc lam gdp X acc ci ρ pt brs wacc z sw tc stop
  popstop a v warg rest σ0 σ1 r Hsnap Har Hz Htc Hstop Hpop Hrs Ha Hacc H32 Hload Hrun Hfin).
Qed.

Lemma run_switch_of_ok ρ brs a v : run_switch_ok ρ brs a v -> run_switch ρ brs a v.
Proof.
case=> [tag b w Hb He|tag vs ids b w Ht Hb _ He].
- exact: rs_int Hb ((eval_ok_eval (ccode Σ)).1 _ _ _ He).
- exact: rs_block Ht Hb ((eval_ok_eval (ccode Σ)).1 _ _ _ He).
Qed.

(** The comparison whose re-entries the VM can carry out ([_ok]). *)
Definition conv_val_ok : conv_pb -> nat -> value -> value -> Prop :=
  conv_val_with Σ apply_ok eval_ok run_switch_ok eval_ok eval_ok cofix_body_ok.

(** The comparison whose re-entries are backed by runs of the loop. *)
Definition conv_val_m : conv_pb -> nat -> value -> value -> Prop :=
  conv_val_with Σ (fun f vs v => apply_ok f vs v /\ machine_apply f vs v)
    (fun ρ t v => eval_ok ρ t v /\ machine_type ρ t v)
    (fun ρ brs a v => run_switch_ok ρ brs a v /\ machine_branch ρ brs a v)
    (fun ρ t v => eval_ok ρ t v /\ machine_fixtype ρ t v)
    (fun ρ t v => eval_ok ρ t v /\ machine_cofixtype ρ t v)
    (fun ρ d v => cofix_body_ok ρ d v /\ machine_cofix_body ρ d v).

Theorem conv_m_conv pb k v1 v2 : conv_val_m pb k v1 v2 -> conv_val Σ pb k v1 v2.
Proof.
move=> H; apply: conv_with_conv.
apply: (conv_with_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
- by move=> f vs v [/((eval_ok_eval (ccode Σ)).2.2)].
- by move=> ρ t v [/((eval_ok_eval (ccode Σ)).1)].
- by move=> ρ brs a v [/run_switch_of_ok].
- by move=> ρ t v [/((eval_ok_eval (ccode Σ)).1)].
- by move=> ρ t v [/((eval_ok_eval (ccode Σ)).1)].
- by move=> ρ d v [/cofix_body_of_ok].
Qed.

Theorem conv_ok_m pb k v1 v2 : conv_val_ok pb k v1 v2 -> conv_val_m pb k v1 v2.
Proof.
apply: conv_with_mono.
- by move=> f vs v H; split; last exact: machine_apply_of_ok.
- by move=> ρ t v H; split; last exact: machine_type_of_ok.
- by move=> ρ brs a v H; split; last exact: machine_branch_of_ok.
- by move=> ρ t v H; split; last exact: machine_fixtype_of_ok.
- by move=> ρ t v H; split; last exact: machine_cofixtype_of_ok.
- by move=> ρ d v H; split; last exact: machine_cofix_body_of_ok.
Qed.

End Machine.

(** ** The main theorem with the comparison's re-entries as C runs

    [Main.vm_conv_sound] with [Hconv] stated on [conv_val_m]. *)
Section VMConvM.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Hypotheses (Hgdc1 : const_gd_ok ge1) (Hgdc2 : const_gd_ok ge2).
Context (R : context -> term -> term -> Prop) (HR : vm_inv Σ R).

Theorem vm_conv_sound_m pb Γ t1 t2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (HR12 : R Γ t1 t2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (Machine.clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (Machine.clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2,
       eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val_m ge1 Σ pb #|Γ| v1 v2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
exact: (vm_conv_sound Σ wfΣ Hmk HPT ge1 ge2 Hgdc1 Hgdc2 R HR pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  HR12 Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2 Hcs1 Hcs2 Hsto1 Hsto2 Hprog_acc1 Hprog_acc2
  Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2 Hrun1 Hfinal1 Hrun2 Hfinal2
  (fun v1 v2 X1 X2 He1 He2 Hr1 Hr2 =>
     conv_m_conv ge1 Σ _ _ _ _ (Hconv v1 v2 X1 X2 He1 He2 Hr1 Hr2))).
Qed.

End VMConvM.

(** [vm_conv_sound_m] for two terms with convertible types ([VmInv.R_vm]). *)
Section VMConvMTyped.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Variables (ge1 ge2 : glob_env).
Context {GG1 : ge_global ge1} {GG2 : ge_global ge2}.
Hypotheses (Hgdc1 : const_gd_ok ge1) (Hgdc2 : const_gd_ok ge2).
Context (Heta : eta_meta Σ).

Theorem vm_conv_sound_m_typed pb Γ t1 t2 T1 T2 l1 l2
    ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1
    ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
    (P1 := compile_program ge1 l1) (P2 := compile_program ge2 l2)
    (Hty1 : Σ ;;; Γ |- t1 : T1) (Hty2 : Σ ;;; Γ |- t2 : T2) (HT : Σ ;;; Γ |- T1 =s T2)
    (Htrans1 : vm_lambda_of_term Σ (ccode Σ) t1 = Some l1)
    (Htrans2 : vm_lambda_of_term Σ (ccode Σ) t2 = Some l2)
    (Hwf1 : wf_lam #|Γ| l1) (Hwf2 : wf_lam #|Γ| l2)
    (Hterm1 : exists v1, eval (ccode Σ) (rel_env #|Γ|) l1 v1)
    (Hterm2 : exists v2, eval (ccode Σ) (rel_env #|Γ|) l2 v2)
    (Hfv1 : fv_loaded ge1 ak1 W1 l1 (rel_env #|Γ|) envv1)
    (Hfv2 : fv_loaded ge2 ak2 W2 l2 (rel_env #|Γ|) envv2)
    (Hcs1 : const_slotsW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1)
    (Hcs2 : const_slotsW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2)
    (Hsto1 : store_invW ge1 (pg_code P1) (pg_globals P1) (prog_lpos ge1 l1) ak1 noslot (ccode Σ) W1 sto1)
    (Hsto2 : store_invW ge2 (pg_code P2) (pg_globals P2) (prog_lpos ge2 l2) ak2 noslot (ccode Σ) W2 sto2)
    (Hprog_acc1 : prog_acc acc1 (pg_code P1)) (Hprog_acc2 : prog_acc acc2 (pg_code P2))
    (Hprog_int32_1 : prog_int32 (pg_code P1)) (Hprog_int32_2 : prog_int32 (pg_code P2))
    (Hload1 : Repr.repr_state acc1 fw1 m1 σ01 (Machine.mkState (Values.Cpos 0) sp1 a1 envv1 x1 sto1))
    (Hload2 : Repr.repr_state acc2 fw2 m2 σ02 (Machine.mkState (Values.Cpos 0) sp2 a2 envv2 x2 sto2))
    (Hgd1 : repr_gd acc1 fw1 (pg_globals P1) gdp1 m1 (Model.st_heap σ01))
    (Hgd2 : repr_gd acc2 fw2 (pg_globals P2) gdp2 m2 (Model.st_heap σ02))
    (Hrun1 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P1) (Machine.clit (pg_code P1)) acc1 gdp1) σ01 σ11)
    (Hfinal1 : Model.final (pg_code P1) σ11 r1)
    (Hrun2 : relations.rtc (ModelParrayStep.vm_step_pa (pg_code P2) (Machine.clit (pg_code P2)) acc2 gdp2) σ02 σ12)
    (Hfinal2 : Model.final (pg_code P2) σ12 r2)
    (Hconv : forall v1 v2 X1 X2,
       eval (ccode Σ) (rel_env #|Γ|) l1 v1 -> eval (ccode Σ) (rel_env #|Γ|) l2 v2 ->
       reads Σ ge1 ak1 acc1 fw1 gdp1 l1 X1 (Model.st_heap σ11) r1 v1 ->
       reads Σ ge2 ak2 acc2 fw2 gdp2 l2 X2 (Model.st_heap σ12) r2 v2 ->
       conv_val_m ge1 Σ pb #|Γ| v1 v2) :
  ∥ pbηp pb Σ Γ t1 t2 ∥.
Proof.
exact: (vm_conv_sound_m Σ wfΣ Hmk HPT ge1 ge2 Hgdc1 Hgdc2 (R_vm Σ) (R_vm_vm_inv Σ wfΣ Heta HPT) pb Γ t1 t2 l1 l2
  ak1 acc1 fw1 gdp1 sp1 a1 envv1 x1 W1 sto1 m1 σ01 σ11 r1 ak2 acc2 fw2 gdp2 sp2 a2 envv2 x2 W2 sto2 m2 σ02 σ12 r2
  (R_vm_same_type Σ Γ t1 t2 T1 T2 Hty1 Hty2 HT) Htrans1 Htrans2 Hwf1 Hwf2 Hterm1 Hterm2 Hfv1 Hfv2 Hcs1 Hcs2 Hsto1 Hsto2
  Hprog_acc1 Hprog_acc2 Hprog_int32_1 Hprog_int32_2 Hload1 Hload2 Hgd1 Hgd2
  Hrun1 Hfinal1 Hrun2 Hfinal2 Hconv).
Qed.

End VMConvMTyped.

End PrimTable.
