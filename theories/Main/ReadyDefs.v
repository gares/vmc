(** * Values ready for the L3 conversion test, from typing

    The L3 model of [vconv.ml] (Refine/ConvL3.v) re-enters the machine:
    it applies closures to fresh variables, runs the return-type code of a
    stuck match and its branches on constructors of fresh variables. Each
    re-entry is an L3 run that reached [final], hence a finite L2 run
    (Halting.v's [vm_run_full_final]), hence an L1 run ([SimBack.back],
    Main/ReentryBack.v) provided L1 does not go wrong there (L1 progress).
    This file defines what makes L1 progress hold at every re-entry, and
    stay true of the results: [vready K v].

    - [swok v]: every stuck match inside [v] is stuck on an accumulator
      (evaluation only builds such matches, [eval_ok_swok]); the L3 model
      follows the scrutinee of a stuck match only when it is an
      accumulator ([whd_accu3]).
    - [typed_at K v]: [v] denotes, at depth [K] (fresh variables are
      levels below [K], [Conv.den]), a term well typed in some context of
      length [K].
    - [clos_typed K ρ n b]: the closure [Vclos ρ n b] applied to [n] fresh
      variables (levels [K .. K + n - 1]) runs code for a term well typed
      in a context of length [K + n]: every application of the closure
      to at most [n] fresh variables makes progress, and so does its
      result.
    - [sw_typed K ci ρ pt brs]: [ρ], [pt], [brs] are the environment, the
      return-type code and the branches of a well-typed match (the data of
      [Denote.da_switch]): its return type and its branches on
      constructors applied to fresh variables make progress.
    - [vready K v]: structurally, every closure in [v] is [clos_typed],
      every stuck match is [sw_typed] and stuck on an accumulator, every
      fixpoint is [fix_typed] and every cofixpoint [cofix_typed]. Only
      closures and matches are re-entered, so this is all the comparison
      needs; unlike [typed_at] it survives the application of an
      accumulator to a fresh variable (eta), whose type need not be a
      product on one side alone.
    - [switch_safe ρ brs a]: the branch of [brs] that [a] selects exists,
      has the arity of [a], and its body does not go wrong: the condition
      under which the branch re-entry evaluates ([run_switch_ok]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import Lists.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICTyping.
From VMC.Compile Require Import Sim SimBack Progress.
From VMC.Lambda Require Import Syntax Translate Eval Otr Ctable Denote ConvLift Conv.
From VMC.Spec Require ArrOps.
From VMC.Main Require Import ReentrySwitch.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Stuck matches are stuck on accumulators

    [swok G v] also says that the code inside [v] (of closures, fixpoints,
    stuck matches) names only constants that evaluate in the table [G]
    ([consts_ok], Ctable.v): the re-entries run that code, and L1 goes
    wrong on the other constants ([SimBack.w_const]). *)

(** The branches of a match name only constants that evaluate. *)
Definition consts_brs (G : ctable) (brs : lam_branches) : bool :=
  forallb (consts_ok G) (constant_branches brs) &&
  forallb (fun '(_, b) => consts_ok G b) (nonconstant_branches brs).

Fixpoint swok (G : ctable) (v : value) : bool :=
  match v with
  | Vclos ρ _ b => forallb (swok G) ρ && consts_ok G b
  | Vint _ => true
  | Vblock _ vs => forallb (swok G) vs
  | Vaccu a vs => atom_swok G a && forallb (swok G) vs
  | Vfix ρ defs i args =>
    forallb (swok G) ρ && forallb (swok G) args &&
    (if nth_error defs i is Some d then #|args| <=? lf_rarg d else true) && consts_defs G defs
  | Vcofix ρ defs i args =>
    forallb (swok G) ρ && forallb (swok G) args &&
    (if nth_error defs i is Some d then #|args| <=? cofix_ar d.2 else true) &&
    forallb (fun '(ty, bd) => consts_ok G ty && consts_ok G bd) defs
  | Vuinst _ => true
  | Varr es d => forallb (swok G) es && swok G d
  end
with atom_swok (G : ctable) (a : atom) : bool :=
  match a with
  | Aswitch acc _ ρ pt brs =>
    (if acc is Vaccu _ _ then true else false) && swok G acc && forallb (swok G) ρ &&
    consts_ok G pt && consts_brs G brs
  | Afix acc ρ defs _ args =>
    (if acc is Vaccu _ _ then true else false) && swok G acc && forallb (swok G) ρ &&
    forallb (swok G) args && consts_defs G defs
  | Aproj _ acc => (if acc is Vaccu _ _ then true else false) && swok G acc
  | Arel _ | Asort _ | Aind _ | Aconst _ => true
  end.

Section Swok.
Context (G : ctable).
#[local] Abbreviation consts_ok := (consts_ok G).
#[local] Abbreviation consts_defs := (consts_defs G).
#[local] Abbreviation consts_brs := (consts_brs G).
#[local] Abbreviation fixok := (fixok G).
#[local] Abbreviation swok := (swok G).
#[local] Abbreviation atom_swok := (atom_swok G).
#[local] Abbreviation eval_ok := (eval_ok G).
#[local] Abbreviation eval_args_ok := (eval_args_ok G).
#[local] Abbreviation apply_ok := (apply_ok G).

(** [swok] also bounds the arguments of fixpoints and of cofixpoints
    ([Progress.cofix_ar]), everywhere (also inside accumulators): it
    implies [Progress.fixok]. *)
Lemma swok_fixok_all :
  (forall v, swok v -> fixok v) /\ (forall a, atom_swok a -> True).
Proof.
apply: value_atom_ind => //=.
- move=> ρ n b /Forall_forall H /andP [/forallb_forall H1 ->]; rw andbT.
  by apply/forallb_forall => x Hx; apply: H => //; apply: H1.
- move=> tag vs /Forall_forall H /forallb_forall H1.
  by apply/forallb_forall => x Hx; apply: H => //; apply: H1.
- move=> ρ defs i args /Forall_forall Hρ /Forall_forall Ha
    /andP [/andP [/andP [/forallb_forall H1 /forallb_forall H2] ->] ->].
  rw !andbT; apply/andP; split; apply/forallb_forall => x Hx.
  + by apply: Hρ => //; apply: H1.
  + by apply: Ha => //; apply: H2.
- move=> ρ defs i args /Forall_forall Hρ /Forall_forall Ha
    /andP [/andP [/andP [/forallb_forall H1 /forallb_forall H2] ->] ->].
  rw !andbT; apply/andP; split; apply/forallb_forall => x Hx.
  + by apply: Hρ => //; apply: H1.
  + by apply: Ha => //; apply: H2.
- move=> es d /Forall_forall H Hd /andP [/forallb_forall H1 /Hd ->]; rw andbT.
  by apply/forallb_forall => x Hx; apply: H => //; apply: H1.
Qed.

Lemma swok_fixok v : swok v -> fixok v.
Proof. exact: swok_fixok_all.1. Qed.

Lemma forallb_swok_fixok vs : forallb swok vs -> forallb fixok vs.
Proof. by move=> /forallb_forall H; apply/forallb_forall => x /H; apply: swok_fixok. Qed.

Lemma swok_fresh k n : forallb swok (fresh k n).
Proof. by elim: n k => //= n IH k; rw IH. Qed.

Lemma swok_sconst c : swok (value_of_sconst c).
Proof.
elim/sconst_ind_all: c => //= tag args IH.
by rw forallb_map; apply: (Forall_and_forallb _ _ _ _ IH IH) => x H _.
Qed.

Lemma swok_fix_vals ρ defs n :
  forallb swok ρ -> consts_defs defs -> forallb swok (fix_vals ρ defs n).
Proof. by move=> H Hd; elim: n => //= n ->; rw H Hd andbT /=; case: nth_error. Qed.

Lemma swok_fix_env ρ defs : forallb swok ρ -> consts_defs defs -> forallb swok (fix_env ρ defs).
Proof. by move=> H Hd; rw /fix_env forallb_app H andbT; apply: swok_fix_vals. Qed.

Lemma swok_clos ρ n b : swok (Vclos ρ n b) = forallb swok ρ && consts_ok b.
Proof. by []. Qed.

Lemma swok_vfix ρ defs i args :
  swok (Vfix ρ defs i args) =
  forallb swok ρ && forallb swok args &&
  (if nth_error defs i is Some d then #|args| <=? lf_rarg d else true) && consts_defs defs.
Proof. by []. Qed.

Lemma swok_accu a vs : swok (Vaccu a vs) = atom_swok a && forallb swok vs.
Proof. by []. Qed.

Lemma swok_cofix_env ρ defs :
  forallb swok ρ -> forallb (fun '(ty, bd) => consts_ok ty && consts_ok bd) defs ->
  forallb swok (cofix_env ρ defs).
Proof.
move=> H Hd; rw /cofix_env forallb_app H andbT.
by elim: #|defs| => //= n ->; rw H Hd andbT /=; case: nth_error.
Qed.

Lemma swok_arr_eval op vs r :
  forallb swok vs -> ArrOps.arr_eval val_int val_arr op vs = Some r -> swok (value_of_arr_res r).
Proof using Type.
have Hset l n e : forallb swok l -> swok e -> forallb swok (ArrOps.list_set l n e).
  elim: l n => [|x l IH] [|n] //= /andP [Hx Hl] He; first by rw He Hl.
  by rw Hx IH.
have Hrep n e : swok e -> forallb swok (repeat e n).
  by move=> He; elim: n => //= n ->; rw He.
have Hnth l n d : forallb swok l -> swok d -> swok (nth n l d).
  elim: l n => [|x l IH] [|n] //= /andP [Hx Hl] Hd; [exact: Hx|exact: IH].
case: op; case: vs => [|a [|b [|c [|? ?]]]] //=.
all: case: a => //=; try (case: (val_int b) => [i|] //=).
all: intros; match goal with H : Some _ = Some _ |- _ => case: H => <- end; rw /=.
all: repeat match goal with H : is_true (_ && _) |- _ => case/andP: H => ? ? end.
all: rw /ArrOps.arr_make /ArrOps.arr_get /ArrOps.arr_set ?Hrep ?Hset ?Hnth //= ?andbT //.
all: by apply/andP.
Qed.

Lemma eval_ok_swok_all (HG : consts_bodies G) :
  (forall ρ l v, eval_ok ρ l v -> forallb swok ρ -> consts_ok l -> swok v) /\
  (forall ρ ls vs, eval_args_ok ρ ls vs -> forallb swok ρ -> forallb consts_ok ls ->
     forallb swok vs) /\
  (forall f vs v, apply_ok f vs v -> swok f -> forallb swok vs -> swok v) /\
  (forall v w, force_ok G v w -> swok v -> swok w).
Proof.
apply: eval_ok_all_mut.
- by move=> ρ n v E H _; exact: nth_error_forallb E H.
- by move=> ρ ids b H /= Hb; rw H Hb.
- move=> ρ f args vf vs v _ IHa _ IHf _ IHp H /= /andP [Hf Ha].
  exact: IHp (IHf H Hf) (IHa H Ha).
- by move=> *.
- by move=> ρ tag args vs _ IHa H /= Ha; exact: IHa H Ha.
- move=> ρ ci pt sc brs tag b v _ IHsc Hnth _ IHb H /= /andP [/andP [/andP [_ Hsc] Hcs] _].
  exact: IHb H (nth_error_forallb Hnth Hcs).
- move=> ρ ci pt sc brs tag vs ids b v _ IHsc _ Hnth _ _ IHb H
    /= /andP [/andP [/andP [_ Hsc] _] Hbs].
  have /= Hvs := IHsc H Hsc.
  apply: IHb; first by rw forallb_rev_app H Hvs.
  exact: (nth_error_forallb Hnth Hbs).
- move=> ρ ci pt sc brs a args _ IHsc H /= /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  by move: (IHsc H Hsc) => /= ->; rw H Hpt /consts_brs Hcs Hbs.
- by move=> *.
- by move=> *.
- move=> ρ dom codom vd vc _ IHd _ IHc H /= /andP [Hd Hc].
  by rw (IHd H Hd) (IHc H Hc).
- move=> ρ na d b vd v _ IHd _ IHb H /= /andP [Hd Hb].
  have Hvd := IHd H Hd.
  by apply: IHb Hb; rw /= Hvd H.
- by move=> ρ c _ _; apply: swok_sconst.
- move=> ρ init defs H Hd /=; apply/andP; split; last exact: Hd.
  by rw H; case: nth_error.
- by move=> ρ p c tag vs v _ IHc _ Hn H /= Hc; exact: nth_error_forallb Hn (IHc H Hc).
- by move=> ρ p c a args _ IHc H /= Hc; rw andbT; exact: IHc H Hc.
- by move=> ρ kn m b v Hg _ IHb _ _; exact: IHb isT (HG.1 _ _ _ Hg).
- by move=> *.
- by move=> *.
- by move=> ρ kn op args xs [i|[]|[]|[]|[]] *.
- by move=> ρ kn op args vs _ IHa _ _ H /= /andP [_ Ha]; exact: IHa H Ha.
- by move=> ρ init defs H /= Hd; rw H Hd andbT /=; case: nth_error.
- move=> ρ ci pt sc brs ρc defs i args tag b v _ IHsc _ IHf Hnth _ IHb H
    /= /andP [/andP [/andP [_ Hsc] Hcs] _].
  exact: IHb H (nth_error_forallb Hnth Hcs).
- move=> ρ ci pt sc brs ρc defs i args tag vs ids b v _ IHsc _ IHf _ Hnth _ _ IHb H
    /= /andP [/andP [/andP [_ Hsc] _] Hbs].
  have /= Hvs := IHf (IHsc H Hsc).
  apply: IHb; first by rw forallb_rev_app H Hvs.
  exact: (nth_error_forallb Hnth Hbs).
- move=> ρ ci pt sc brs ρc defs i args a aargs _ IHsc _ IHf H
    /= /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  by move: (IHf (IHsc H Hsc)) => /= ->; rw H Hpt /consts_brs Hcs Hbs.
- move=> ρ p c ρc defs i args tag vs v _ IHc _ IHf _ Hn H /= Hc.
  exact: nth_error_forallb Hn (IHf (IHc H Hc)).
- by move=> ρ p c ρc defs i args a aargs _ IHc _ IHf H /= Hc; rw andbT; exact: IHf (IHc H Hc).
- by move=> *.
- by move=> *.
- move=> ρ kn u m b vf u' v _ Hg _ IHf _ _ IHp _ _.
  by apply: IHp => //; apply: IHf => //; rw consts_ok_mkLlam; exact: HG.2 _ _ _ _ Hg.
- by move=> *.
- by move=> ρ args def vs vd _ IHa _ IHd H /= /andP [Ha Hd]; rw (IHa H Ha) (IHd H Hd).
- move=> ρ kn u op p args vs r _ IHa _ He H /= /andP [_ /andP [_ Ha]].
  exact: swok_arr_eval (IHa H Ha) He.
- move=> ρ kn u u' op p args vp vs _ IHp _ IHa _ _ _ _ _ H /= /andP [_ /andP [Hp Ha]].
  by rw (IHp H Hp) (IHa H Ha).
- by move=> *.
- move=> ρ l ls v vs _ IHl _ IHls H /= /andP [Hl Hls].
  by rw (IHl H Hl) (IHls H Hls).
- move=> ρ n b vs v _ _ _ IHb; rw swok_clos => /andP [H1 Hb] H2.
  by apply: IHb Hb; rw forallb_rev_app H1 H2.
- move=> ρ n b vs _ _; rw swok_clos => /andP [H1 Hb] H2.
  by rw swok_clos forallb_rev_app H1 H2 Hb.
- move=> ρ n b vs1 vs2 v1 v _ _ _ _ IHb _ IHp; rw swok_clos => /andP [H1 Hb].
  rw forallb_app => /andP [H2 H3].
  apply: IHp H3; apply: IHb Hb.
  by rw forallb_rev_app H1 H2.
- move=> a args vs _; rw swok_accu => /andP [H1 H2] H3.
  by rw swok_accu H1 forallb_app H2 H3.
- move=> ρ defs i args vs d _ Hd Hle; rw swok_vfix => /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  by rw swok_vfix H1 forallb_app H2 H3 Hd Hcd andbT /=; apply/Nat.leb_le.
- move=> ρ defs i args vs d a aargs _ _ Ha; rw swok_vfix => /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  have H4 : forallb swok (args ++ vs) by rw forallb_app H2 H3.
  have /= -> := nth_error_forallb Ha H4.
  by rw H1 Hcd (forallb_firstn _ _ _ H4) (forallb_skipn _ _ _ H4).
- move=> ρ defs i args vs d ids b vr v _ Hd Hb _ _ _ _ IHb; rw swok_vfix =>
    /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  apply: IHb; last exact: consts_body _ _ _ _ _ _ Hcd Hd Hb.
  by rw forallb_rev_app forallb_app H2 H3 (swok_fix_env _ _ H1 Hcd).
- move=> ρ defs i args vs d ids b vr _ Hd Hb _ _ _; rw swok_vfix =>
    /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  rw swok_clos forallb_rev_app forallb_app H2 H3 (swok_fix_env _ _ H1 Hcd).
  by rw (consts_body _ _ _ _ _ _ Hcd Hd Hb).
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v _ Hd Hb _ _ E _ _ _ IHb _ IHp; rw swok_vfix =>
    /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  have : forallb swok (vs1 ++ vs2) by rw -E forallb_app H2 H3.
  rw forallb_app => /andP [H4 H5]; apply: IHp H5.
  apply: IHb; last exact: consts_body _ _ _ _ _ _ Hcd Hd Hb.
  by rw forallb_rev_app H4 (swok_fix_env _ _ H1 Hcd).
- move=> ρ defs i args vs ty bd ids b _ Hd Hb Hle /= /andP [/andP [/andP [H1 H2] _] Hcd] H3.
  rw H1 forallb_app H2 H3 Hd Hcd andbT /= (cofix_ar_decompose _ _ _ Hb).
  exact/Nat.leb_le.
- by move=> *.
- move=> ρ defs i args ty bd ids b v w Hd Hb _ _ IHb _ IHf /= /andP [/andP [/andP [H1 H2] _] Hcd].
  apply: IHf; apply: IHb.
  + by rw forallb_rev_app H2 (swok_cofix_env _ _ H1 Hcd).
  + have /andP [_ Hbd] := nth_error_forallb Hd Hcd.
    exact: consts_decompose _ _ _ _ Hbd Hb.
Qed.

(** Evaluation keeps [swok], given code and compiled bodies that name only
    constants that evaluate. *)
Lemma eval_ok_swok (HG : consts_bodies G) :
  (forall ρ l v, eval_ok ρ l v -> forallb swok ρ -> consts_ok l -> swok v) /\
  (forall ρ ls vs, eval_args_ok ρ ls vs -> forallb swok ρ -> forallb consts_ok ls ->
     forallb swok vs) /\
  (forall f vs v, apply_ok f vs v -> swok f -> forallb swok vs -> swok v).
Proof. by have [H1 [H2 [H3 _]]] := eval_ok_swok_all HG. Qed.

Lemma run_switch_ok_swok (HG : consts_bodies G)
    ρ brs a v :
  run_switch_ok G ρ brs a v -> forallb swok ρ -> consts_brs brs -> swok a -> swok v.
Proof.
move=> Hrs Hρ Hcb; move: Hcb; rw /consts_brs => /andP [Hcs Hbs]; move: Hrs.
case=> [tag b v' Hb He|tag vs ids b v' _ Hb _ He] Ha.
- exact: (eval_ok_swok HG).1 _ _ _ He Hρ (nth_error_forallb Hb Hcs).
- apply: (eval_ok_swok HG).1 _ _ _ He _ (nth_error_forallb Hb Hbs).
  by move: Ha => /= Ha; rw forallb_rev_app Hρ Ha.
Qed.

End Swok.

(** ** Branches that make progress *)

Definition switch_safe (G : ctable) (sl : nat -> Prop) (ρ : env) (brs : lam_branches) (a : value)
    : Prop :=
  match a with
  | Vint n => exists b, nth_error (constant_branches brs) (int_tag n) = Some b /\ ~ wrong G sl ρ b
  | Vblock tag vs =>
      0 < tag /\ exists ids b, nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) /\
        #|ids| = #|vs| /\ ~ wrong G sl (List.rev vs ++ ρ) b
  | _ => False
  end.

(** ** Typed values, closures and matches *)

Section Ready.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.
Local Abbreviation swok := (swok (ccode Σ)).
Local Abbreviation fixok := (fixok (ccode Σ)).

(** The function slots [sl] ([Sim.vr_slot]: the functions of the copies
    of blocks of fixpoints that [Vm.reduce_fix] makes, which the comparison
    passes as fresh variables) are variables of [Ξ] whose type is a
    product ([Progress.prod_decl]): a match never inspects one, nor does a
    fixpoint as its recursive argument ([Progress.not_wrong_ren_sl]). *)
Definition slots_ok (sl : nat -> Prop) (Ξ : context) : Prop :=
  forall m, sl m -> m < #|Ξ| /\ prod_decl Σ Ξ (#|Ξ| - S m).

(** [v] denotes at depth [K] a term well typed in a context of length [K]. *)
Definition typed_at (sl : nat -> Prop) (K : nat) (v : value) : Prop :=
  exists Ξ t, #|Ξ| = K /\ den Σ K v t /\ welltyped_x Σ Ξ t /\ slots_ok sl Ξ.

Lemma cur_inst_slot_den K ρv σ ι : Forall2 (den Σ K) ρv σ -> cur_inst (ρv ++ inst_slot ι) = ι.
Proof.
move=> /Forall2_den_reindex H; have := cur_inst_slot _ _ _ ι H.
by rw -(cur_inst_ren (fun l => K - S l) (ρv ++ _)) map_app; case: ι.
Qed.

(** The closure [Vclos ρ n b] applied to [n] fresh variables runs code for
    a term well typed in a context of length [K + n]. The environment is
    [ρv], followed by the current instance [ι] if any ([inst_slot]); in an
    instance the term is instantiated by [ι] and closed by [σ]
    ([Denote.den_clos_inst]). *)
Definition clos_typed (sl : nat -> Prop) (K : nat) (ρ : env) (n : nat) (b : lambda) : Prop :=
  0 < n /\ forallb (ok K) ρ /\ forallb fixok ρ /\ forallb swok ρ /\ closedL (n + #|ρ|) b /\
  consts_ok (ccode Σ) b /\
  exists Ξ ρv ι σ t, ρ = ρv ++ inst_slot ι /\ #|Ξ| = K + n /\
    denv Σ (K + n) ι (List.rev (fresh K n) ++ ρv) σ /\
    otr Σ t b /\ (ι = None \/ closedn #|σ| t) /\
    welltyped_x Σ Ξ (subst σ 0 (inst_term ι t)) /\ slots_ok sl (skipn n Ξ).

(** [ρ], [pt], [brs] are the environment, the return-type code and the
    branches of a well-typed match ([Denote.da_switch], [Denote.da_switch_inst]
    in an instance [ι], as in [clos_typed]). *)
Definition sw_typed (sl : nat -> Prop) (K : nat) (ci : case_info) (ρ : env) (pt : lambda)
    (brs : lam_branches) : Prop :=
  forallb (ok K) ρ /\ forallb fixok ρ /\ forallb swok ρ /\ closedL #|ρ| pt /\
  closed_brs #|ρ| brs /\ consts_ok (ccode Σ) pt /\ consts_brs (ccode Σ) brs /\
  exists Ξ ρv ι σ p tbrs mib oib lt ns lbs cs bs c,
    ρ = ρv ++ inst_slot ι /\ #|Ξ| = K /\ denv Σ K ι ρv σ /\
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) /\ ci_npar ci = ind_npars mib /\
    is_assumption_context (pcontext p) /\ otr Σ (preturn p) lt /\ #|ns| = #|pcontext p| /\
    Forall2 (fun br lb => otr Σ (bbody br) lb) tbrs lbs /\
    lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs) /\
    pt = mkLlam ns lt /\ brs = mk_lam_branches cs bs /\
    (ι = None \/ test_predicate_k (fun _ => true) closedn #|σ| p && test_branches_k p closedn #|σ| tbrs) /\
    welltyped_x Σ Ξ
      (tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) c
         (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))) /\
    slots_ok sl Ξ.

(** A block of fixpoints, possibly applied to [args] (fewer than its
    recursive argument needs, [swok]), that denotes a well-typed term: the
    comparison runs its types and its bodies ([Vm.reduce_fix]), and
    applies it to a fresh variable (eta, [Vm.apply_whd]). *)
Definition fix_typed (sl : nat -> Prop) (K : nat) (ρ : env) (defs : list lfixdef) (i : nat)
    (args : list value) : Prop :=
  typed_at sl K (Vfix ρ defs i args) /\ ok K (Vfix ρ defs i args) /\ swok (Vfix ρ defs i args).

(** A block of cofixpoints, possibly applied to [args], that denotes a
    well-typed term: as for a block of fixpoints, the comparison runs its
    types and its bodies. *)
Definition cofix_typed (sl : nat -> Prop) (K : nat) (ρ : env) (defs : list (lambda * lambda))
    (i : nat) (args : list value) : Prop :=
  typed_at sl K (Vcofix ρ defs i args) /\ ok K (Vcofix ρ defs i args) /\
  swok (Vcofix ρ defs i args).

(** Every closure in the value is [clos_typed], every stuck match is
    [sw_typed] and stuck on an accumulator, every fixpoint is
    [fix_typed], every cofixpoint is [cofix_typed]. Only closures, matches,
    fixpoints and cofixpoints are re-entered (also inside the elements of
    an array), so
    this is all the comparison needs; unlike [typed_at] it survives the
    application of an accumulator to a fresh variable (eta), whose type
    need not be a product on one side alone. *)
Inductive vready (sl : nat -> Prop) (K : nat) : value -> Prop :=
| rd_clos ρ n b : clos_typed sl K ρ n b -> vready sl K (Vclos ρ n b)
| rd_int tag : vready sl K (Vint tag)
| rd_block tag vs : (forall v, In v vs -> vready sl K v) -> vready sl K (Vblock tag vs)
| rd_accu a args :
    aready sl K a -> (forall v, In v args -> vready sl K v) -> vready sl K (Vaccu a args)
| rd_fix ρ defs i args :
    fix_typed sl K ρ defs i args -> (forall v, In v args -> vready sl K v) ->
    vready sl K (Vfix ρ defs i args)
| rd_cofix ρ defs i args :
    cofix_typed sl K ρ defs i args -> (forall v, In v args -> vready sl K v) ->
    vready sl K (Vcofix ρ defs i args)
| rd_uinst u : vready sl K (Vuinst u)
| rd_arr es d :
    (forall v, In v es -> vready sl K v) -> vready sl K d -> vready sl K (Varr es d)
with aready (sl : nat -> Prop) (K : nat) : atom -> Prop :=
| ard_rel n : aready sl K (Arel n)
| ard_sort s : aready sl K (Asort s)
| ard_ind ind : aready sl K (Aind ind)
| ard_switch a args ci ρ pt brs :
    vready sl K (Vaccu a args) -> ~ slot sl (Vaccu a args) -> sw_typed sl K ci ρ pt brs ->
    aready sl K (Aswitch (Vaccu a args) ci ρ pt brs)
| ard_fix a args0 ρ defs i args :
    vready sl K (Vaccu a args0) -> ~ slot sl (Vaccu a args0) -> fix_typed sl K ρ defs i args ->
    (forall v, In v args -> vready sl K v) ->
    aready sl K (Afix (Vaccu a args0) ρ defs i args)
| ard_proj a args n :
    vready sl K (Vaccu a args) -> ~ slot sl (Vaccu a args) ->
    aready sl K (Aproj n (Vaccu a args))
| ard_const kn : aready sl K (Aconst kn).

End Ready.

End PrimTable.
