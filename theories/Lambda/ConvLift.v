(** * L1: lifting, renaming and scoping facts used by the conversion test

    Support for [Conv.v] (the port of [vconv.ml]). The conversion test
    goes under binders by applying closures to fresh free variables, as
    the VM does ([Vm.decompose_vfun2], [Vm.branch_of_switch]). A fresh
    variable is the accumulator of a de Bruijn {e level}
    ([Vmvalues.val_of_rel k]), so values built before going under a binder
    keep their meaning; on the PCUIC side the terms they denote must be
    lifted. This file provides:
    - (from [LiftL.v], re-exported) [liftL], [closedL]: lifting and
      scoping of lambda code; [lot_lift]: the translation commutes with
      lifting;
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
    - determinism of evaluation ([eval_det], [apply_det], [force_det]).
    Evaluation reads a table [G] of compiled bodies of constants (Eval.v):
    the facts on evaluation hold for any [G] ([codeok] of the results
    needs closed bodies, [ctable_closed]; [ccode_closed] for [ccode Σ]),
    those that relate it to typing for [ccode Σ] ([WtAr], [ccode_sound]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction PCUICLiftSubst
  PCUICReduction PCUICTyping PCUICSigmaCalculus PCUICOnFreeVars PCUICClosed PCUICClosedTyp.
From VMC.Lambda Require Export LiftL.
From VMC.Lambda Require Import Syntax Translate Eval Otr Ctable Denote Optimize OtrInst OptimizeCorrect.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.
From MetaRocq.PCUIC Require Import PCUICPosition.
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require Import ArrOps PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.

(** ** The current instance at the end of an environment *)

Definition inst_slot (ι : option (list Level.t)) : env := if ι is Some u then [Vuinst u] else [].

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Renaming the free-variable atoms of a value *)

Fixpoint ren_val (f : nat -> nat) (v : value) : value :=
  match v with
  | Vclos ρ n b => Vclos (map (ren_val f) ρ) n b
  | Vint tag => Vint tag
  | Vblock tag vs => Vblock tag (map (ren_val f) vs)
  | Vaccu a vs => Vaccu (ren_atom f a) (map (ren_val f) vs)
  | Vfix ρ defs i args => Vfix (map (ren_val f) ρ) defs i (map (ren_val f) args)
  | Vcofix ρ defs i args => Vcofix (map (ren_val f) ρ) defs i (map (ren_val f) args)
  | Vuinst u => Vuinst u
  | Varr es d => Varr (map (ren_val f) es) (ren_val f d)
  end
with ren_atom (f : nat -> nat) (a : atom) : atom :=
  match a with
  | Arel n => Arel (f n)
  | Aswitch acc ci ρ pt brs => Aswitch (ren_val f acc) ci (map (ren_val f) ρ) pt brs
  | Asort s => Asort s
  | Aind ind => Aind ind
  | Afix acc ρ defs i args =>
    Afix (ren_val f acc) (map (ren_val f) ρ) defs i (map (ren_val f) args)
  | Aproj n acc => Aproj n (ren_val f acc)
  | Aconst kn => Aconst kn
  end.

(** Induction on values, with the nested lists. *)
Section ValueInd.
Variables (P : value -> Prop) (Q : atom -> Prop).
Hypotheses
  (Hclos : forall ρ n b, Forall P ρ -> P (Vclos ρ n b))
  (Hint : forall tag, P (Vint tag))
  (Hblock : forall tag vs, Forall P vs -> P (Vblock tag vs))
  (Haccu : forall a vs, Q a -> Forall P vs -> P (Vaccu a vs))
  (Hfix : forall ρ defs i args, Forall P ρ -> Forall P args -> P (Vfix ρ defs i args))
  (Hcofix : forall ρ defs i args, Forall P ρ -> Forall P args -> P (Vcofix ρ defs i args))
  (Huinst : forall u, P (Vuinst u))
  (Harr : forall es d, Forall P es -> P d -> P (Varr es d))
  (Hrel : forall n, Q (Arel n))
  (Hswitch : forall acc ci ρ pt brs, P acc -> Forall P ρ -> Q (Aswitch acc ci ρ pt brs))
  (Hsort : forall s, Q (Asort s))
  (Hind : forall ind, Q (Aind ind))
  (Hafix : forall acc ρ defs i args, P acc -> Forall P ρ -> Forall P args ->
     Q (Afix acc ρ defs i args))
  (Haproj : forall n acc, P acc -> Q (Aproj n acc))
  (Haconst : forall kn, Q (Aconst kn)).

Fixpoint value_ind' (v : value) : P v :=
  let fix lst (l : list value) : Forall P l :=
    match l with [] => Forall_nil _ | v :: l => Forall_cons _ (value_ind' v) (lst l) end in
  match v with
  | Vclos ρ n b => Hclos ρ n b (lst ρ)
  | Vint tag => Hint tag
  | Vblock tag vs => Hblock tag vs (lst vs)
  | Vaccu a vs => Haccu a vs (atom_ind' a) (lst vs)
  | Vfix ρ defs i args => Hfix ρ defs i args (lst ρ) (lst args)
  | Vcofix ρ defs i args => Hcofix ρ defs i args (lst ρ) (lst args)
  | Vuinst u => Huinst u
  | Varr es d => Harr es d (lst es) (value_ind' d)
  end
with atom_ind' (a : atom) : Q a :=
  let fix lst (l : list value) : Forall P l :=
    match l with [] => Forall_nil _ | v :: l => Forall_cons _ (value_ind' v) (lst l) end in
  match a with
  | Arel n => Hrel n
  | Aswitch acc ci ρ pt brs => Hswitch acc ci ρ pt brs (value_ind' acc) (lst ρ)
  | Asort s => Hsort s
  | Aind ind => Hind ind
  | Afix acc ρ defs i args => Hafix acc ρ defs i args (value_ind' acc) (lst ρ) (lst args)
  | Aproj n acc => Haproj n acc (value_ind' acc)
  | Aconst kn => Haconst kn
  end.

Lemma value_atom_ind : (forall v, P v) /\ (forall a, Q a).
Proof. exact: (conj value_ind' atom_ind'). Qed.
End ValueInd.


Lemma ren_prim_res f r : ren_val f (value_of_prim_res r) = value_of_prim_res r.
Proof. by case: r => [i|[]|[]|[]|[]]. Qed.

Lemma is_imm_ren f v : is_imm (ren_val f v) = is_imm v.
Proof. by case: v. Qed.

Lemma existsb_closure_ren f l :
  existsb is_closure_val (map (ren_val f) l) = existsb is_closure_val l.
Proof. by elim: l => //= v l ->; case: v. Qed.

(** A property of values that holds of integers and of an array exactly
    when it holds of its elements and default holds of the result of an
    operation on arrays whose arguments have it. *)
Lemma arr_eval_pres (P : value -> bool) op vs r :
  (forall es d, P (Varr es d) = forallb P es && P d) -> (forall i, P (Vint i)) ->
  forallb P vs -> arr_eval val_int val_arr op vs = Some r -> P (value_of_arr_res r).
Proof using.
move=> Harr Hint; case: op; case: vs => [|v1 [|v2 [|v3 [|v4 vs]]]] //=; case: v1 => //=.
- move=> i /and3P [_ H _] [<-]; rw /= Harr /arr_make; apply/andP; split => //.
  by elim: (trunc_size _) => //= n ->; rw H.
- move=> es d; rw Harr => /and3P [/andP [Hes Hd] _ _]; case: v2 => //= i [<-] /=.
  by rw /arr_get; elim: es Hes (int_nat i) => [|e es IH] /= Hes [|n] //;
    move: Hes => /andP [He Hes]; [|apply: IH].
- by move=> es d; rw Harr => /andP [/andP [_ Hd] _] [<-].
- move=> es d; rw Harr => /and4P [/andP [Hes Hd] _ Hv3 _]; case: v2 => //= i [<-] /=.
  rw Harr Hd andbT /arr_set.
  elim: es Hes (int_nat i) => [|e es IH] /= Hes [|n] //=; move: Hes => /andP [He Hes] /=;
    rw ?Hv3 ?He ?Hes //=.
  exact: IH.
- by move=> es d; rw Harr => /andP [/andP [Hes Hd] _] [<-] /=; rw Harr Hes Hd.
- by move=> es d _ [<-]; exact: Hint.
Qed.

Lemma arr_eval_ren f op vs r :
  arr_eval val_int val_arr op vs = Some r ->
  exists r', arr_eval val_int val_arr op (map (ren_val f) vs) = Some r' /\
    value_of_arr_res r' = ren_val f (value_of_arr_res r).
Proof using.
case: op; case: vs => [|v1 [|v2 [|v3 [|v4 vs]]]] //=; case: v1 => //=.
- by move=> i [<-]; eexists; split; first reflexivity; rw /= /arr_make map_repeat.
- move=> es d; case: v2 => //= i [<-]; eexists; split; first reflexivity.
  by rw /= /arr_get map_nth.
- by move=> es d [<-]; eexists; split; first reflexivity.
- move=> es d; case: v2 => //= i [<-]; eexists; split; first reflexivity.
  rw /= /arr_set; congr Varr; elim: es (int_nat i) => [|e es IH] [|n] //=; by rw IH.
- by move=> es d [<-]; eexists; split; first reflexivity.
- by move=> es d [<-]; eexists; split; first reflexivity; rw /= /arr_length length_map.
Qed.

Lemma ren_sconst f c : ren_val f (value_of_sconst c) = value_of_sconst c.
Proof.
elim/sconst_ind_all: c => //= tag args IH; f_equal.
by rw map_map; apply: map_ext_Forall.
Qed.

Lemma map_ren_fix_env f ρ defs :
  map (ren_val f) (fix_env ρ defs) = fix_env (map (ren_val f) ρ) defs.
Proof.
rw /fix_env map_app; f_equal.
by elim: #|defs| => //= m ->.
Qed.

Lemma map_ren_cofix_env f ρ defs :
  map (ren_val f) (cofix_env ρ defs) = cofix_env (map (ren_val f) ρ) defs.
Proof.
rw /cofix_env map_app; f_equal.
by elim: #|defs| => //= m ->.
Qed.

Lemma is_cofix_ren f v : is_cofix (ren_val f v) = is_cofix v.
Proof. by case: v. Qed.

Lemma is_ctor_value_ren g v : is_ctor_value (ren_val g v) = is_ctor_value v.
Proof. by case: v. Qed.

Lemma cur_inst_ren g ρ : cur_inst (map (ren_val g) ρ) = cur_inst ρ.
Proof.
elim: ρ => [|v [|w ρ] IH] //; first by case: v.
have -> : map (ren_val g) (v :: w :: ρ) = ren_val g v :: map (ren_val g) (w :: ρ) by [].
by rw !cur_inst_cons2 -IH.
Qed.

Lemma ren_val_id_all :
  (forall v, ren_val id v = v) /\ (forall a, ren_atom id a = a).
Proof.
have Hl (l : list value) : Forall (fun v => ren_val id v = v) l -> map (ren_val id) l = l.
  by move=> H; rw -[RHS]map_id; apply: map_ext_Forall.
apply: value_atom_ind => //=.
- by move=> ρ n b /Hl ->.
- by move=> tag vs /Hl ->.
- by move=> a vs -> /Hl ->.
- by move=> ρ defs i args /Hl -> /Hl ->.
- by move=> ρ defs i args /Hl -> /Hl ->.
- by move=> es d /Hl -> ->.
- by move=> acc ci ρ pt brs -> /Hl ->.
- by move=> acc ρ defs i args -> /Hl -> /Hl ->.
- by move=> n acc ->.
Qed.

Lemma map_ren_val_id ρ : map (ren_val id) ρ = ρ.
Proof. by rw -[RHS]map_id; apply: map_ext => v; apply: ren_val_id_all.1. Qed.

(** Evaluation in a table [G] of compiled bodies of constants. *)
Section EvalG.
Context (G : ctable).
#[local] Abbreviation eval := (eval G).
#[local] Abbreviation eval_args := (eval_args G).
#[local] Abbreviation apply := (apply G).
#[local] Abbreviation force := (force G).

Lemma eval_ren_all f :
  (forall ρ l v, eval ρ l v -> eval (map (ren_val f) ρ) l (ren_val f v)) /\
  (forall ρ ls vs, eval_args ρ ls vs -> eval_args (map (ren_val f) ρ) ls (map (ren_val f) vs)) /\
  (forall g vs v, apply g vs v -> apply (ren_val f g) (map (ren_val f) vs) (ren_val f v)) /\
  (forall v w, force v w -> force (ren_val f v) (ren_val f w)).
Proof.
apply: eval_apply_mut => /=.
- move=> ρ n v E; constructor; by rw nth_error_map E.
- move=> ρ ids b; exact: eval_lam.
- move=> *; econstructor; eauto.
- move=> *; econstructor.
- move=> *; econstructor; eauto.
- move=> *; econstructor; eauto.
- move=> ρ ci pt sc brs tag vs ids b v _ IHsc Htag Hnth _ IHb.
  apply: eval_case_block IHsc Htag Hnth _; by rw -map_rev_app.
- move=> ρ ci pt sc brs a args _ IHsc; exact: eval_case_accu IHsc.
- by move=> ρ s Hs; constructor; rw cur_inst_ren.
- by move=> ρ s ι Hi Hs; apply: eval_sort_inst Hs; rw cur_inst_ren.
- move=> *; econstructor.
- by move=> ρ ind u u' Hne Hu; apply: eval_inductive_inst Hne _; rw cur_inst_ren.
- move=> *; econstructor; eauto.
- move=> *; econstructor; eauto.
- by move=> ρ c; rw ren_sconst; constructor.
- by move=> *; apply: eval_fix.
- move=> ρ p c tag vs v _ IH Hn; apply: eval_proj IH _; by rw nth_error_map Hn.
- move=> ρ p c a args _ IH; exact: eval_proj_accu IH.
- by move=> *; apply: eval_cofix.
- move=> ρ ci pt sc brs ρc defs i args tag b v _ IHsc _ IHf Hnth _ IHb.
  exact: eval_case_cofix_int IHsc IHf Hnth IHb.
- move=> ρ ci pt sc brs ρc defs i args tag vs ids b v _ IHsc _ IHf Htag Hnth _ IHb.
  apply: eval_case_cofix_block IHsc IHf Htag Hnth _; by rw -map_rev_app.
- move=> ρ ci pt sc brs ρc defs i args a aargs _ IHsc _ IHf.
  exact: eval_case_cofix_accu IHsc IHf.
- move=> ρ p c ρc defs i args tag vs v _ IH _ IHf Hn.
  apply: eval_proj_cofix IH IHf _; by rw nth_error_map Hn.
- move=> ρ p c ρc defs i args a aargs _ IH _ IHf; exact: eval_proj_cofix_accu IH IHf.
- move=> ρ kn mask b v Hg _ IH; exact: eval_const Hg IH.
- move=> ρ kn Hg; exact: eval_const_accu Hg.
- move=> ρ kn u mask b vf u' v Hne Hg _ IHvf Hu _ IHapp.
  by apply: eval_const_inst Hne Hg IHvf _ IHapp; rw cur_inst_ren.
- by move=> ρ kn u u' Hne Hg Hu; apply: eval_const_accu_inst Hne Hg _; rw cur_inst_ren.
- by move=> *; constructor.
- move=> ρ kn op args xs r _ IH Hr.
  rw ren_prim_res; apply: eval_prim _ Hr.
  by move: IH; rw map_map.
- move=> ρ kn op args vs _ IH Hi Hg; apply: eval_prim_accu IH _ Hg.
  have E : forall l, forallb is_imm (map (ren_val f) l) = forallb is_imm l.
    by elim => //= v l ->; rw is_imm_ren.
  by rw E.
- move=> *; econstructor; eauto.
- move=> ρ kn u op p args vs r _ IH Hc Hr.
  have [r' [Hr' <-]] := arr_eval_ren f op vs r Hr.
  by apply: eval_camlprim IH _ Hr'; rw firstn_map existsb_closure_ren.
- move=> ρ kn u u' op p args vp vs _ IHp _ IH Hc Hne Hg Hu.
  apply: eval_camlprim_accu IHp IH _ Hne Hg _; first by rw firstn_map existsb_closure_ren.
  by rw cur_inst_ren.
- move=> *; econstructor.
- move=> *; econstructor; eauto.
- move=> ρ n b vs v Hne Hlen _ IH; apply: apply_exact.
  + by case: vs Hne {Hlen IH}.
  + by rw length_map.
  + by rw -map_rev_app.
- move=> ρ n b vs Hne Hlt; rw map_rev_app.
  have := apply_partial (map (ren_val f) ρ) n b (map (ren_val f) vs); rw length_map; apply => //.
  by case: vs Hne {Hlt}.
- move=> ρ n b vs1 vs2 v1 v Hne1 Hlen Hne2 _ IH1 _ IH2; rw map_app.
  apply: (apply_over _ _ _ _ _ (ren_val f v1)).
  + by case: vs1 Hne1 {Hlen IH1}.
  + by rw length_map.
  + by case: vs2 Hne2 {IH2}.
  + by rw -map_rev_app.
  + exact: IH2.
- move=> a args vs Hne; rw map_app; apply: apply_accu; by case: vs Hne.
- move=> ρ defs i args vs d Hne Hd Hle; rw map_app; apply: apply_fix_partial Hd _.
  + by case: vs Hne {Hle}.
  + by rw -map_app length_map.
- move=> ρ defs i args vs d a aargs Hne Hd Hnth.
  rw -firstn_map -skipn_map map_app.
  apply: (apply_fix_accu _ _ _ _ _ d) Hd _; first by case: (vs) Hne.
  by rw -map_app nth_error_map Hnth.
- move=> ρ defs i args vs d ids b vr v Hne Hd Hb Hnth Hc Hlen _ IH.
  apply: (apply_fix_exact _ _ _ _ _ d ids b (ren_val f vr)) Hd Hb _ _ _ _.
  + by case: (vs) Hne.
  + by rw -map_app nth_error_map Hnth.
  + by case: vr Hc {Hnth}.
  + by rw -map_app length_map.
  + by rw -map_app -map_ren_fix_env -map_rev_app.
- move=> ρ defs i args vs d ids b vr Hne Hd Hb Hnth Hc Hlt.
  rw map_rev_app map_ren_fix_env.
  have := apply_fix_grab (map (ren_val f) ρ) defs i (map (ren_val f) args) (map (ren_val f) vs)
    d ids b (ren_val f vr); rw -!map_app length_map; apply => //.
  + by case: (vs) Hne.
  + by rw nth_error_map Hnth.
  + by case: vr Hc {Hnth}.
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v Hne Hd Hb Hnth Hc E Hlen Hne2 _ IH1 _ IH2.
  apply: (apply_fix_over _ _ _ _ _ (map (ren_val f) vs1) (map (ren_val f) vs2) d ids b
            (ren_val f vr) (ren_val f v1)) Hd Hb _ _ _ _ _ _ IH2.
  + by case: (vs) Hne.
  + by rw -map_app nth_error_map Hnth.
  + by case: vr Hc {Hnth}.
  + by rw -!map_app E.
  + by rw length_map.
  + by case: (vs2) Hne2.
  + by rw -map_ren_fix_env -map_rev_app.
- move=> ρ defs i args vs ty bd ids b Hne Hd Hb Hl; rw map_app.
  apply: (apply_cofix _ _ _ _ _ ty bd ids b) Hd Hb _; first by case: vs Hne {Hl}.
  by rw -map_app length_map.
- by move=> v Hv; apply: force_done; rw is_cofix_ren.
- move=> ρ defs i args ty bd ids b v w Hd Hb Hlen _ IH _ IHf.
  apply: (force_cofix _ _ _ _ ty bd ids b (ren_val f v)) Hd Hb _ _ IHf.
  + by rw length_map.
  + by rw -map_ren_cofix_env -map_rev_app.
Qed.

Lemma eval_ren f ρ l v :
  eval ρ l v -> eval (map (ren_val f) ρ) l (ren_val f v).
Proof. exact: (eval_ren_all f).1. Qed.

Lemma apply_ren f g vs v :
  apply g vs v -> apply (ren_val f g) (map (ren_val f) vs) (ren_val f v).
Proof. exact: (eval_ren_all f).2.2.1. Qed.

Lemma force_ren f v w : force v w -> force (ren_val f v) (ren_val f w).
Proof. exact: (eval_ren_all f).2.2.2. Qed.

(** ** Scoping of the code inside values *)

Fixpoint codeok (v : value) : bool :=
  match v with
  | Vclos ρ n b => forallb codeok ρ && closedL (n + #|ρ|) b
  | Vint _ => true
  | Vblock _ vs => forallb codeok vs
  | Vaccu a vs => atom_codeok a && forallb codeok vs
  | Vfix ρ defs _ args => forallb codeok ρ && closed_defs #|ρ| defs && forallb codeok args
  | Vcofix ρ defs _ args =>
    forallb codeok ρ && closed_cofix_defs #|ρ| defs && forallb codeok args
  | Vuinst _ => true
  | Varr es d => forallb codeok es && codeok d
  end
with atom_codeok (a : atom) : bool :=
  match a with
  | Aswitch acc _ ρ pt brs =>
    codeok acc && forallb codeok ρ && closedL #|ρ| pt && closed_brs #|ρ| brs
  | Afix acc ρ defs _ args =>
    codeok acc && forallb codeok ρ && closed_defs #|ρ| defs && forallb codeok args
  | Aproj _ acc => codeok acc
  | Arel _ | Asort _ | Aind _ | Aconst _ => true
  end.

Lemma codeok_ren_all f :
  (forall v, codeok (ren_val f v) = codeok v) /\
  (forall a, atom_codeok (ren_atom f a) = atom_codeok a).
Proof.
apply: value_atom_ind => //=.
- by move=> ρ n b H; rw forallb_map_eq // length_map.
- by move=> tag vs H; rw forallb_map_eq.
- by move=> a vs -> H; rw forallb_map_eq.
- by move=> ρ defs i args H1 H2; rw !forallb_map_eq // length_map.
- by move=> ρ defs i args H1 H2; rw !forallb_map_eq // length_map.
- by move=> es d H ->; rw forallb_map_eq.
- by move=> acc ci ρ pt brs -> H; rw forallb_map_eq // length_map.
- by move=> acc ρ defs i args -> H1 H2; rw !forallb_map_eq // length_map.
Qed.

Lemma codeok_ren f v : codeok (ren_val f v) = codeok v.
Proof. exact: (codeok_ren_all f).1. Qed.

(** Evaluation does not preserve [codeok] in general: a match on a block
    with fewer fields than its branch binds runs the branch in an
    environment shorter than the scope of its code, e.g.
    [Lcase ci pt (Lmakeblock 1 [Lint 0]) {| nonconstant_branches :=
    [([x; y], Llam [z] (Lrel 2))] |}] evaluates (in the empty environment)
    to [Vclos [Vint (tag_int 0)] 1 (Lrel 2)], whose code is not scoped. This never
    happens on well-typed terms (the block of a constructor has as many
    fields as its branch binds). [eval_ar] is [eval] where the match on a
    block also checks that the numbers agree ([#|vs| = #|ids|]); it is a
    sub-relation of [eval] ([eval_ar_eval]) and preserves [codeok]. Its
    rules for fixpoints and cofixpoints are those of [eval] (with the same
    check for a match on a forced cofixpoint). *)
Inductive eval_ar : env -> lambda -> value -> Prop :=
| ear_rel ρ n v :
    nth_error ρ n = Some v ->
    eval_ar ρ (Lrel n) v
| ear_lam ρ ids b :
    eval_ar ρ (Llam ids b) (Vclos ρ #|ids| b)
| ear_app ρ f args vf vs v :
    eval_args_ar ρ args vs ->
    eval_ar ρ f vf ->
    apply_ar vf vs v ->
    eval_ar ρ (Lapp f args) v
| ear_int ρ tag :
    eval_ar ρ (Lint tag) (Vint (tag_int tag))
| ear_makeblock ρ tag args vs :
    eval_args_ar ρ args vs ->
    eval_ar ρ (Lmakeblock tag args) (Vblock tag vs)
| ear_case_int ρ ci pt sc brs n b v :
    eval_ar ρ sc (Vint n) ->
    nth_error (constant_branches brs) (int_tag n) = Some b ->
    eval_ar ρ b v ->
    eval_ar ρ (Lcase ci pt sc brs) v
| ear_case_block ρ ci pt sc brs tag vs ids b v :
    eval_ar ρ sc (Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|vs| = #|ids| ->
    eval_ar (List.rev vs ++ ρ) b v ->
    eval_ar ρ (Lcase ci pt sc brs) v
| ear_case_accu ρ ci pt sc brs a args :
    eval_ar ρ sc (Vaccu a args) ->
    eval_ar ρ (Lcase ci pt sc brs) (Vaccu (Aswitch (Vaccu a args) ci ρ pt brs) [])
| ear_sort ρ s :
    is_closed_sort (cur_inst ρ) s ->
    eval_ar ρ (Lsort s) (Vaccu (Asort s) [])
| ear_sort_inst ρ s ι :
    cur_inst ρ = Some ι -> closedu_sort 0 s = false ->
    eval_ar ρ (Lsort s) (Vaccu (Asort s) [Vuinst ι])
| ear_inductive ρ ind :
    eval_ar ρ (Lind ind []) (Vaccu (Aind ind) [])
| ear_inductive_inst ρ ind u u' :
    u <> [] -> inst_eval (cur_inst ρ) u = Some u' ->
    eval_ar ρ (Lind ind u) (Vaccu (Aind ind) [Vuinst u'])
| ear_prod ρ dom codom vd vc :
    eval_ar ρ dom vd -> eval_ar ρ codom vc ->
    eval_ar ρ (Lprod dom codom) (Vblock 0 [vd; vc])
| ear_let ρ na d b vd v :
    eval_ar ρ d vd -> eval_ar (vd :: ρ) b v ->
    eval_ar ρ (Llet na d b) v
| ear_val ρ c :
    eval_ar ρ (Lval c) (value_of_sconst c)
| ear_fix ρ init defs :
    eval_ar ρ (Lfix init defs) (Vfix ρ defs init [])
| ear_proj ρ p c tag vs v :
    eval_ar ρ c (Vblock tag vs) -> nth_error vs (proj_arg p) = Some v ->
    eval_ar ρ (Lproj p c) v
| ear_proj_accu ρ p c a args :
    eval_ar ρ c (Vaccu a args) ->
    eval_ar ρ (Lproj p c) (Vaccu (Aproj (proj_arg p) (Vaccu a args)) [])
| ear_cofix ρ init defs :
    eval_ar ρ (Lcofix init defs) (Vcofix ρ defs init [])
| ear_case_cofix_int ρ ci pt sc brs ρc defs i args n b v :
    eval_ar ρ sc (Vcofix ρc defs i args) ->
    force_ar (Vcofix ρc defs i args) (Vint n) ->
    nth_error (constant_branches brs) (int_tag n) = Some b ->
    eval_ar ρ b v ->
    eval_ar ρ (Lcase ci pt sc brs) v
| ear_case_cofix_block ρ ci pt sc brs ρc defs i args tag vs ids b v :
    eval_ar ρ sc (Vcofix ρc defs i args) ->
    force_ar (Vcofix ρc defs i args) (Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|vs| = #|ids| ->
    eval_ar (List.rev vs ++ ρ) b v ->
    eval_ar ρ (Lcase ci pt sc brs) v
| ear_case_cofix_accu ρ ci pt sc brs ρc defs i args a aargs :
    eval_ar ρ sc (Vcofix ρc defs i args) ->
    force_ar (Vcofix ρc defs i args) (Vaccu a aargs) ->
    eval_ar ρ (Lcase ci pt sc brs) (Vaccu (Aswitch (Vaccu a aargs) ci ρ pt brs) [])
| ear_proj_cofix ρ p c ρc defs i args tag vs v :
    eval_ar ρ c (Vcofix ρc defs i args) ->
    force_ar (Vcofix ρc defs i args) (Vblock tag vs) ->
    nth_error vs (proj_arg p) = Some v ->
    eval_ar ρ (Lproj p c) v
| ear_proj_cofix_accu ρ p c ρc defs i args a aargs :
    eval_ar ρ c (Vcofix ρc defs i args) ->
    force_ar (Vcofix ρc defs i args) (Vaccu a aargs) ->
    eval_ar ρ (Lproj p c) (Vaccu (Aproj (proj_arg p) (Vaccu a aargs)) [])
| ear_const ρ kn mask b v :
    G kn = Some (BCdefined mask b) -> eval_ar [] b v ->
    eval_ar ρ (Lconst kn []) v
| ear_const_accu ρ kn :
    G kn = Some BCconstant ->
    eval_ar ρ (Lconst kn []) (Vaccu (Aconst kn) [])
| ear_const_inst ρ kn u mask b vf u' v :
    u <> [] -> G kn = Some (BCdefined_poly #|u| mask b) ->
    eval_ar [] (mkLlam [anonR] b) vf ->
    inst_eval (cur_inst ρ) u = Some u' ->
    apply_ar vf [Vuinst u'] v ->
    eval_ar ρ (Lconst kn u) v
| ear_const_accu_inst ρ kn u u' :
    u <> [] -> G kn = Some BCconstant ->
    inst_eval (cur_inst ρ) u = Some u' ->
    eval_ar ρ (Lconst kn u) (Vaccu (Aconst kn) [Vuinst u'])
| ear_uint ρ i :
    eval_ar ρ (Luint i) (Vint i)
| ear_prim ρ kn op args xs r :
    eval_args_ar ρ args (map Vint xs) ->
    PrimOps.prim_op_eval op xs = Some r ->
    eval_ar ρ (Lprim kn op args) (value_of_prim_res r)
| ear_prim_accu ρ kn op args vs :
    eval_args_ar ρ args vs ->
    ~~ forallb is_imm vs ->
    G kn = Some BCconstant ->
    eval_ar ρ (Lprim kn op args) (Vaccu (Aconst kn) vs)
| ear_parray ρ args def vs vd :
    eval_args_ar ρ args vs -> eval_ar ρ def vd ->
    eval_ar ρ (Lparray args def) (Varr vs vd)
| ear_camlprim ρ kn u op p args vs r :
    eval_args_ar ρ args vs ->
    ~~ existsb is_closure_val (firstn (arr_ntested op) vs) ->
    arr_eval val_int val_arr op vs = Some r ->
    eval_ar ρ (Lcamlprim kn u op (p :: args)) (value_of_arr_res r)
| ear_camlprim_accu ρ kn u u' op p args vp vs :
    eval_ar ρ p vp -> eval_args_ar ρ args vs ->
    existsb is_closure_val (firstn (arr_ntested op) vs) ->
    u <> [] -> G kn = Some BCconstant ->
    inst_eval (cur_inst ρ) u = Some u' ->
    eval_ar ρ (Lcamlprim kn u op (p :: args)) (Vaccu (Aconst kn) (Vuinst u' :: vp :: vs))
with eval_args_ar : env -> list lambda -> list value -> Prop :=
| ear_args_nil ρ : eval_args_ar ρ [] []
| ear_args_cons ρ l ls v vs :
    eval_ar ρ l v -> eval_args_ar ρ ls vs -> eval_args_ar ρ (l :: ls) (v :: vs)
with apply_ar : value -> list value -> value -> Prop :=
| aar_exact ρ n b vs v :
    vs <> [] -> #|vs| = n ->
    eval_ar (List.rev vs ++ ρ) b v ->
    apply_ar (Vclos ρ n b) vs v
| aar_partial ρ n b vs :
    vs <> [] -> #|vs| < n ->
    apply_ar (Vclos ρ n b) vs (Vclos (List.rev vs ++ ρ) (n - #|vs|) b)
| aar_over ρ n b vs1 vs2 v1 v :
    vs1 <> [] -> #|vs1| = n -> vs2 <> [] ->
    eval_ar (List.rev vs1 ++ ρ) b v1 ->
    apply_ar v1 vs2 v ->
    apply_ar (Vclos ρ n b) (vs1 ++ vs2) v
| aar_accu a args vs :
    vs <> [] ->
    apply_ar (Vaccu a args) vs (Vaccu a (args ++ vs))
| aar_fix_partial ρ defs i args vs d :
    vs <> [] -> nth_error defs i = Some d ->
    #|args ++ vs| <= lf_rarg d ->
    apply_ar (Vfix ρ defs i args) vs (Vfix ρ defs i (args ++ vs))
| aar_fix_accu ρ defs i args vs d a aargs :
    vs <> [] -> nth_error defs i = Some d ->
    nth_error (args ++ vs) (lf_rarg d) = Some (Vaccu a aargs) ->
    apply_ar (Vfix ρ defs i args) vs
      (Vaccu (Afix (Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
             (skipn (S (lf_rarg d)) (args ++ vs)))
| aar_fix_exact ρ defs i args vs d ids b vr v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
    #|args ++ vs| = #|ids| ->
    eval_ar (List.rev (args ++ vs) ++ fix_env ρ defs) b v ->
    apply_ar (Vfix ρ defs i args) vs v
| aar_fix_grab ρ defs i args vs d ids b vr :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
    #|args ++ vs| < #|ids| ->
    apply_ar (Vfix ρ defs i args) vs
      (Vclos (List.rev (args ++ vs) ++ fix_env ρ defs) (#|ids| - #|args ++ vs|) b)
| aar_fix_over ρ defs i args vs vs1 vs2 d ids b vr v1 v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
    args ++ vs = vs1 ++ vs2 -> #|vs1| = #|ids| -> vs2 <> [] ->
    eval_ar (List.rev vs1 ++ fix_env ρ defs) b v1 ->
    apply_ar v1 vs2 v ->
    apply_ar (Vfix ρ defs i args) vs v
| aar_cofix ρ defs i args vs ty bd ids b :
    vs <> [] ->
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args ++ vs| <= #|ids| ->
    apply_ar (Vcofix ρ defs i args) vs (Vcofix ρ defs i (args ++ vs))
with force_ar : value -> value -> Prop :=
| far_done v :
    is_cofix v = false ->
    force_ar v v
| far_cofix ρ defs i args ty bd ids b v w :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args| = #|ids| ->
    eval_ar (List.rev args ++ cofix_env ρ defs) b v ->
    force_ar v w ->
    force_ar (Vcofix ρ defs i args) w.

Scheme eval_ar_mut := Induction for eval_ar Sort Prop
  with eval_args_ar_mut := Induction for eval_args_ar Sort Prop
  with apply_ar_mut := Induction for apply_ar Sort Prop
  with force_ar_mut := Induction for force_ar Sort Prop.
Combined Scheme eval_ar_apply_mut from eval_ar_mut, eval_args_ar_mut, apply_ar_mut, force_ar_mut.

Lemma eval_ar_eval_all :
  (forall ρ l v, eval_ar ρ l v -> eval ρ l v) /\
  (forall ρ ls vs, eval_args_ar ρ ls vs -> eval_args ρ ls vs) /\
  (forall g vs v, apply_ar g vs v -> apply g vs v) /\
  (forall v w, force_ar v w -> force v w).
Proof.
apply: eval_ar_apply_mut; intros;
  solve [econstructor; eauto | eapply eval_case_int; eauto | eapply eval_case_block; eauto
        | eapply eval_case_accu; eauto | eapply eval_proj; eauto | eapply apply_partial; eauto | eapply apply_over; eauto
        | eapply apply_fix_partial; eauto | eapply apply_fix_accu; eauto
        | eapply apply_fix_exact; eauto | eapply apply_fix_grab; eauto | eapply apply_fix_over; eauto
        | eapply eval_case_cofix_int; eauto | eapply eval_case_cofix_block; eauto
        | eapply eval_case_cofix_accu; eauto | eapply eval_proj_cofix; eauto
        | eapply eval_proj_cofix_accu; eauto | eapply force_cofix; eauto
        | eapply eval_prim; eauto | eapply eval_prim_accu; eauto
        | eapply eval_const_inst; eauto].
Qed.

Lemma eval_ar_eval ρ l v : eval_ar ρ l v -> eval ρ l v.
Proof. exact: eval_ar_eval_all.1. Qed.

Lemma apply_ar_apply g vs v : apply_ar g vs v -> apply g vs v.
Proof. exact: eval_ar_eval_all.2.2.1. Qed.

Lemma force_ar_force v w : force_ar v w -> force v w.
Proof. exact: eval_ar_eval_all.2.2.2. Qed.

Lemma closedL_up k k' l : closedL k l -> k <= k' -> closedL k' l.
Proof.
move=> H Hk; apply: closedL_liftL1; apply: (liftL_closed _ k) => //.
Qed.

Lemma arr_eval_codeok op vs r :
  forallb codeok vs -> arr_eval val_int val_arr op vs = Some r -> codeok (value_of_arr_res r).
Proof using. exact: arr_eval_pres. Qed.

Lemma codeok_sconst c : codeok (value_of_sconst c).
Proof.
elim/sconst_ind_all: c => //= tag args IH.
by rw forallb_map; apply: (Forall_and_forallb _ _ _ _ IH IH) => x H _.
Qed.

(** The code of a function of a block of fixpoints, unfolded, is scoped by
    the environment of the bodies. *)
Lemma closedL_decompose k l ids b :
  closedL k l -> decompose_Llam l = (ids, b) -> closedL (k + #|ids|) b.
Proof. by case: l => //= *; match goal with E : (_, _) = (_, _) |- _ => case: E => <- <- end;
  rw ?Nat.add_0_r. Qed.

Lemma codeok_fix_clos ρ defs i args d ids b :
  codeok (Vfix ρ defs i args) -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  codeok (Vclos (fix_env ρ defs) #|ids| b).
Proof.
move=> /= /andP [/andP [Hρ Hd] _] Hnth Hb.
have [_] := closed_defs_nth _ _ _ _ Hd Hnth; move=> /closedL_decompose /(_ Hb) Hc.
rw /fix_env forallb_app Hρ andbT length_app length_fix_vals; apply/andP; split.
- by apply: forallb_fix_vals => j /=; rw Hρ Hd.
- by move: Hc; rw (_ : #|ρ| + #|defs| + #|ids| = #|ids| + (#|defs| + #|ρ|)) //; lia.
Qed.

Lemma codeok_cofix_clos ρ defs i args ty bd ids b :
  codeok (Vcofix ρ defs i args) -> nth_error defs i = Some (ty, bd) ->
  decompose_Llam bd = (ids, b) ->
  codeok (Vclos (cofix_env ρ defs) #|ids| b).
Proof.
move=> /= /andP [/andP [Hρ Hd] _] Hnth Hb.
have [_] := closed_cofix_defs_nth _ _ _ _ Hd Hnth; move=> /closedL_decompose /(_ Hb) Hc.
rw /cofix_env forallb_app Hρ andbT length_app length_cofix_vals; apply/andP; split.
- by apply: forallb_cofix_vals => j /=; rw Hρ Hd.
- by move: Hc; rw (_ : #|ρ| + #|defs| + #|ids| = #|ids| + (#|defs| + #|ρ|)) //; lia.
Qed.

(** The compiled bodies of the table are closed code. *)
Definition ctable_closed : Prop :=
  (forall kn m b, G kn = Some (BCdefined m b) -> closedL 0 b) /\
  (forall kn nu m b, G kn = Some (BCdefined_poly nu m b) -> closedL 1 b).

Lemma eval_codeok_all :
  ctable_closed ->
  (forall ρ l v, eval_ar ρ l v -> forallb codeok ρ -> closedL #|ρ| l -> codeok v) /\
  (forall ρ ls vs, eval_args_ar ρ ls vs -> forallb codeok ρ ->
     forallb (closedL #|ρ|) ls -> forallb codeok vs) /\
  (forall g vs v, apply_ar g vs v -> codeok g -> forallb codeok vs -> codeok v) /\
  (forall v w, force_ar v w -> codeok v -> codeok w).
Proof.
move=> HG; apply: eval_ar_apply_mut => //=.
- move=> ρ n v E H _; exact: nth_error_forallb E H.
- by move=> ρ ids b -> Hb; rw Nat.add_comm.
- move=> ρ f args vf vs v _ IHa _ IHf _ IHap H /andP [Hf Ha].
  exact: IHap (IHf H Hf) (IHa H Ha).
- move=> ρ ci pt sc brs tag b v _ IHsc Hnth _ IHb H /andP [/andP [/andP [_ Hsc] Hcs] _].
  apply: IHb H _; exact: nth_error_forallb Hnth Hcs.
- move=> ρ ci pt sc brs tag vs ids b v _ IHsc _ Hnth Hlen _ IHb H
    /andP [/andP [/andP [_ Hsc] _] Hbs].
  apply: IHb; first by rw forallb_app forallb_rev (IHsc H Hsc) H.
  have := nth_error_forallb Hnth Hbs => /=.
  by rw length_app List.length_rev Hlen Nat.add_comm.
- move=> ρ ci pt sc brs a args _ IHsc H /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  move: (IHsc H Hsc) => /andP [-> ->]; rw H Hpt /closed_brs Hcs Hbs.
  by [].
- by move=> ρ dom codom vd vc _ IHd _ IHc H /andP [Hd Hc]; rw (IHd H Hd) (IHc H Hc).
- move=> ρ na d b vd v _ IHd _ IHb H /andP [Hd Hb].
  by apply: IHb => //=; rw (IHd H Hd) H.
- by move=> ρ c _ _; apply: codeok_sconst.
- by move=> ρ init defs -> Hc; rw andbT.
- move=> ρ p c tag vs v _ IHc Hn H Hc.
  exact: nth_error_forallb Hn (IHc H Hc).
- by move=> ρ p c a args _ IHc H Hc; rw /= andbT (IHc H Hc).
- by move=> ρ init defs -> Hc; rw andbT.
- move=> ρ ci pt sc brs ρc defs i args tag b v _ IHsc _ IHf Hnth _ IHb H
    /andP [/andP [/andP [_ Hsc] Hcs] _].
  apply: IHb H _; exact: nth_error_forallb Hnth Hcs.
- move=> ρ ci pt sc brs ρc defs i args tag vs ids b v _ IHsc _ IHf _ Hnth Hlen _ IHb H
    /andP [/andP [/andP [_ Hsc] _] Hbs].
  apply: IHb; first by rw forallb_app forallb_rev (IHf (IHsc H Hsc)) H.
  have := nth_error_forallb Hnth Hbs => /=.
  by rw length_app List.length_rev Hlen Nat.add_comm.
- move=> ρ ci pt sc brs ρc defs i args a aargs _ IHsc _ IHf H
    /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs].
  move: (IHf (IHsc H Hsc)) => /andP [-> ->]; rw H Hpt /closed_brs Hcs Hbs.
  by [].
- move=> ρ p c ρc defs i args tag vs v _ IHc _ IHf Hn H Hc.
  exact: nth_error_forallb Hn (IHf (IHc H Hc)).
- by move=> ρ p c ρc defs i args a aargs _ IHc _ IHf H Hc; rw /= andbT (IHf (IHc H Hc)).
- by move=> ρ kn m b v Hg _ IH _ _; apply: IH => //; apply: HG.1 Hg.
- move=> ρ kn u m b vf u' v _ Hg _ IHf _ _ IHa _ _; apply: IHa => //.
  by apply: IHf => //; apply: (closedL_mkLlam 0 [anonR]); apply: HG.2 Hg.
- by move=> ρ kn op args xs [i|[]|[]|[]|[]].
- by move=> ρ args def vs vd _ IHa _ IHd H /andP [Ha Hd]; rw (IHa H Ha) (IHd H Hd).
- move=> ρ kn u op p args vs r _ IHa _ Hr H /andP [_ Ha]; exact: arr_eval_codeok (IHa H Ha) Hr.
- by move=> ρ kn u u' op p args vp vs _ IHp _ IHa _ _ _ _ H /andP [Hp Ha]; rw (IHp H Hp) (IHa H Ha).
- by move=> ρ l ls v vs _ IHl _ IHls H /andP [Hl Hls]; rw (IHl H Hl) (IHls H Hls).
- move=> ρ n b vs v _ Hlen _ IH /andP [H Hb] Hvs; apply: IH.
    by rw forallb_app forallb_rev Hvs H.
  by rw length_app List.length_rev Hlen.
- move=> ρ n b vs _ Hlt /andP [H Hb] Hvs.
  rw forallb_app forallb_rev Hvs H /= length_app List.length_rev.
  by rw (_ : n - #|vs| + (#|vs| + #|ρ|) = n + #|ρ|); first lia.
- move=> ρ n b vs1 vs2 v1 v _ Hlen _ _ IH1 _ IH2 /andP [H Hb]; rw forallb_app => /andP [H1 H2].
  apply: IH2 => //; apply: IH1; first by rw forallb_app forallb_rev H1 H.
  by rw length_app List.length_rev Hlen.
- by move=> a args vs _ /andP [-> H1] H2; rw forallb_app H1 H2.
- by move=> ρ defs i args vs d _ _ _ /andP [-> H1] H2; rw forallb_app H1 H2.
- move=> ρ defs i args vs d a aargs _ _ Hnth /andP [/andP [Hρ Hd] H1] H2.
  have Hall : forallb codeok (args ++ vs) by rw forallb_app H1 H2.
  have /= /andP [-> ->] := nth_error_forallb Hnth Hall.
  by rw /= Hρ Hd forallb_firstn ?forallb_skipn.
- move=> ρ defs i args vs d ids b vr v _ Hnth Hb _ _ Hlen _ IH Hf H2.
  have /andP [Hfe _] := codeok_fix_clos _ _ _ _ _ _ _ Hf Hnth Hb.
  have Hall : forallb codeok (args ++ vs) by move: Hf => /andP [_ H1]; rw forallb_app H1 H2.
  have /andP [_ Hcb] := codeok_fix_clos _ _ _ _ _ _ _ Hf Hnth Hb.
  apply: IH; first by rw forallb_app forallb_rev Hall Hfe.
  by rw length_app List.length_rev Hlen.
- move=> ρ defs i args vs d ids b vr _ Hnth Hb _ _ Hlt Hf H2.
  have /andP [Hfe Hcb] := codeok_fix_clos _ _ _ _ _ _ _ Hf Hnth Hb.
  have Hall : forallb codeok (args ++ vs) by move: Hf => /andP [_ H1]; rw forallb_app H1 H2.
  rw /= forallb_app forallb_rev Hall Hfe /= (length_app (List.rev _)) List.length_rev.
  by rw (_ : #|ids| - #|args ++ vs| + (#|args ++ vs| + #|fix_env ρ defs|) =
             #|ids| + #|fix_env ρ defs|); first lia.
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v _ Hnth Hb _ _ E Hlen _ _ IH1 _ IH2 Hf H2.
  have /andP [Hfe Hcb] := codeok_fix_clos _ _ _ _ _ _ _ Hf Hnth Hb.
  have Hall : forallb codeok (args ++ vs) by move: Hf => /andP [_ H1]; rw forallb_app H1 H2.
  move: Hall; rw E forallb_app => /andP [H1 H2'].
  apply: IH2 => //; apply: IH1; first by rw forallb_app forallb_rev H1 Hfe.
  by rw length_app List.length_rev Hlen.
- by move=> ρ defs i args vs ty bd ids b _ _ _ _ /andP [-> H1] H2; rw forallb_app H1 H2.
- move=> ρ defs i args ty bd ids b v w Hnth Hb Hlen _ IH _ IHf Hf.
  have /andP [Hfe Hcb] := codeok_cofix_clos _ _ _ _ _ _ _ _ Hf Hnth Hb.
  have Hall : forallb codeok args by move: Hf => /andP [_ H1].
  apply: IHf; apply: IH; first by rw forallb_app forallb_rev Hall Hfe.
  by rw length_app List.length_rev Hlen.
Qed.

Lemma eval_codeok ρ l v :
  ctable_closed -> eval_ar ρ l v -> forallb codeok ρ -> closedL #|ρ| l -> codeok v.
Proof. by move=> HG; exact: (eval_codeok_all HG).1. Qed.

Lemma apply_codeok g vs v :
  ctable_closed -> apply_ar g vs v -> codeok g -> forallb codeok vs -> codeok v.
Proof. by move=> HG; exact: (eval_codeok_all HG).2.2.1. Qed.

Lemma force_codeok v w :
  ctable_closed -> force_ar v w -> codeok v -> codeok w.
Proof. by move=> HG; exact: (eval_codeok_all HG).2.2.2. Qed.

End EvalG.

Arguments ear_rel {G}. Arguments ear_lam {G}. Arguments ear_app {G}. Arguments ear_int {G}.
Arguments ear_makeblock {G}. Arguments ear_case_int {G}. Arguments ear_case_block {G}.
Arguments ear_case_accu {G}. Arguments ear_sort {G}. Arguments ear_inductive {G}.
Arguments ear_sort_inst {G}. Arguments ear_inductive_inst {G}. Arguments ear_const_inst {G}.
Arguments ear_const_accu_inst {G}.
Arguments ear_prod {G}. Arguments ear_let {G}. Arguments ear_val {G}. Arguments ear_fix {G}.
Arguments ear_proj {G}. Arguments ear_proj_accu {G}. Arguments ear_const {G}.
Arguments ear_const_accu {G}. Arguments ear_uint {G}. Arguments ear_prim {G}.
Arguments ear_prim_accu {G}. Arguments ear_parray {G}. Arguments ear_camlprim {G}.
Arguments ear_camlprim_accu {G}. Arguments ear_args_nil {G}. Arguments ear_args_cons {G}.
Arguments aar_exact {G}. Arguments aar_partial {G}. Arguments aar_over {G}. Arguments aar_accu {G}.
Arguments aar_fix_partial {G}. Arguments aar_fix_accu {G}. Arguments aar_fix_exact {G}.
Arguments aar_fix_grab {G}. Arguments aar_fix_over {G}.
Arguments ear_cofix {G}. Arguments ear_case_cofix_int {G}. Arguments ear_case_cofix_block {G}.
Arguments ear_case_cofix_accu {G}. Arguments ear_proj_cofix {G}.
Arguments ear_proj_cofix_accu {G}. Arguments aar_cofix {G}.
Arguments far_done {G}. Arguments far_cofix {G}.
Arguments eval_ar_mut {G}. Arguments eval_args_ar_mut {G}. Arguments apply_ar_mut {G}.
Arguments force_ar_mut {G}.
Arguments eval_ren_all {G}. Arguments eval_ren {G}. Arguments apply_ren {G}.
Arguments force_ren {G}.
Arguments eval_ar_eval_all {G}. Arguments eval_ar_eval {G}. Arguments apply_ar_apply {G}.
Arguments force_ar_force {G}.
Arguments eval_codeok_all {G}. Arguments eval_codeok {G}. Arguments apply_codeok {G}.
Arguments force_codeok {G}.

Lemma cur_inst_slot Σ ρv σ ι : Forall2 (denote Σ) ρv σ -> cur_inst (ρv ++ inst_slot ι) = ι.
Proof. by case: ι => [u|] H /=; [exact: cur_inst_snoc | rw app_nil_r; exact: denote_cur_inst H]. Qed.

Lemma inst_env_slot Σ ρv σ ι : Forall2 (denote Σ) ρv σ -> inst_env Σ (ρv ++ inst_slot ι) σ ι.
Proof. by case: ι => [u|] H /=; [exists ρv, σ; do 2 split => //; left | rw app_nil_r]. Qed.

(** Typed evaluations respect arities: an evaluation covered by the
    hypotheses of [eval_sound] is an [eval_ar] evaluation. The proof
    follows [eval_sound_wt] (Denote.v) case by case, using it to get the
    denotations, reductions and typing of the intermediate results; in a
    match on a block, the block has as many fields as the constructor's
    arity ([den_block]), which is the number of binders of its branch
    ([branches_block]), since the constructor belongs to the matched
    inductive type ([welltyped_case_ctor]). *)
Section WtAr.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context).
Context (Hcc : ccode_sound Σ) (Hmk : masks_ok Σ).
(** The constants of the table of primitive operations are well typed
    and their results are registered ([eval_sound_all] reduces with
    [redp]). *)
Context (HPT : prim_table_wf Σ).
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
Context {CB : ctors_bounded Σ}.
Local Abbreviation otr := (otr Σ).
Local Abbreviation wt := (welltyped_x Σ Γ).

(** Well-typedness along [redp], and its congruences. *)
Lemma wt_redp t u : wt t -> Σ ;;; Γ |- t ⇝p* u -> wt u.
Proof. by move=> Hw H; apply: (redp_welltyped_x Σ HPT Γ t u H Hw). Qed.

Local Abbreviation redp_hole := (redp_hole Σ Γ).
Local Abbreviation redp_case_c := (redp_case_c Σ Γ).
Local Abbreviation redp_proj_c := (redp_proj_c Σ Γ).
Local Abbreviation redp_mkApps_f := (redp_mkApps_f Σ Γ).
Local Abbreviation redp_mkApps := (redp_mkApps Σ Γ).
Local Abbreviation eval := (eval (ccode Σ)).
Local Abbreviation eval_args := (eval_args (ccode Σ)).
Local Abbreviation apply := (apply (ccode Σ)).
Local Abbreviation eval_ar := (eval_ar (ccode Σ)).
Local Abbreviation eval_args_ar := (eval_args_ar (ccode Σ)).
Local Abbreviation apply_ar := (apply_ar (ccode Σ)).

Lemma eval_args_sound ρ ls vs :
  eval_args ρ ls vs ->
  forall ts σ, Forall2 otr ts ls ->
  Forall2 (denote Σ) ρ σ -> Forall wt (map (subst σ 0) ts) ->
  exists ts', Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) (map (subst σ 0) ts) ts' /\
              Forall2 (denote Σ) vs ts'.
Proof.
move=> He ts σ Hts Hρ Hwt.
have [ts' [D [Hr [Hd HD]]]] :=
  (eval_sound_all Σ wfΣ Γ Hcc Hmk HPT).2.1 _ _ _ He ts σ [] (margs_of_Forall2 _ _ _ _ Hts) Hρ Hwt.
exists ts'; split => //; apply: dargs_nodead Hd _ => i _.
by case ED: (D i) => //; move: (HD i ED); rw mask_keep_nil.
Qed.

(** Unfolding a fixpoint applied to arguments on a constructor: the
    closure of its body, in the environment of the bodies, denotes the
    unfolded body (PCUIC's [red_fix]), applied to the arguments. *)
Lemma fix_unfold_den ρ defs i args vs d ids b vr t ts :
  cur_inst ρ = None ->
  nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
  nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
  denote Σ (Vfix ρ defs i args) t -> Forall2 (denote Σ) vs ts -> wt (mkApps t ts) ->
  exists σ0 t0 us, Forall2 (denote Σ) (fix_env ρ defs) σ0 /\
    otr (mkApps (lift0 #|ids| t0) (rels #|ids|)) b /\
    Forall2 (denote Σ) (args ++ vs) us /\ wt (mkApps (subst σ0 0 t0) us).
Proof.
move=> Hni Hd Hbody Hnth Hctor Hden Hvs Hwt.
inversion Hden as [| | | | | ? σ0 mfix ? ? ? ts0 Hρ Hdefs Hargs | | | | | | | | | |]; subst;
  last by rw cur_inst_snoc in Hni.
have [dd [Hdd [Hrarg [_ Hbd]]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hd Hdefs.
have Hb := otr_decompose_inv _ _ _ _ _ Hbd Hbody.
have Hall := Forall2_app Hargs Hvs.
have [tr [Htr Hdr]] := Forall2_nth_error_Some _ _ Hall Hnth.
set mfix' := map (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0))) mfix.
have Hcons : is_constructor (rarg dd) (ts0 ++ ts).
  rw /is_constructor Hrarg Htr.
  case: (denote_ctor_term _ _ _ Hdr Hctor) => // -[n En]; subst tr.
  have Hwf' : wt (mkApps (tFix mfix' i) (ts0 ++ ts)) by move: Hwt; rw mkApps_app.
  have Hnd : nth_error mfix' i = Some (map_def (subst σ0 0) (subst σ0 (#|mfix| + 0)) dd).
    by rw /mfix' nth_error_map Hdd.
  by have := fix_rarg_not_int Σ wfΣ Γ HPT (MB := MB) (SR := SR) _ _ _ _ n Hwf' Hnd; rw /= Hrarg Htr.
have Hunf : unfold_fix mfix' i = Some (rarg dd, subst (fix_subst mfix' ++ σ0) 0 (dbody dd)).
  rw /unfold_fix nth_error_map Hdd /= subst_app_simpl fix_subst_length length_map /=.
  by rw Nat.add_0_r.
have Hstep : Σ ;;; Γ |- mkApps (tFix mfix' i) (ts0 ++ ts) ⇝
               mkApps (subst (fix_subst mfix' ++ σ0) 0 (dbody dd)) (ts0 ++ ts).
  exact: red_fix Hunf Hcons.
exists (fix_subst mfix' ++ σ0), (dbody dd), (ts0 ++ ts); split.
  exact: fix_env_denote _ _ _ _ _ Hρ Hdefs.
split => //; split => //; move: Hwt; rw -mkApps_app => Hwt.
exact: (welltyped_red _ wfΣ _ HPT _ _ Hwt (sq (red1_red _ _ _ _ Hstep))).
Qed.

(** The statements of [eval_wt_ar_gen] on an evaluation and on the
    evaluation of a list of arguments, for its new cases. *)
Definition ar_eval ρ l v : Prop :=
  forall ι t σ, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
    wt (subst σ 0 (inst_term ι t)) -> eval_ar ρ l v.

Definition ar_args ρ ls vs : Prop :=
  forall ι ts σ m, margs Σ m ts ls -> inst_env Σ ρ σ ι ->
    (ι = None \/ forallb (closedn #|σ|) ts) ->
    Forall wt (map (subst σ 0 ∘ inst_term ι) ts) -> eval_args_ar ρ ls vs.

Lemma eval_wt_ar_parray ρ args def vs vd :
  eval_args ρ args vs -> ar_args ρ args vs -> eval ρ def vd -> ar_eval ρ def vd ->
  ar_eval ρ (Lparray args def) (Varr vs vd).
Proof.
move=> _ IHargs _ IHd ι t σ /otr_Lparray_inv [u [ty [d [l [Hs [Hlen [Hl Hd]]]]]]] Hρ Hc0 Hwt0.
have [Hc [Hwt _]] := @sred_inst_wt _ _ Σ wfΣ Γ HPT SR _ _ _ _ Hs Hc0 Hwt0.
have [u' Eu] := inst_term_arr_lit ι u ty d l.
move: Hwt; rw Eu subst_arr_lit => /(wt_arr_lit _ wfΣ _ HPT) [Hwd Hwl].
rw -map_subst_inst in Hwl.
have [Hcd Hcl] : (ι = None \/ closedn #|σ| d) /\ (ι = None \/ forallb (closedn #|σ|) l).
  by case: Hc => [->|]; [split; left|rw closedn_arr_lit => /andP [/andP [? ?] _]; split; right].
exact: ear_parray (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Hl) Hρ Hcl Hwl) (IHd _ _ _ Hd Hρ Hcd Hwd).
Qed.

Lemma eval_wt_ar_camlprim ρ kn u op p args vs r :
  eval_args ρ args vs -> ar_args ρ args vs ->
  ~~ existsb is_closure_val (firstn (arr_ntested op) vs) ->
  arr_eval val_int val_arr op vs = Some r ->
  ar_eval ρ (Lcamlprim kn u op (p :: args)) (value_of_arr_res r).
Proof.
move=> _ IHargs Hnc Hev ι t σ /otr_Lcamlprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0.
case: targs Eargs Hs => [|tp targs] Eargs Hs; inversion Eargs as [|? ? ? ? Ep Eargs']; subst.
have [Hc [Hwt _]] := @sred_inst_wt _ _ Σ wfΣ Γ HPT SR _ _ _ _ Hs Hc0 Hwt0.
have [ui Eui] : exists ui, inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn ui.
  by clear; case: ι => [w|]; eexists.
have Ek : subst σ 0 (tConst kn ui) = tConst kn ui by [].
move: Hwt; rw inst_term_mkApps Eui subst_mkApps Ek => Hwt.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
  by case: Hc => [->|]; [left|rw closedn_mkApps => /andP [_ /= /andP [_ ?]]; right].
exact: ear_camlprim (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs') Hρ Hcargs Hwargs') Hnc Hev.
Qed.

Lemma eval_wt_ar_camlprim_accu ρ kn u u' op p args vp vs :
  eval ρ p vp -> ar_eval ρ p vp -> eval_args ρ args vs -> ar_args ρ args vs ->
  existsb is_closure_val (firstn (arr_ntested op) vs) ->
  u <> [] -> ccode Σ kn = Some BCconstant ->
  inst_eval (cur_inst ρ) u = Some u' ->
  ar_eval ρ (Lcamlprim kn u op (p :: args)) (Vaccu (Aconst kn) (Vuinst u' :: vp :: vs)).
Proof.
move=> _ IHp _ IHargs Hex Hne Hk Hu ι t σ /otr_Lcamlprim_inv [targs [Hs [Hop [_ Eargs]]]] Hρ Hc0 Hwt0.
case: targs Eargs Hs => [|tp targs] Eargs Hs; inversion Eargs as [|? ? ? ? Ep Eargs']; subst.
have [Hc [Hwt _]] := @sred_inst_wt _ _ Σ wfΣ Γ HPT SR _ _ _ _ Hs Hc0 Hwt0.
have [ui Eui] : exists ui, inst_term ι (tConst kn (Instance.of_level_instance u)) = tConst kn ui.
  by clear; case: ι => [w|]; eexists.
have Ek : subst σ 0 (tConst kn ui) = tConst kn ui by [].
move: Hwt; rw inst_term_mkApps Eui subst_mkApps Ek => Hwt.
have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
inversion Hwargs as [|? ? Hwp Hwargs']; subst.
rw -map_subst_inst in Hwargs'.
have [Hcp Hcargs] : (ι = None \/ closedn #|σ| tp) /\ (ι = None \/ forallb (closedn #|σ|) targs).
  by case: Hc => [->|]; [split; left|rw closedn_mkApps => /andP [_ /= /andP [? ?]]; split; right].
exact: ear_camlprim_accu (IHp _ _ _ Ep Hρ Hcp Hwp)
  (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs') Hρ Hcargs Hwargs') Hex Hne Hk Hu.
Qed.

(** [eval_wt_ar_all] in every instance [ι], with the closedness premises
    of [eval_sound_gen] (Denote.v). The second part of the application
    case is the closure of the body of a polymorphic constant, applied to
    its instance ([eval_const_inst]). *)
Lemma eval_wt_ar_gen :
  (forall ρ l v, eval ρ l v ->
     forall ι t σ, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ar ρ l v) /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ι ts σ m, margs Σ m ts ls -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) ->
     Forall wt (map (subst σ 0 ∘ inst_term ι) ts) -> eval_args_ar ρ ls vs) /\
  (forall f vs v, apply f vs v ->
     (forall t ts D d, denote Σ f t -> dargs Σ D vs ts -> (forall i, D i -> vdead f i) ->
        (forall i, D i -> denote Σ (Vint (tag_int 0)) d) -> wt (mkApps t ts) -> apply_ar f vs v) /\
     (forall n b u t, f = Vclos [] n b -> vs = [Vuinst u] -> lam_like Σ (n - 1) t ->
        otr (mkApps (lift0 (n - 1) t) (rels (n - 1))) b -> closedn 0 t ->
        wt (subst_instance (Instance.of_level_instance u) t) -> apply_ar f vs v)) /\
  (forall v w, Eval.force (ccode Σ) v w ->
     forall t, denote Σ v t ->
     (exists ci p brs, wt (tCase ci p t brs)) \/ (exists p, wt (tProj p t)) ->
     force_ar (ccode Σ) v w).
Proof.
have [S1 [S2 [S3 S4]]] := eval_sound_gen Σ wfΣ Γ Hcc Hmk HPT.
have SI := @sred_inst_wt _ _ Σ wfΣ Γ HPT SR.
apply: eval_apply_mut.
- (* Lrel *)
  move=> ρ n v Hn *; exact: ear_rel.
- (* Llam *)
  move=> *; exact: ear_lam.
- (* Lapp *)
  move=> ρ f args vf vs v Hargs IHargs Hf IHf Happ IHapp ι t σ Ht Hρ Hc0 Hwt0.
  have [h [targs [m [Hs [Eh [Eargs HDm]]]]]] :
    exists h targs m, sred Σ t (mkApps h targs) /\ otr h f /\ margs Σ m targs args /\
      exists d, forall D, (forall i, D i -> mask_keep m i = false) ->
        (forall i, D i -> vdead vf i) /\ (forall i, D i -> denote Σ (Vint (tag_int 0)) d).
  { case/otr_Lapp_inv_gen: Ht => [[h [targs [Hs [_ [Eh Eargs]]]]]|
      [kn [kn' [uc [m [lb [targs [Hs [Ef [Hk [Ec [_ Hm]]]]]]]]]]]].
    + exists h, targs, []; do 3 (split; first by [|exact: margs_of_Forall2]).
      by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
    + subst f; exists (tConst kn (Instance.of_level_instance uc)), targs, m; split => //.
      split; first exact: (o_red _ _ _ _ Hk (o_const _ _ _)).
      split => //.
      case: Hmk => [Hnm|[d Hd]].
      * have Em := Hnm _ _ _ Ec; subst m.
        by exists (tRel 0) => D HD; split => i /HD; rw mask_keep_nil.
      * exists d => D HD; split => i Hi; last exact: Hd.
        exact: mask_vdead Hf Ec (HD i Hi). }
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_mkApps subst_mkApps => Hwt.
  have [Hwh Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
  have [Hch Hcargs] : (ι = None \/ closedn #|σ| h) /\ (ι = None \/ forallb (closedn #|σ|) targs).
    by case: Hc => [->|]; [split; left|rw closedn_mkApps => /andP [? ?]; split; right].
  rw -map_subst_inst in Hwargs.
  have [ts' [D [Hargs' [Hvs HD]]]] := S2 _ _ _ Hargs _ _ _ _ Eargs Hρ Hcargs Hwargs.
  have [tf [[Hfr] Hdf]] := S1 _ _ _ Hf _ _ _ Eh Hρ Hch Hwh.
  rw map_subst_inst in Hargs'.
  have [Hred] : ∥ Σ ;;; Γ |- mkApps (subst σ 0 (inst_term ι h)) (map (subst σ 0) (map (inst_term ι) targs))
                  ⇝p* mkApps tf ts' ∥ by apply: redp_mkApps.
  have [d HDd] := HDm; have [HD1 HD2] := HDd D HD.
  apply: ear_app (IHargs _ _ _ _ Eargs Hρ Hcargs Hwargs) (IHf _ _ _ Eh Hρ Hch Hwh) _.
  exact: (IHapp.1 _ _ _ _ Hdf Hvs HD1 HD2 (wt_redp _ _ Hwt Hred)).
- (* Lint *)
  move=> *; exact: ear_int.
- (* Lmakeblock *)
  move=> ρ tag args vs _ IHargs ι t σ
    /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hs [Hi [Hp [Ha [Hpos Eargs]]]]]]]]]]]]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_mkApps subst_mkApps !map_app => Hwt.
  have Hwargs : Forall wt (map (subst σ 0 ∘ inst_term ι) targs).
    move: Hwt => /(welltyped_mkApps_inv _ wfΣ _ HPT) [_ /Forall_app [_]].
    by rw map_subst_inst.
  have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
    by case: Hc => [->|]; [left|rw closedn_mkApps forallb_app => /andP [_ /andP [_ ?]]; right].
  exact: ear_makeblock (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs).
- (* Lcase on a constant constructor *)
  move=> ρ ci pt sc brs tag b v Hsc IHsc Hnth Hb IHb ι t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
    subst brs.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_case => Hwt.
  have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
    by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
  pose proof (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt) as Hwsc.
  have [tc [[Hc'] Hdc]] := S1 _ _ _ Hsc _ _ _ Ec Hρ Hcsc Hwsc.
  have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
                  (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)).
    exact: redp_case_c Hc'.
  have Hwc := wt_redp _ _ Hwt Hred.
  inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | | |]; subst; last first.
    by case: (welltyped_case_not_int _ wfΣ _ HPT _ _ _ _ Hwc).
  pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
  have Eit := ctor_info_int_tag Σ _ _ _ _ _ _ Hi.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
  move: (Hnth); rw Eit /= Htag Hcs => -[?]; subst lb.
  move: Hlb; rw nth_error_map => Hlb.
  have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
  move: Hlb; rw Hlb' => -[?]; subst lb'.
  have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
  have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) c' u
                  (inst_brs ι tbrs) br' pars [] σ Hbr'.
  rw Hctx' Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
  rw Hbb in Hiota.
  have Hcbr : ι = None \/ closedn #|σ| (bbody br).
    case: Hcb => [->|H]; [by left|right].
    by have := test_branches_nth _ _ _ _ _ H Hbr; rw Hctx.
  apply: ear_case_int (IHsc _ _ _ Ec Hρ Hcsc Hwsc) Hnth _.
  exact: (IHb _ _ _ Eb Hρ Hcbr (welltyped_red _ wfΣ _ HPT _ _ Hwc (sq (red1_red _ _ _ _ Hiota)))).
- (* Lcase on a block *)
  move=> ρ ci pt sc brs tag vs ids b v Hsc IHsc Htag0 Hnth Hb IHb ι t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
    subst brs.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_case => Hwt.
  have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
    by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
  pose proof (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt) as Hwsc.
  have [tc [[Hc'] Hdc]] := S1 _ _ _ Hsc _ _ _ Ec Hρ Hcsc Hwsc.
  have Hred : Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc
                  (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)).
    exact: redp_case_c Hc'.
  have Hwc := wt_redp _ _ Hwt Hred.
  inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
    try by lia.
  pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
    branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
  move: (Hnth); rw /= Htag Hbs => -[Eids ?]; subst lb.
  move: Hlb; rw nth_error_map => Hlb.
  have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
  move: Hlb; rw Hlb' => -[?]; subst lb'.
  have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
  have Hρ' : inst_env Σ (List.rev vs ++ ρ) (List.rev ts ++ σ) ι.
    by apply: inst_env_app Hρ; apply: Forall2_rev.
  have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p))
                 (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                 (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))
               ⇝ subst (List.rev ts ++ σ) 0 (inst_term ι (bbody br)).
    rw -Hbb; apply: iota_subst; [exact: Hbr' | by rw Hctx' | | by rw Hnpar].
    by rw Hctx' Hlen Ha (Forall2_length Hvs).
  have Hcbr : ι = None \/ closedn #|List.rev ts ++ σ| (bbody br).
    case: Hcb => [->|H]; [by left|right].
    have := test_branches_nth _ _ _ _ _ H Hbr.
    by rw length_app List.length_rev -(Forall2_length Hvs) -Ha -Hlen.
  apply: (ear_case_block _ _ _ _ _ _ _ ids) (IHsc _ _ _ Ec Hρ Hcsc Hwsc) Htag0 Hnth _ _.
    by rw -Eids List.length_rev length_map Hlen Ha.
  exact: (IHb _ _ _ Eb Hρ' Hcbr (welltyped_red _ wfΣ _ HPT _ _ Hwc (sq (red1_red _ _ _ _ Hiota)))).
- (* Lcase on an accumulator *)
  move=> ρ ci pt sc brs a args _ IHsc ι t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_case => Hwt.
  have Hcsc : ι = None \/ closedn #|σ| c.
    by case: Hc => [->|/= /andP [/andP [_ ?] _]]; [left|right].
  exact: ear_case_accu (IHsc _ _ _ Ec Hρ Hcsc (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt)).
- (* Lsort *)
  move=> ρ s Hs *; exact: ear_sort Hs.
- (* Lsort with the current instance *)
  move=> ρ s u Hi Hcs *; exact: ear_sort_inst Hi Hcs.
- (* Lind *)
  move=> *; exact: ear_inductive.
- (* Lind with an instance *)
  move=> ρ ind u u' Hne Hu *; exact: ear_inductive_inst Hne Hu.
- (* Lprod *)
  move=> ρ dom codom vd vc _ IHd Hcod _ ι t σ
    /otr_Lprod_inv [na [A [B [ids [b [Hs [EA [Ec Elam]]]]]]]] Hρ Hc0 Hwt0; subst codom.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_prod => Hwt.
  inversion Hcod; subst.
  have HcA : ι = None \/ closedn #|σ| A by case: Hc => [->|/= /andP [? ?]]; [left|right].
  apply: ear_prod; last exact: ear_lam.
  exact: (IHd _ _ _ EA Hρ HcA (welltyped_prod_dom _ wfΣ _ HPT _ _ _ Hwt)).
- (* Llet *)
  move=> ρ na d b vd v Hd IHd _ IHb ι t σ
    /otr_Llet_inv [t1 [a [u [Hs [Hsp [Ea Eb]]]]]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  have Hsp' := let_split_inst_term ι _ _ _ Hsp.
  have Hwa : wt (subst σ 0 (inst_term ι a)) := let_split_wt Σ wfΣ Γ (MB := MB) HPT _ _ _ _ Hsp' Hwt.
  have [Hca Hcu] : (ι = None \/ closedn #|σ| a) /\ (ι = None \/ closedn (S #|σ|) u).
    by case: Hc => [->|/(let_split_closedn _ _ _ _ Hsp) [? ?]]; [split; left|split; right].
  have [a' [Ha' Hda]] := S1 _ _ _ Hd _ _ _ Ea Hρ Hca Hwa.
  have [_ Hwb] := let_split_sound Σ wfΣ Γ HPT _ _ _ _ _ Hsp' Hwt Ha'.
  have Hρ' : inst_env Σ (vd :: ρ) (a' :: σ) ι.
    exact: (inst_env_app _ [vd] [a'] _ _ _ (Forall2_cons _ _ Hda (Forall2_nil _)) Hρ).
  exact: ear_let (IHd _ _ _ Ea Hρ Hca Hwa) (IHb _ _ _ Eb Hρ' Hcu Hwb).
- (* Lval *)
  move=> *; exact: ear_val.
- (* Lfix *)
  move=> *; exact: ear_fix.
- (* Lproj on a block *)
  move=> ρ p c tag vs v _ IHc Hn ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  exact: ear_proj (IHc _ _ _ Ec Hρ Hc (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt)) Hn.
- (* Lproj on an accumulator *)
  move=> ρ p c a args _ IHc ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  exact: ear_proj_accu (IHc _ _ _ Ec Hρ Hc (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt)).
- (* Lcofix *)
  move=> *; exact: ear_cofix.
- (* Lcase on a cofixpoint forced to a constant constructor *)
  move=> ρ ci pt sc brs ρc defs i args tag b v Hsc IHsc Hf IHf Hnth Hb IHb ι t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
    subst brs.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_case => Hwt.
  have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
    by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
  pose proof (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt) as Hwsc.
  have [tc0 [[Hc1] Hdc0]] := S1 _ _ _ Hsc _ _ _ Ec Hρ Hcsc Hwsc.
  have Hred0 : Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc0
                  (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)).
    exact: redp_case_c Hc1.
  have Hwc0 := wt_redp _ _ Hwt Hred0.
  have [tc [[Hfc] Hdc]] := (S4 _ _ Hf _ Hdc0).1 _ _ _ Hwc0.
  have Hred := redp_trans Σ Γ _ _ _ Hred0 Hfc.
  have Hfar := IHf _ Hdc0 (or_introl (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ Hwc0)))).
  have Hwc := wt_redp _ _ Hwt Hred.
  inversion Hdc as [| ind c' u pars mib' oib' cdecl ? Hi Hp Ha | | | | | | | | | | | | | |]; subst; last first.
    by case: (welltyped_case_not_int _ wfΣ _ HPT _ _ _ _ Hwc).
  pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
  have Eit := ctor_info_int_tag Σ _ _ _ _ _ _ Hi.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [Hbr [Hlb [Hcs Hctx]]]]] := branches_const _ _ _ _ _ _ _ Ebr Hcd Ha.
  move: (Hnth); rw Eit /= Htag Hcs => -[?]; subst lb.
  move: Hlb; rw nth_error_map => Hlb.
  have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
  move: Hlb; rw Hlb' => -[?]; subst lb'.
  have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
  have Hiota := iota_subst Σ Γ ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) c' u
                  (inst_brs ι tbrs) br' pars [] σ Hbr'.
  rw Hctx' Hctx app_nil_r /= in Hiota; have {}Hiota := Hiota erefl erefl ltac:(by rw Hnpar).
  rw Hbb in Hiota.
  have Hcbr : ι = None \/ closedn #|σ| (bbody br).
    case: Hcb => [->|H]; [by left|right].
    by have := test_branches_nth _ _ _ _ _ H Hbr; rw Hctx.
  apply: ear_case_cofix_int (IHsc _ _ _ Ec Hρ Hcsc Hwsc) Hfar Hnth _.
  exact: (IHb _ _ _ Eb Hρ Hcbr (welltyped_red _ wfΣ _ HPT _ _ Hwc (sq (red1_red _ _ _ _ Hiota)))).
- (* Lcase on a cofixpoint forced to a block *)
  move=> ρ ci pt sc brs ρc defs i args tag vs ids b v Hsc IHsc Hf IHf Htag0 Hnth Hb IHb ι t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0;
    subst brs.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_case => Hwt.
  have [Hcsc Hcb] : (ι = None \/ closedn #|σ| c) /\ (ι = None \/ test_branches_k p closedn #|σ| tbrs).
    by case: Hc => [->|/= /andP [/andP [_ ?] ?]]; [split; left|split; right].
  pose proof (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt) as Hwsc.
  have [tc0 [[Hc1] Hdc0]] := S1 _ _ _ Hsc _ _ _ Ec Hρ Hcsc Hwsc.
  have Hred0 : Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc0
                  (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)).
    exact: redp_case_c Hc1.
  have Hwc0 := wt_redp _ _ Hwt Hred0.
  have [tc [[Hfc] Hdc]] := (S4 _ _ Hf _ Hdc0).1 _ _ _ Hwc0.
  have Hred := redp_trans Σ Γ _ _ _ Hred0 Hfc.
  have Hfar := IHf _ Hdc0 (or_introl (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ Hwc0)))).
  have Hwc := wt_redp _ _ Hwt Hred.
  inversion Hdc as [| | ind c' u pars ? ts mib' oib' cdecl ? Hi Hp Ha Hpos Hvs | | | | | | | | | | | | |]; subst;
    try by lia.
  pose proof (welltyped_case_ctor _ wfΣ _ HPT _ _ _ _ _ _ _ Hwc) as Hind; subst ind.
  have [Ei' [Hcd Htag]] := ctor_info_inductive _ _ _ _ _ _ _ Hi.
  move: Ei'; rw Ei => -[? ?]; subst mib' oib'.
  have [br [lb [Hbr [Hlb [Hbs [Hass' Hlen]]]]]] :=
    branches_block _ _ _ _ _ _ _ Ebr Hcd ltac:(rw Ha; lia).
  move: (Hnth); rw /= Htag Hbs => -[Eids ?]; subst lb.
  move: Hlb; rw nth_error_map => Hlb.
  have [lb' [Hlb' Eb]] := Forall2_nth_error_Some _ _ Elbs Hbr.
  move: Hlb; rw Hlb' => -[?]; subst lb'.
  have [br' [Hbr' [Hctx' Hbb]]] := inst_brs_nth ι _ _ _ Hbr.
  have Hρ' : inst_env Σ (List.rev vs ++ ρ) (List.rev ts ++ σ) ι.
    by apply: inst_env_app Hρ; apply: Forall2_rev.
  have Hiota : Σ ;;; Γ |- tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p))
                 (mkApps (tConstruct (ci_ind ci) c' u) (pars ++ ts))
                 (map_branches_k (subst σ) id 0 (inst_brs ι tbrs))
               ⇝ subst (List.rev ts ++ σ) 0 (inst_term ι (bbody br)).
    rw -Hbb; apply: iota_subst; [exact: Hbr' | by rw Hctx' | | by rw Hnpar].
    by rw Hctx' Hlen Ha (Forall2_length Hvs).
  have Hcbr : ι = None \/ closedn #|List.rev ts ++ σ| (bbody br).
    case: Hcb => [->|H]; [by left|right].
    have := test_branches_nth _ _ _ _ _ H Hbr.
    by rw length_app List.length_rev -(Forall2_length Hvs) -Ha -Hlen.
  apply: (ear_case_cofix_block _ _ _ _ _ _ _ _ _ _ _ ids) (IHsc _ _ _ Ec Hρ Hcsc Hwsc) Hfar Htag0 Hnth _ _.
    by rw -Eids List.length_rev length_map Hlen Ha.
  exact: (IHb _ _ _ Eb Hρ' Hcbr (welltyped_red _ wfΣ _ HPT _ _ Hwc (sq (red1_red _ _ _ _ Hiota)))).
- (* Lcase on a cofixpoint forced to an accumulator *)
  move=> ρ ci pt sc brs ρc defs i args a aargs Hsc IHsc Hf IHf ι t σ
    /otr_Lcase_inv [p [c [tbrs [mib [oib [lt [ns [lbs [cs [bs
      [Hs [Ec [Ei [Hnpar [Hass [Elt [Hns [Ept [Elbs [Ebr Ebrs]]]]]]]]]]]]]]]]]]]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_case => Hwt.
  have Hcsc : ι = None \/ closedn #|σ| c.
    by case: Hc => [->|/= /andP [/andP [_ ?] _]]; [left|right].
  pose proof (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt) as Hwsc.
  have [tc0 [[Hc1] Hdc0]] := S1 _ _ _ Hsc _ _ _ Ec Hρ Hcsc Hwsc.
  have Hred0 : Σ ;;; Γ |- subst σ 0 (tCase ci (inst_pred ι p) (inst_term ι c) (inst_brs ι tbrs)) ⇝p*
                tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) tc0
                  (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)).
    exact: redp_case_c Hc1.
  have Hwc0 := wt_redp _ _ Hwt Hred0.
  have Hfar := IHf _ Hdc0 (or_introl (ex_intro _ _ (ex_intro _ _ (ex_intro _ _ Hwc0)))).
  exact: ear_case_cofix_accu (IHsc _ _ _ Ec Hρ Hcsc Hwsc) Hfar.
- (* Lproj on a cofixpoint forced to a block *)
  move=> ρ p c ρc defs i args tag vs v Hc IHc Hf IHf Hn ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
  have [Hcl [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  pose proof (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) as Hwsc.
  have [tc1 [[Hc1] Hdc1]] := S1 _ _ _ Hc _ _ _ Ec Hρ Hcl Hwsc.
  have Hred1 : Σ ;;; Γ |- subst σ 0 (tProj p (inst_term ι tc0)) ⇝p* tProj p tc1 by apply: redp_proj_c.
  have Hwc1 := wt_redp _ _ Hwt Hred1.
  have Hfar := IHf _ Hdc1 (or_intror (ex_intro _ _ Hwc1)).
  exact: ear_proj_cofix (IHc _ _ _ Ec Hρ Hcl Hwsc) Hfar Hn.
- (* Lproj on a cofixpoint forced to an accumulator *)
  move=> ρ p c ρc defs i args a aargs Hc IHc Hf IHf ι t σ /otr_Lproj_inv [tc0 [Hs Ec]] Hρ Hc0 Hwt0.
  have [Hcl [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_proj => Hwt.
  pose proof (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt) as Hwsc.
  have [tc1 [[Hc1] Hdc1]] := S1 _ _ _ Hc _ _ _ Ec Hρ Hcl Hwsc.
  have Hred1 : Σ ;;; Γ |- subst σ 0 (tProj p (inst_term ι tc0)) ⇝p* tProj p tc1 by apply: redp_proj_c.
  have Hwc1 := wt_redp _ _ Hwt Hred1.
  have Hfar := IHf _ Hdc1 (or_intror (ex_intro _ _ Hwc1)).
  exact: ear_proj_cofix_accu (IHc _ _ _ Ec Hρ Hcl Hwsc) Hfar.
- (* Lconst, defined: the body, closed, from its delta reduct *)
  move=> ρ kn mask b v Hkn _ IHb ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt0.
  have [_ [Hwt _]] := SI _ _ _ _ Hs Hc Hwt0.
  move: Hwt; rw inst_term_const0 => Hwt.
  have [decl [body [Hdecl [Hbody [Hu Hb]]]]] := Hcc.1 _ _ _ Hkn.
  have Hδ : Σ ;;; Γ |- tConst kn [] ⇝* body.
    have Hd : red1 Σ Γ (tConst kn []) (subst_instance [] body).
      exact: (@red_delta _ _ _ _ _ Hdecl [] Hbody).
    by apply: red1_red; move: Hd; rw Hu.
  have Hwb : wt (subst [] 0 (inst_term None body)).
    by rw subst_empty; apply: (welltyped_red _ wfΣ _ HPT _ _ Hwt (sq Hδ)).
  exact: ear_const Hkn (IHb None _ _ Hb (Forall2_nil _) (or_introl erefl) Hwb).
- (* Lconst, without compiled body *)
  move=> ρ kn Hkn *; exact: ear_const_accu Hkn.
- (* Lconst, polymorphic: the closure of the body applied to the instance *)
  move=> ρ kn u mask b vf u' v Hne Hkn Hvf _ Hu Happ IHapp ι t σ /otr_Lconst_inv Hs Hρ Hc Hwt0.
  have [_ [Hwt _]] := SI _ _ _ _ Hs Hc Hwt0.
  have Hu' := Hu; move: Hu' Hwt; rw (inst_env_cur _ _ _ _ Hρ) => Hu'; rw (inst_term_const _ _ _ _ Hu') /= => Hwt.
  have [decl [body [names [cstrs [Hdecl [Hbody [_ [_ Hb]]]]]]]] := Hcc.2 _ _ _ _ Hkn.
  have Hδ : red1 Σ Γ (tConst kn (Instance.of_level_instance u'))
              (subst_instance (Instance.of_level_instance u') body).
    exact: (@red_delta _ _ _ _ _ Hdecl _ Hbody).
  have Hcb : closedn 0 body by exact: PCUICClosedTyp.declared_constant_closed_body wfΣ Hdecl Hbody.
  have Hwb := welltyped_red _ wfΣ _ HPT _ _ Hwt (sq (red1_red _ _ _ _ Hδ)).
  case: (mkLlam1_cases b) Hvf => [[ids [b' [Eb E]]]|E] Hvf; move: (Hvf); rw E => Hvf'; inversion Hvf'; subst.
  + apply: (ear_const_inst _ _ _ _ _ _ _ _ Hne Hkn _ Hu); first by rw E; exact: ear_lam.
    have [Hn E'] := otr_Llam_inv _ _ _ _ Hb.
    have Hl := otr_Llam_like _ _ _ _ Hb.
    apply: (IHapp.2 (S #|ids|) b' u' body) => //=; [by have -> : #|ids| - 0 = #|ids| by lia | by have -> : #|ids| - 0 = #|ids| by lia | exact: Hwb SR].
  + apply: (ear_const_inst _ _ _ _ _ _ _ _ Hne Hkn _ Hu); first by rw E; exact: ear_lam.
    apply: (IHapp.2 1 b u' body) => //=; [exact: ll_zero | by rw lift0_p | exact: Hwb SR].
- (* Lconst with an instance, without compiled body *)
  move=> ρ kn u u' Hne Hkn Hu *; exact: ear_const_accu_inst Hne Hkn Hu.
- (* Luint *)
  move=> *; exact: ear_uint.
- (* Lprim on integers *)
  move=> ρ kn op args xs r Hargs IHargs Hr ι t σ /otr_Lprim_inv [targs [Hs [_ [_ Eargs]]]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_mkApps inst_term_const0 subst_mkApps => Hwt.
  have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
  rw -map_subst_inst in Hwargs.
  have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
    by case: Hc => [->|]; [left|rw closedn_mkApps => /andP [_ ?]; right].
  exact: ear_prim (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs) Hr.
- (* Lprim, fallback *)
  move=> ρ kn op args vs Hargs IHargs Hi Hg ι t σ /otr_Lprim_inv [targs [Hs [_ [_ Eargs]]]] Hρ Hc0 Hwt0.
  have [Hc [Hwt _]] := SI _ _ _ _ Hs Hc0 Hwt0.
  move: Hwt; rw inst_term_mkApps inst_term_const0 subst_mkApps => Hwt.
  have [_ Hwargs] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
  rw -map_subst_inst in Hwargs.
  have Hcargs : ι = None \/ forallb (closedn #|σ|) targs.
    by case: Hc => [->|]; [left|rw closedn_mkApps => /andP [_ ?]; right].
  exact: ear_prim_accu (IHargs _ _ _ [] (margs_of_Forall2 _ _ _ _ Eargs) Hρ Hcargs Hwargs) Hi Hg.
- (* Lparray *)
  exact: eval_wt_ar_parray.
- (* Lcamlprim *)
  exact: eval_wt_ar_camlprim.
- (* Lcamlprim, fallback *)
  exact: eval_wt_ar_camlprim_accu.
- (* no arguments *)
  move=> *; exact: ear_args_nil.
- (* arguments *)
  move=> ρ l0 ls v0 vs He0 IHl _ IHls ι ts σ m [Hlen Hm] Hρ Hc Hwts.
  case: ts Hlen Hm Hc Hwts => [//|t0 ts0] [Hlen] Hm Hc Hwts.
  inversion Hwts as [| ? ? Hwt0 Hwts0]; subst.
  have [Hc0 Hcs] : (ι = None \/ closedn #|σ| t0) /\ (ι = None \/ forallb (closedn #|σ|) ts0).
    by case: Hc => [->|/= /andP [? ?]]; [split; left|split; right].
  have Etl : forall i, mask_keep (tl m) i = mask_keep m (S i) by case: (m) => [|? ?] [|?].
  have Hmt : margs Σ (tl m) ts0 ls.
    by split => // i a l Ha Hl; rw Etl; exact: Hm (S i) a l Ha Hl.
  apply: ear_args_cons (IHls _ _ _ _ Hmt Hρ Hcs Hwts0).
  case: (Hm 0 t0 l0 erefl erefl) => [Et0|[_ El0]]; first exact: IHl _ _ _ Et0 Hρ Hc0 Hwt0.
  by subst l0; inversion He0; exact: ear_int.
- (* exact application of a closure *)
  move=> ρ n b vs v Hne Hlen Hev IHb; split; last first.
    move=> n0 b0 u t0 [Eρ En Eb] Evs Hl Hb0 Hc Hw; subst ρ n0 b0 vs.
    move: Hlen => /= Hn; subst n; rw /= lift0_p in Hb0.
    apply: aar_exact => //.
    exact: IHb (Some u) t0 [] Hb0 (inst_env_nil Σ u) (or_intror Hc) ltac:(by rw subst_empty).
  move=> t ts D d Hden Hvs HD Hd Hwt; subst n.
  have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
  apply: aar_exact => //.
  have [σ' [M [Hρ' [HM [HcM EM]]]]] :=
    clos_exact_junk_gen Σ _ _ _ _ _ _ _ _ _ d Hρ Hc0 Hb erefl Hvs HD Hd.
  rw -EM in Hwt.
  exact: IHb _ _ _ HM Hρ' HcM Hwt.
- (* partial application of a closure *)
  move=> ρ n b vs Hne Hlt; split; move=> *; exact: aar_partial.
- (* over-application of a closure *)
  move=> ρ n b vs1 vs2 v1 v Hne1 Hlen Hne2 Hb1 IHb Happ IHapp; split; last first.
    move=> n0 b0 u t0 _ /(f_equal (@length _)); rw length_app /=.
    by case: vs1 vs2 Hne1 Hne2 {Hlen Hb1 IHb Happ IHapp} => [|? ?] [|? ?] //= _ _; lia.
  move=> t ts D d Hden Hvs HD Hd.
  have [ts1 [ts2 [Ets [Hvs1 Hvs2']]]] := dargs_app _ _ _ _ _ Hvs; subst ts => Hwt.
  have Hvs2 : Forall2 (denote Σ) vs2 ts2.
    apply: dargs_nodead Hvs2' _ => i _; case ED: (D (#|vs1| + i)) => //.
    by move: (HD _ ED) => /= /andP [/Nat.ltb_spec0]; lia.
  have HD1 : forall i, D i -> vdead (Vclos ρ n b) i by [].
  have [ι [σ0 [t0 [Hρ [Hn [Hl [Hb [Hc0 Et]]]]]]]] := denote_clos_inv _ _ _ _ _ Hden; subst t.
  move: Hwt; rw mkApps_app => Hwt.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt.
  have [Hb1ar [t1 [[Ht1] Hd1]]] : eval_ar (List.rev vs1 ++ ρ) b v1 /\ exists t1,
      ∥ Σ ;;; Γ |- mkApps (subst σ0 0 (inst_term ι t0)) ts1 ⇝p* t1 ∥ /\ denote Σ v1 t1.
  { have [σ' [M [Hρ' [HM [HcM EM]]]]] :=
      clos_exact_junk_gen Σ _ _ _ _ _ _ _ _ _ d Hρ Hc0 Hb Hlen Hvs1 HD1 Hd.
    rw -EM in Hwt1 *.
    split; [exact: IHb _ _ _ HM Hρ' HcM Hwt1 | exact: S1 _ _ _ Hb1 _ _ _ HM Hρ' HcM Hwt1]. }
  have Hred2 := redp_mkApps_f _ _ ts2 Ht1.
  apply: aar_over => //.
  + exact: Hb1ar.
  + exact: (IHapp.1 _ _ (fun _ => false) d Hd1 (dargs_Forall2 _ _ _ Hvs2)
      (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
      (wt_redp _ _ Hwt Hred2)).
- (* application of an accumulator *)
  move=> a args vs Hne; split; move=> *; exact: aar_accu.
- (* partial application of a fixpoint *)
  move=> ρ defs i args vs d Hne Hd Hle; split; move=> *; exact: aar_fix_partial Hne Hd Hle.
- (* a fixpoint stuck on an accumulator *)
  move=> ρ defs i args vs d a aargs Hne Hd Hnth; split; move=> *; exact: aar_fix_accu Hne Hd Hnth.
- (* unfolding of a fixpoint, exact application *)
  move=> ρ defs i args vs d ids b vr v Hne Hd Hbody Hnth Hctor Hlen Hev IHb;
    split; last by move=> ? ? ? ?; discriminate.
  move=> t ts D d0 Hden Hdv HD Hdd Hwt.
  move: Hdv => /dargs_nodead Hvs.
  have {}Hvs : Forall2 (denote Σ) vs ts.
    by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
  have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hl0 [Hb Hall]]]]]]]]] :=
    @fix_unfold_red_gen _ _ Σ wfΣ Γ HPT MB SR _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
  pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
  have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
  have Hρ' : inst_env Σ (List.rev (args ++ vs) ++ fix_env ρ defs) (List.rev ts' ++ σ') ι.
    by apply: inst_env_app Hσ'; apply: Forall2_rev.
  have Hc' : ι = None \/ closedn #|List.rev ts' ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
    case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
  rw -subst_saturate_inst Hn' in Hwt'.
  apply: aar_fix_exact Hne Hd Hbody Hnth Hctor Hlen _.
  exact: IHb _ _ _ Hb Hρ' Hc' Hwt'.
- (* unfolding of a fixpoint, partial application *)
  move=> ρ defs i args vs d ids b vr Hne Hd Hbody Hnth Hctor Hlt; split; move=> *.
    exact: aar_fix_grab Hne Hd Hbody Hnth Hctor Hlt.
  exact: aar_fix_grab Hne Hd Hbody Hnth Hctor Hlt.
- (* unfolding of a fixpoint, over-application *)
  move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2
    Hev1 IHb Happ IHapp; split; last by move=> ? ? ? ?; discriminate.
  move=> t ts D d0 Hden Hdv HD Hdd Hwt.
  move: Hdv => /dargs_nodead Hvs.
  have {}Hvs : Forall2 (denote Σ) vs ts.
    by apply: Hvs => j _; case ED: (D j) => //; move: (HD _ ED).
  have [ι [σ' [t0 [ts' [Hr [Hσ' [Hc0 [Hl0 [Hb Hall]]]]]]]]] :=
    @fix_unfold_red_gen _ _ Σ wfΣ Γ HPT MB SR _ _ _ _ _ _ _ _ _ _ _ Hden Hvs Hwt Hd Hbody Hnth Hctor.
  pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt Hr) as Hwt'.
  move: Hall; rw Heq => /Forall2_app_inv_l [ts1 [ts2 [Hvs1 [Hvs2 Ets]]]]; subst ts'.
  have Hn' : #|ts1| = #|vs1| by rw (Forall2_length Hvs1).
  have Hρ' : inst_env Σ (List.rev vs1 ++ fix_env ρ defs) (List.rev ts1 ++ σ') ι.
    by apply: inst_env_app Hσ'; apply: Forall2_rev.
  have Hc' : ι = None \/ closedn #|List.rev ts1 ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
    case: Hc0 => [->|Hc0]; [by left|right].
    rw length_app List.length_rev Hn' Hlen1; exact: closedn_lift_rels.
  rw mkApps_app in Hwt'.
  have [Hwt1 _] := welltyped_mkApps_inv _ wfΣ _ HPT _ _ Hwt'.
  rw -subst_saturate_inst Hn' Hlen1 in Hwt1.
  have Hb1ar := IHb _ _ _ Hb Hρ' Hc' Hwt1.
  have [t1 [[Ht1] Hd1]] := S1 _ _ _ Hev1 _ _ _ Hb Hρ' Hc' Hwt1.
  rw -Hlen1 -Hn' subst_saturate_inst in Ht1.
  have Hred2 := redp_mkApps_f _ _ ts2 Ht1.
  apply: aar_fix_over Hne Hd Hbody Hnth Hctor Heq Hlen1 Hne2 Hb1ar _.
  exact: (IHapp.1 _ _ (fun _ => false) d0 Hd1 (dargs_Forall2 _ _ _ Hvs2)
    (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H))
    (wt_redp _ _ Hwt' Hred2)).
- (* application of a cofixpoint *)
  move=> ρ defs i args vs ty bd ids b Hne Hd Hb Hl; split; move=> *.
    exact: aar_cofix Hne Hd Hb Hl.
  exact: aar_cofix Hne Hd Hb Hl.
- (* forcing a value that is not a cofixpoint *)
  move=> v Hv *; exact: far_done.
- (* forcing a cofixpoint: the body is well typed after [red_cofix_case] or
     [red_cofix_proj] (subject reduction), and so is the match or the
     projection of its value *)
  move=> ρ defs i args ty bd ids b v w Hd Hbody Hlen Hb1 IHb Hf IHf t Hden Hwt.
  have [ι [mfix' [narg [σ' [t0 [ts' [Et [Hunf [Hσ' [Hc0 [Hb Hall]]]]]]]]]]] :=
    cofix_unfold_gen Σ _ _ _ _ _ _ _ _ _ Hden Hd Hbody; subst t.
  have Hn' : #|ts'| = #|ids| by rw -(Forall2_length Hall).
  have Hρ' : inst_env Σ (List.rev args ++ cofix_env ρ defs) (List.rev ts' ++ σ') ι.
    by apply: inst_env_app Hσ'; apply: Forall2_rev.
  have Hc' : ι = None \/ closedn #|List.rev ts' ++ σ'| (mkApps (lift0 #|ids| t0) (rels #|ids|)).
    case: Hc0 => [->|Hc0]; [by left|right]; rw length_app List.length_rev Hn'; exact: closedn_lift_rels.
  have E : subst (List.rev ts' ++ σ') 0 (inst_term ι (mkApps (lift0 #|ids| t0) (rels #|ids|))) =
           mkApps (subst σ' 0 (inst_term ι t0)) ts' by rw -Hn' subst_saturate_inst.
  have [Hws Hnext] : wt (mkApps (subst σ' 0 (inst_term ι t0)) ts') /\
      forall t1, Σ ;;; Γ |- mkApps (subst σ' 0 (inst_term ι t0)) ts' ⇝p* t1 ->
        (exists ci p brs, wt (tCase ci p t1 brs)) \/ (exists p, wt (tProj p t1)).
  { case: Hwt => [[ci [p [brs Hwt]]]|[p Hwt]].
    - have Hstep : Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix' i) ts') brs ⇝
                     tCase ci p (mkApps (subst σ' 0 (inst_term ι t0)) ts') brs by exact: red_cofix_case Hunf.
      pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt (sq (red1_red _ _ _ _ Hstep))) as Hwt1.
      split; first exact: (welltyped_case_scrut _ wfΣ _ HPT _ _ _ _ Hwt1).
      move=> t1 Ht1; left; exists ci, p, brs.
      exact: wt_redp _ _ Hwt1 (redp_case_c _ _ _ _ _ Ht1).
    - have Hstep : Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix' i) ts') ⇝
                     tProj p (mkApps (subst σ' 0 (inst_term ι t0)) ts') by exact: red_cofix_proj Hunf.
      pose proof (welltyped_red _ wfΣ _ HPT _ _ Hwt (sq (red1_red _ _ _ _ Hstep))) as Hwt1.
      split; first exact: (welltyped_proj_scrut _ wfΣ _ HPT _ _ Hwt1).
      move=> t1 Ht1; right; exists p.
      exact: wt_redp _ _ Hwt1 (redp_proj_c _ _ _ Ht1). }
  rw -E in Hws.
  have [t1 [[Ht1] Hd1]] := S1 _ _ _ Hb1 _ _ _ Hb Hρ' Hc' Hws.
  rw E in Ht1.
  apply: far_cofix Hd Hbody Hlen (IHb _ _ _ Hb Hρ' Hc' Hws) _.
  exact: IHf _ Hd1 (Hnext _ Ht1).
Qed.

(** [eval_wt_ar_all] in every instance, as [eval_sound_inst_all]
    (Denote.v). *)
Lemma eval_wt_ar_inst_all :
  (forall ρ l v, eval ρ l v ->
     forall ι t σ, otr t l -> inst_env Σ ρ σ ι -> (ι = None \/ closedn #|σ| t) ->
     wt (subst σ 0 (inst_term ι t)) -> eval_ar ρ l v) /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ι ts σ m, margs Σ m ts ls -> inst_env Σ ρ σ ι ->
     (ι = None \/ forallb (closedn #|σ|) ts) ->
     Forall wt (map (subst σ 0 ∘ inst_term ι) ts) -> eval_args_ar ρ ls vs) /\
  (forall f vs v, apply f vs v ->
     forall t ts D d, denote Σ f t -> dargs Σ D vs ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote Σ (Vint (tag_int 0)) d) -> wt (mkApps t ts) -> apply_ar f vs v) /\
  (forall v w, Eval.force (ccode Σ) v w ->
     forall t, denote Σ v t ->
     (exists ci p brs, wt (tCase ci p t brs)) \/ (exists p, wt (tProj p t)) ->
     force_ar (ccode Σ) v w).
Proof.
have [E1 [E2 [E3 E4]]] := eval_wt_ar_gen.
split; first exact: E1.
split; first exact: E2.
split; last exact: E4.
move=> f vs v H; exact: (E3 _ _ _ H).1.
Qed.

Lemma eval_wt_ar_all :
  (forall ρ l v, eval ρ l v ->
     forall t σ, otr t l -> Forall2 (denote Σ) ρ σ -> wt (subst σ 0 t) -> eval_ar ρ l v) /\
  (forall ρ ls vs, eval_args ρ ls vs ->
     forall ts σ m, margs Σ m ts ls -> Forall2 (denote Σ) ρ σ ->
     Forall wt (map (subst σ 0) ts) -> eval_args_ar ρ ls vs) /\
  (forall f vs v, apply f vs v ->
     forall t ts D d, denote Σ f t -> dargs Σ D vs ts -> (forall i, D i -> vdead f i) ->
     (forall i, D i -> denote Σ (Vint (tag_int 0)) d) -> wt (mkApps t ts) -> apply_ar f vs v) /\
  (forall v w, Eval.force (ccode Σ) v w ->
     forall t, denote Σ v t ->
     (exists ci p brs, wt (tCase ci p t brs)) \/ (exists p, wt (tProj p t)) ->
     force_ar (ccode Σ) v w).
Proof.
have [E1 [E2 [E3 E4]]] := eval_wt_ar_inst_all.
split; first by move=> ρ l v H t σ Ho Hρ; exact: E1 H None t σ Ho Hρ (or_introl erefl).
split; first by move=> ρ ls vs H ts σ m Hm Hρ; exact: E2 H None ts σ m Hm Hρ (or_introl erefl).
by split.
Qed.

Lemma eval_wt_ar ρ l v t σ :
  eval ρ l v -> otr t l -> Forall2 (denote Σ) ρ σ -> wt (subst σ 0 t) -> eval_ar ρ l v.
Proof. move=> He; exact: eval_wt_ar_all.1 _ _ _ He t σ. Qed.

Lemma apply_wt_ar f vs v t ts :
  apply f vs v -> denote Σ f t -> Forall2 (denote Σ) vs ts -> wt (mkApps t ts) -> apply_ar f vs v.
Proof.
move=> Ha Hf Hvs; exact: eval_wt_ar_all.2.2.1 _ _ _ Ha t ts (fun _ => false) (tRel 0) Hf
  (dargs_Forall2 _ _ _ Hvs) (fun _ H => ltac:(discriminate H)) (fun _ H => ltac:(discriminate H)).
Qed.

End WtAr.

(** ** Free variables as levels *)

Fixpoint levels_lt (k : nat) (v : value) : bool :=
  match v with
  | Vclos ρ _ _ => forallb (levels_lt k) ρ
  | Vint _ => true
  | Vblock _ vs => forallb (levels_lt k) vs
  | Vaccu a vs => atom_levels_lt k a && forallb (levels_lt k) vs
  | Vfix ρ _ _ args => forallb (levels_lt k) ρ && forallb (levels_lt k) args
  | Vcofix ρ _ _ args => forallb (levels_lt k) ρ && forallb (levels_lt k) args
  | Vuinst _ => true
  | Varr es d => forallb (levels_lt k) es && levels_lt k d
  end
with atom_levels_lt (k : nat) (a : atom) : bool :=
  match a with
  | Arel l => l <? k
  | Aswitch acc _ ρ _ _ => levels_lt k acc && forallb (levels_lt k) ρ
  | Asort _ | Aind _ | Aconst _ => true
  | Afix acc ρ _ _ args =>
    levels_lt k acc && forallb (levels_lt k) ρ && forallb (levels_lt k) args
  | Aproj _ acc => levels_lt k acc
  end.

Lemma levels_lt_mono_all k k' : k <= k' ->
  (forall v, levels_lt k v -> levels_lt k' v) /\
  (forall a, atom_levels_lt k a -> atom_levels_lt k' a).
Proof.
move=> Hk; apply: value_atom_ind => //=.
- by move=> ρ n b; apply: forallb_impl_Forall.
- by move=> tag vs; apply: forallb_impl_Forall.
- by move=> a vs Ha H /andP [/Ha -> /(forallb_impl_Forall _ _ _ H)].
- move=> ρ defs i args H1 H2 /andP [/(forallb_impl_Forall _ _ _ H1) ->].
  exact: forallb_impl_Forall.
- move=> ρ defs i args H1 H2 /andP [/(forallb_impl_Forall _ _ _ H1) ->].
  exact: forallb_impl_Forall.
- by move=> es d H Hd /andP [/(forallb_impl_Forall _ _ _ H) -> /Hd].
- move=> n /Nat.ltb_spec0 H; apply/Nat.ltb_spec0; lia.
- by move=> acc ci ρ pt brs Hacc H /andP [/Hacc -> /(forallb_impl_Forall _ _ _ H)].
- move=> acc ρ defs i args Hacc H1 H2 /andP [/andP [/Hacc -> /(forallb_impl_Forall _ _ _ H1) ->]].
  exact: forallb_impl_Forall.
Qed.

Lemma levels_lt_mono k k' v : k <= k' -> levels_lt k v -> levels_lt k' v.
Proof. by move=> Hk; apply: (levels_lt_mono_all k k' Hk).1. Qed.

Lemma levels_sconst k c : levels_lt k (value_of_sconst c).
Proof.
elim/sconst_ind_all: c => //= tag args IH.
by rw forallb_map; apply: (Forall_and_forallb _ _ _ _ IH IH) => x H _.
Qed.

Lemma levels_fix_env k ρ defs :
  forallb (levels_lt k) ρ -> forallb (levels_lt k) (fix_env ρ defs).
Proof. by move=> Hρ; rw /fix_env forallb_app Hρ andbT; apply: forallb_fix_vals => j /=; rw Hρ. Qed.

Lemma levels_cofix_env k ρ defs :
  forallb (levels_lt k) ρ -> forallb (levels_lt k) (cofix_env ρ defs).
Proof.
by move=> Hρ; rw /cofix_env forallb_app Hρ andbT; apply: forallb_cofix_vals => j /=; rw Hρ.
Qed.

Lemma arr_eval_levels k op vs r :
  forallb (levels_lt k) vs -> arr_eval val_int val_arr op vs = Some r ->
  levels_lt k (value_of_arr_res r).
Proof using. exact: arr_eval_pres. Qed.

Section EvalLevels.
Context {G : ctable}.
#[local] Abbreviation eval := (eval G).
#[local] Abbreviation eval_args := (eval_args G).
#[local] Abbreviation apply := (apply G).
#[local] Abbreviation force := (force G).

Lemma eval_levels_all k :
  (forall ρ l v, eval ρ l v -> forallb (levels_lt k) ρ -> levels_lt k v) /\
  (forall ρ ls vs, eval_args ρ ls vs -> forallb (levels_lt k) ρ -> forallb (levels_lt k) vs) /\
  (forall g vs v, apply g vs v -> levels_lt k g -> forallb (levels_lt k) vs -> levels_lt k v) /\
  (forall v w, force v w -> levels_lt k v -> levels_lt k w).
Proof.
apply: eval_apply_mut => //=.
- move=> ρ n v E H; exact: nth_error_forallb E H.
- move=> ρ f args vf vs v _ IHa _ IHf _ IHap H; exact: IHap (IHf H) (IHa H).
- move=> ρ ci pt sc brs tag vs ids b v _ IHsc _ _ _ IHb H.
  by apply: IHb; rw forallb_app forallb_rev (IHsc H) H.
- by move=> ρ ci pt sc brs a args _ IHsc H; rw (IHsc H) H.
- by move=> ρ dom codom vd vc _ IHd _ IHc H; rw (IHd H) (IHc H).
- by move=> ρ na d b vd v _ IHd _ IHb H; apply: IHb; rw /= (IHd H) H.
- by move=> ρ c _; apply: levels_sconst.
- by move=> ρ init defs ->.
- move=> ρ p c tag vs v _ IHc Hn H; exact: nth_error_forallb Hn (IHc H).
- by move=> ρ p c a args _ IHc H; rw /= andbT (IHc H).
- by move=> ρ init defs ->.
- move=> ρ ci pt sc brs ρc defs i args tag vs ids b v _ IHsc _ IHf _ _ _ IHb H.
  by apply: IHb; rw forallb_app forallb_rev (IHf (IHsc H)) H.
- by move=> ρ ci pt sc brs ρc defs i args a aargs _ IHsc _ IHf H; rw (IHf (IHsc H)) H.
- move=> ρ p c ρc defs i args tag vs v _ IHc _ IHf Hn H.
  exact: nth_error_forallb Hn (IHf (IHc H)).
- by move=> ρ p c ρc defs i args a aargs _ IHc _ IHf H; rw /= andbT (IHf (IHc H)).
- by move=> ρ kn m b v _ _ IH _; apply: IH.
- by move=> ρ kn u m b vf u' v _ _ _ IHf _ _ IHa H; apply: (IHa (IHf erefl)).
- by move=> ρ kn op args xs [i|[]|[]|[]|[]].
- by move=> ρ args def vs vd _ IHa _ IHd H; rw (IHa H) (IHd H).
- by move=> ρ kn u op p args vs r _ IHa _ Hr H; apply: arr_eval_levels (IHa H) Hr.
- by move=> ρ kn u u' op p args vp vs _ IHp _ IHa _ _ _ _ H; rw (IHp H) (IHa H).
- by move=> ρ l ls v vs _ IHl _ IHls H; rw (IHl H) (IHls H).
- move=> ρ n b vs v _ _ _ IH H1 H2; apply: IH; by rw forallb_app forallb_rev H1 H2.
- move=> ρ n b vs _ _ H1 H2; by rw forallb_app forallb_rev H1 H2.
- move=> ρ n b vs1 vs2 v1 v _ _ _ _ IH1 _ IH2 H1; rw forallb_app => /andP [H2 H3].
  apply: IH2 => //; apply: IH1; by rw forallb_app forallb_rev H1 H2.
- by move=> a args vs _ /andP [-> H1] H2; rw forallb_app H1 H2.
- by move=> ρ defs i args vs d _ _ _ /andP [-> H1] H2; rw forallb_app H1 H2.
- move=> ρ defs i args vs d a aargs _ _ Hnth /andP [Hρ H1] H2.
  have Hall : forallb (levels_lt k) (args ++ vs) by rw forallb_app H1 H2.
  have /= /andP [-> ->] := nth_error_forallb Hnth Hall.
  by rw Hρ forallb_firstn ?forallb_skipn.
- move=> ρ defs i args vs d ids b vr v _ _ _ _ _ _ _ IH /andP [Hρ H1] H2; apply: IH.
  by rw forallb_app forallb_rev forallb_app H1 H2 levels_fix_env.
- move=> ρ defs i args vs d ids b vr _ _ _ _ _ _ /andP [Hρ H1] H2.
  by rw /= forallb_app forallb_rev forallb_app H1 H2 levels_fix_env.
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v _ _ _ _ _ E _ _ _ IH1 _ IH2 /andP [Hρ H1] H2.
  have : forallb (levels_lt k) (args ++ vs) by rw forallb_app H1 H2.
  rw E forallb_app => /andP [H3 H4].
  by apply: IH2 => //; apply: IH1; rw forallb_app forallb_rev H3 levels_fix_env.
- by move=> ρ defs i args vs ty bd ids b _ _ _ _ /andP [-> H1] H2; rw forallb_app H1 H2.
- move=> ρ defs i args ty bd ids b v w _ _ _ _ IH _ IHf /andP [Hρ H1]; apply: IHf; apply: IH.
  by rw forallb_app forallb_rev H1 levels_cofix_env.
Qed.

Lemma eval_levels k ρ l v :
  eval ρ l v -> forallb (levels_lt k) ρ -> levels_lt k v.
Proof. exact: (eval_levels_all k).1. Qed.

Lemma apply_levels k g vs v :
  apply g vs v -> levels_lt k g -> forallb (levels_lt k) vs -> levels_lt k v.
Proof. exact: (eval_levels_all k).2.2.1. Qed.

Lemma force_levels k v w : force v w -> levels_lt k v -> levels_lt k w.
Proof. exact: (eval_levels_all k).2.2.2. Qed.

End EvalLevels.

(** ** Determinism of evaluation *)

Ltac det_step :=
  match goal with
  | H1 : ?x = Some ?a, H2 : ?x = Some ?b |- _ =>
      rw H1 in H2; injection H2; clear H2; intros; subst
  | IH : forall v', Eval.eval ?G ?ρ ?l v' -> _ = v', H : Eval.eval ?G ?ρ ?l _ |- _ =>
      let E := fresh in have E := IH _ H; clear H; try discriminate E;
      try (injection E; clear E; intros); subst
  | IH : forall vs', Eval.eval_args ?G ?ρ ?l vs' -> _ = vs', H : Eval.eval_args ?G ?ρ ?l _ |- _ =>
      let E := fresh in have E := IH _ H; clear H; subst
  | IH : forall v', Eval.apply ?G ?g ?vs v' -> _ = v', H : Eval.apply ?G ?g ?vs _ |- _ =>
      let E := fresh in have E := IH _ H; clear H; subst
  | IH : forall w', Eval.force ?G ?v w' -> _ = w', H : Eval.force ?G ?v _ |- _ =>
      let E := fresh in have E := IH _ H; clear H; try discriminate E;
      try (injection E; clear E; intros); subst
  end.

Section EvalDet.
Context {G : ctable}.
#[local] Abbreviation eval := (eval G).
#[local] Abbreviation eval_args := (eval_args G).
#[local] Abbreviation apply := (apply G).

Lemma apply_clos_inv ρ n b vs v : apply (Vclos ρ n b) vs v ->
  (vs <> [] /\ #|vs| = n /\ eval (List.rev vs ++ ρ) b v) \/
  (vs <> [] /\ #|vs| < n /\ v = Vclos (List.rev vs ++ ρ) (n - #|vs|) b) \/
  (exists vs1 vs2 v1, vs = vs1 ++ vs2 /\ vs1 <> [] /\ #|vs1| = n /\ vs2 <> [] /\
     eval (List.rev vs1 ++ ρ) b v1 /\ apply v1 vs2 v).
Proof.
inversion 1; subst; [by left | by right; left | right; right].
by exists vs1, vs2, v1.
Qed.

Lemma apply_fix_inv ρ defs i args vs v : apply (Vfix ρ defs i args) vs v ->
  exists d, nth_error defs i = Some d /\
  ((#|args ++ vs| <= lf_rarg d /\ v = Vfix ρ defs i (args ++ vs)) \/
   (exists a aargs, nth_error (args ++ vs) (lf_rarg d) = Some (Vaccu a aargs) /\
      v = Vaccu (Afix (Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
                (skipn (S (lf_rarg d)) (args ++ vs))) \/
   (exists ids b vr, decompose_Llam (lf_body d) = (ids, b) /\ nth_error (args ++ vs) (lf_rarg d) = Some vr /\
      is_ctor_value vr /\
      ((#|args ++ vs| = #|ids| /\ eval (List.rev (args ++ vs) ++ fix_env ρ defs) b v) \/
       (#|args ++ vs| < #|ids| /\
          v = Vclos (List.rev (args ++ vs) ++ fix_env ρ defs) (#|ids| - #|args ++ vs|) b) \/
       (exists vs1 vs2 v1, args ++ vs = vs1 ++ vs2 /\ #|vs1| = #|ids| /\ vs2 <> [] /\
          eval (List.rev vs1 ++ fix_env ρ defs) b v1 /\ apply v1 vs2 v)))).
Proof.
inversion 1; subst; eexists; (split; first by eassumption).
- by left; split.
- by right; left; do 2 eexists; split; [eassumption | reflexivity].
- right; right; do 3 eexists; do 3 (split; first by eassumption).
  by left; split.
- right; right; do 3 eexists; do 3 (split; first by eassumption).
  by right; left; split.
- right; right; do 3 eexists; do 3 (split; first by eassumption).
  right; right; do 3 eexists; do 4 (split; first by eassumption); eassumption.
Qed.

Lemma forallb_imm_int xs : forallb is_imm (map Vint xs).
Proof. by elim: xs. Qed.

Lemma eval_det_all :
  (forall ρ l v, eval ρ l v -> forall v', eval ρ l v' -> v = v') /\
  (forall ρ ls vs, eval_args ρ ls vs -> forall vs', eval_args ρ ls vs' -> vs = vs') /\
  (forall g vs v, apply g vs v -> forall v', apply g vs v' -> v = v') /\
  (forall v w, Eval.force G v w -> forall w', Eval.force G v w' -> w = w').
Proof.
apply: eval_apply_mut.
all: try by intros; match goal with H : _ |- _ => inversion H; subst end;
       repeat det_step; congruence.
- (* a sort, closed in the current instance *)
  move=> ρ s Hs v' Hv; inversion Hv; subst => //.
  by move: Hs; rw /is_closed_sort; match goal with H : cur_inst _ = Some _ |- _ => rw H end; congruence.
- (* a sort, applied to the current instance *)
  move=> ρ s ι Hi Hs v' Hv; inversion Hv; subst; last congruence.
  by move: H1; rw Hi /= Hs.
- (* primitive operation on integers *)
  move=> ρ kn op args xs r _ IH Hr v' Hv; inversion Hv as [| | | | | | | | | | | | | | | | | | | | | | | | | | | | |
    ? ? ? ? ys r' Hys Hr' | ? ? ? ? vs Hvs Hi _ | | |]; subst.
  + by have /map_Vint_inj E := IH _ Hys; subst; congruence.
  + by have E := IH _ Hvs; subst; rw forallb_imm_int in Hi.
- (* fallback *)
  move=> ρ kn op args vs _ IH Hi Hg v' Hv; inversion Hv as [| | | | | | | | | | | | | | | | | | | | | | | | | | | | |
    ? ? ? ? ys r' Hys Hr' | ? ? ? ? vs' Hvs _ _ | | |]; subst.
  + by have E := IH _ Hys; subst; rw forallb_imm_int in Hi.
  + by have E := IH _ Hvs; subst.
- move=> ρ kn u op p args vs r _ IH Hc Hr v' Hv; inversion Hv; subst.
  + match goal with H : eval_args _ _ _ |- _ => have E := IH _ H end; subst; congruence.
  + match goal with H : eval_args _ _ _ |- _ => have E := IH _ H end; subst.
    match goal with H : is_true (existsb _ _) |- _ => by rw H in Hc end.
- move=> ρ kn u u' op p args vp vs _ IHp _ IH Hc Hne Hg Hu v' Hv; inversion Hv; subst.
  + match goal with H : eval_args _ _ _ |- _ => have E := IH _ H end; subst.
    match goal with H : is_true (~~ existsb _ _) |- _ => by rw Hc in H end.
  + match goal with H : eval_args _ _ _ |- _ => have E := IH _ H end.
    match goal with H : eval _ _ _ |- _ => have Ep := IHp _ H end; subst; congruence.
- move=> ρ n b vs v Hne Hlen _ IH v' /apply_clos_inv [[_ [_ H]]|[[_ [H _]]|[vs1 [vs2 [v1 [E [_ [H1 [H2 _]]]]]]]]].
  + exact: IH.
  + lia.
  + move: Hlen; rw E length_app -H1; case: (vs2) H2 => //= *; lia.
- move=> ρ n b vs Hne Hlt v' /apply_clos_inv [[_ [H _]]|[[_ [_ ->]] //|[vs1 [vs2 [v1 [E [_ [H1 _]]]]]]]].
  + lia.
  + move: Hlt; rw E length_app; lia.
- move=> ρ n b vs1 vs2 v1 v Hne1 Hlen Hne2 _ IH1 _ IH2 v'
    /apply_clos_inv [[_ [H _]]|[[_ [H _]]|[vs1' [vs2' [v1' [E [_ [H1 [H2 [H3 H4]]]]]]]]]].
  + move: H; rw length_app; case: (vs2) Hne2 {IH2} => //= *; lia.
  + move: H; rw length_app; lia.
  + have [E1 E2] := app_inj_length_l _ _ _ _ E ltac:(by rw H1).
    subst; have E3 := IH1 _ H3; subst; exact: IH2.
- move=> ρ defs i args vs d _ Hd Hle v' /apply_fix_inv [d' [Hd' H]].
  move: Hd'; rw Hd => -[?]; subst d'.
  case: H => [[_ ->] //|[[a [aargs [Hn _]]]|[ids [b [vr [_ [Hn _]]]]]]].
  all: by have := nth_error_Some_length Hn; lia.
- move=> ρ defs i args vs d a aargs _ Hd Hnth v' /apply_fix_inv [d' [Hd' H]].
  move: Hd'; rw Hd => -[?]; subst d'.
  case: H => [[Hle _]|[[a' [aargs' [Hn ->]]]|[ids [b [vr [_ [Hn [Hc _]]]]]]]].
  + by have := nth_error_Some_length Hnth; lia.
  + by move: Hn; rw Hnth => -[-> ->].
  + by move: Hn Hc; rw Hnth => -[<-].
- move=> ρ defs i args vs d ids b vr v _ Hd Hb Hnth Hc Hlen _ IH v' /apply_fix_inv [d' [Hd' H]].
  move: Hd'; rw Hd => -[?]; subst d'.
  case: H => [[Hle _]|[[a' [aargs' [Hn _]]]|[ids' [b' [vr' [Hb' [_ [_ H]]]]]]]].
  + by have := nth_error_Some_length Hnth; lia.
  + by move: Hn Hc; rw Hnth => -[->].
  + move: Hb'; rw Hb => -[? ?]; subst ids' b'.
    case: H => [[_ H]|[[H _]|[vs1 [vs2 [v1 [E [H1 [H2 _]]]]]]]].
    * exact: IH.
    * lia.
    * move: Hlen; rw E length_app H1; case: (vs2) H2 => //= *; lia.
- move=> ρ defs i args vs d ids b vr _ Hd Hb Hnth Hc Hlt v' /apply_fix_inv [d' [Hd' H]].
  move: Hd'; rw Hd => -[?]; subst d'.
  case: H => [[Hle _]|[[a' [aargs' [Hn _]]]|[ids' [b' [vr' [Hb' [_ [_ H]]]]]]]].
  + by have := nth_error_Some_length Hnth; lia.
  + by move: Hn Hc; rw Hnth => -[->].
  + move: Hb'; rw Hb => -[? ?]; subst ids' b'.
    case: H => [[H _]|[[_ ->] //|[vs1 [vs2 [v1 [E [H1 _]]]]]]].
    * lia.
    * move: Hlt; rw E length_app H1; lia.
- move=> ρ defs i args vs vs1 vs2 d ids b vr v1 v _ Hd Hb Hnth Hc E Hlen Hne2 _ IH1 _ IH2 v'
    /apply_fix_inv [d' [Hd' H]].
  move: Hd'; rw Hd => -[?]; subst d'.
  case: H => [[Hle _]|[[a' [aargs' [Hn _]]]|[ids' [b' [vr' [Hb' [_ [_ H]]]]]]]].
  + by have := nth_error_Some_length Hnth; lia.
  + by move: Hn Hc; rw Hnth => -[->].
  + move: Hb'; rw Hb => -[? ?]; subst ids' b'.
    case: H => [[H _]|[[H _]|[vs1' [vs2' [v1' [E' [H1 [_ [H3 H4]]]]]]]]].
    * move: H; rw E length_app Hlen; case: (vs2) Hne2 {IH2 E} => //= *; lia.
    * move: H; rw E length_app; lia.
    * rw E in E'; have [E1 E2] := app_inj_length_l _ _ _ _ E' ltac:(by rw Hlen H1).
      subst; have E3 := IH1 _ H3; subst; exact: IH2.
- move=> v Hv w' H; inversion H; subst => //.
- move=> ρ defs i args ty bd ids b v w Hd Hb Hlen _ IH _ IHf w' H.
  inversion H as [? Hc|? ? ? ? ty' bd' ids' b' v0 ? Hd' Hb' Hlen' Hev Hf']; subst; first by move: Hc.
  move: Hd'; rw Hd => -[? ?]; subst ty' bd'.
  move: Hb'; rw Hb => -[? ?]; subst ids' b'.
  by have ? := IH _ Hev; subst v0; exact: IHf.
Qed.

Lemma eval_det ρ l v v' : eval ρ l v -> eval ρ l v' -> v = v'.
Proof. move=> H; exact: (eval_det_all.1 _ _ _ H). Qed.

Lemma apply_det g vs v v' : apply g vs v -> apply g vs v' -> v = v'.
Proof. move=> H; exact: (eval_det_all.2.2.1 _ _ _ H). Qed.

Lemma force_det v w w' : Eval.force G v w -> Eval.force G v w' -> w = w'.
Proof. move=> H; exact: (eval_det_all.2.2.2 _ _ H). Qed.

End EvalDet.

(** ** Lifting a denotation *)

Lemma closedL_expand_body K tag a : 0 < a -> closedL K (expand_body tag a) -> a <= K.
Proof.
case: a => [|a] //= H0; first lia.
case/andP => /Nat.ltb_spec0 H _; lia.
Qed.

Lemma map_liftL_closed n k l : forallb (closedL k) l -> map (liftL n k) l = l.
Proof. by elim: l => //= x l IH /andP [H /IH ->]; rw (liftL_closed _ k). Qed.

Lemma liftL_brs_closed n k bs :
  forallb (fun '(ids, b) => closedL (k + #|ids|) b) bs -> liftL_brs n k bs = bs.
Proof.
elim: bs => //= -[ids b] bs IH /andP [H /IH] /=.
rw /liftL_brs => ->; by rw (liftL_closed _ (k + #|ids|)).
Qed.

(** ** Code of a lifted term *)

Local Open Scope sigma_scope.

(** [σ] is the identity on the variables below [k], under any number of
    binders. *)
Definition idk (k : nat) (σ : nat -> term) : Prop :=
  forall m i, i < m + k -> (⇑^m σ) i = tRel i.

Lemma idk_up n k σ : idk k σ -> idk (n + k) (⇑^n σ).
Proof. by move=> H m i Hi; rw -Upn_Upn; apply: H; lia. Qed.

Lemma idk_lift j k : idk k (ren (lift_renaming j k)).
Proof.
move=> m i Hi; rw Upn_ren /ren shiftn_lift_renaming /lift_renaming.
by case: Nat.leb_spec => //; lia.
Qed.

Lemma closedL_mkLlam_inv k ns lt : closedL k (mkLlam ns lt) -> closedL (k + #|ns|) lt.
Proof.
case: ns => [|na ns] /=; first by rw Nat.add_0_r.
case: lt => //= ns' b; rw length_app /=.
by rw (_ : k + S (#|ns| + #|ns'|) = k + S #|ns| + #|ns'|); first lia.
Qed.

Section OtrClosed.
Context (Σ : global_env).

(** Code scoped by [k] is code for the instance of its term by any
    substitution that is the identity below [k]. *)
Lemma otr_inst_closed l : forall k σ t, idk k σ -> closedL k l -> otr Σ t l -> otr Σ (inst σ t) l.
Proof.
elim/lambda_ind_otr: l.
- move=> n k σ t Hσ /= /Nat.ltb_spec0 Hn H; apply: otr_Lrel_inst H _.
  by have := Hσ 0 n Hn; rw (Upn_0 σ n) => ->; apply: o_rel.
- move=> ns b IH k σ t Hσ /= Hb H; apply: otr_Llam_inst H _ => T HT.
  apply: (IH (#|ns| + k) _ T (idk_up _ _ _ Hσ)) HT.
  by rw Nat.add_comm.
- move=> f args IHf IHa k σ t Hσ /= /andP [Hf Ha] H.
  have IHa' : Forall (fun a => forall T, otr Σ T a -> otr Σ (inst σ T) a) args.
    by apply: (forallb_Forall_and _ _ _ _ IHa Ha) => a Ha' Hc T HT; exact: Ha' k σ T Hσ Hc HT.
  case/otr_Lapp_inv_gen: H => [[h [targs [Hr [Hne [Hh Hargs]]]]]|
    [kn [kn' [uc [m [lb [targs [Hr [Ef [Hs [Ec [Hne [Hlen Hm]]]]]]]]]]]]].
  + apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps.
    apply: o_app; [by move=> E; apply: Hne; case: (targs) E | exact: IHf k σ h Hσ Hf Hh |].
    by rw -(map_id args); apply: Forall2_map_Forall Hargs _.
  + subst f; apply: o_red (sred_inst _ σ _ _ Hr) _; rw inst_mkApps /=.
    apply: o_mask (sred_inst _ σ _ _ Hs) Ec _ _ _; first by case: (targs) Hne.
    * by rw length_map.
    * move=> i a l; rw nth_error_map.
      case Ea: (nth_error targs i) => [a0|] //= [<-] El.
      case: (Hm i a0 l Ea El) => [Hol|Hd]; last by right.
      left; move/Forall_forall: IHa'; apply => //; exact: nth_error_In El.
- by move=> tag k σ t _ _; apply: otr_Lint_inst.
- move=> tag args IHa k σ t Hσ /= Ha H.
  rw -(map_id args); apply: otr_Lmakeblock_inst H _.
  by apply: (forallb_Forall_and _ _ _ _ IHa Ha) => a Ha' Hc T HT; exact: Ha' k σ T Hσ Hc HT.
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs k σ t Hσ
    /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs] H.
  have E : Lcase ci pt sc (mk_lam_branches cs bs) =
           Lcase ci pt sc (mk_lam_branches (map ((fun _ x => x) 0) cs)
             (map (fun '(ids, b) => (ids, (fun _ x => x) #|ids| b)) bs)).
    rw map_id; do 3 f_equal; rw -{1}(map_id bs); apply: map_ext => -[ids b] //.
  rw E; apply: (otr_Lcase_inst _ _ _ _ _ _ _ _ _ (fun _ x => x) H).
  + move=> ns lt T Ept HT; exists lt; split => //.
    apply: (IHpt _ _ Ept (#|ns| + k) _ T (idk_up _ _ _ Hσ)) HT.
    by rw Nat.add_comm; apply: closedL_mkLlam_inv; rw -Ept.
  + by move=> T HT; exact: IHsc k σ T Hσ Hsc HT.
  + by apply: (forallb_Forall_and _ _ _ _ IHcs Hcs) => a Ha' Hc T HT; exact: Ha' k σ T Hσ Hc HT.
  + apply: (forallb_Forall_and _ _ _ _ IHbs Hbs) => -[ids b] /= Ha' Hc T HT.
    by apply: (Ha' (#|ids| + k) _ T (idk_up _ _ _ Hσ)) HT; rw Nat.add_comm.
- by move=> so k σ t _ _; apply: otr_Lsort_inst.
- by move=> ind uind k σ t _ _; apply: otr_Lind_inst.
- move=> d c IHd IHc IHb k σ t Hσ /= /andP [Hd Hc]
    /otr_Lprod_inv_body [na [A [B [ns [b [Hr [HA [Ec [Hn [HBl HB]]]]]]]]]]; subst c.
  apply: o_red (sred_inst _ σ _ _ Hr) _; rw /=.
  apply: o_prod => //; first exact: IHd k σ A Hσ Hd HA.
    exact: lam_like_inst.
  have := IHb _ _ erefl (#|ns| + k) _ _ (idk_up _ _ _ Hσ) ltac:(by rw Nat.add_comm) HB.
  have E : inst (⇑^#|ns| σ) (mkApps (lift0 (#|ns| - 1) B) (rels (#|ns| - 1))) =
           mkApps (lift0 (#|ns| - 1) (inst (up 1 σ) B)) (rels (#|ns| - 1)).
    rw mkApps_lift_inst; apply: inst_ext => i.
    rw (Upn_ext (#|ns| - 1) _ _ (@up_Upn 1 σ) i) -Upn_Upn.
    by rw (_ : #|ns| - 1 + 1 = #|ns|) //; lia.
  by rw E.
- move=> na d b IHd IHb k σ t Hσ /= /andP [Hd Hb] H.
  have [a [u [Ha [Hu [_ Hlet]]]]] := otr_Llet_dec σ _ _ _ _ H.
  apply: (Hlet []); first exact: IHd k σ a Hσ Hd Ha.
  by rw /= -inst_Upn1; apply: (IHb (1 + k) _ u (idk_up 1 _ _ Hσ)) Hu.
- by move=> c k σ t _ _; apply: otr_Lval_inst.
- move=> init defs IH k σ t Hσ /= Hc H.
  apply: otr_Lfix_inst_id H _.
  apply: (forallb_Forall_and _ _ _ _ IH Hc) => -[r ty bd] /= [Ht Hb] /andP [Hct Hcb].
  split => T HT; first exact: Ht k σ T Hσ Hct HT.
  apply: (Hb (#|defs| + k) _ T (idk_up _ _ _ Hσ)) HT.
  by rw Nat.add_comm.
- move=> p c IHc k σ t Hσ /= Hc H.
  exact: (otr_Lproj_inst σ t p c id H (fun T HT => IHc k σ T Hσ Hc HT)).
- move=> init defs IH k σ t Hσ /= Hc H.
  apply: otr_Lcofix_inst_id H _.
  apply: (forallb_Forall_and _ _ _ _ IH Hc) => -[ty bd] /= [Ht Hb] /andP [Hct Hcb].
  split => [T HT|ns x T E HT]; first exact: Ht k σ T Hσ Hct HT.
  apply: (Hb _ _ E (#|ns| + (#|defs| + k)) _ T (idk_up _ _ _ (idk_up _ _ _ Hσ))) HT.
  rw (_ : #|ns| + (#|defs| + k) = k + #|defs| + #|ns|); first lia.
  by apply: closedL_mkLlam_inv; rw -E.
- by move=> kn ukn k σ t _ _; apply: otr_Lconst_inst.
- by move=> i k σ t _ _; apply: otr_Luint_inst.
- move=> kn op args IHa k σ t Hσ /= Ha H.
  rw -(map_id args); apply: otr_Lprim_inst H _.
  by apply: (forallb_Forall_and _ _ _ _ IHa Ha) => a Ha' Hc T HT; exact: Ha' k σ T Hσ Hc HT.
- move=> args def IHa IHd k σ t Hσ /= /andP [Ha Hd] H.
  rw -(map_id args); apply: otr_Lparray_inst H _ _; last by move=> T HT; exact: IHd k σ T Hσ Hd HT.
  by apply: (forallb_Forall_and _ _ _ _ IHa Ha) => a Ha' Hc T HT; exact: Ha' k σ T Hσ Hc HT.
- move=> kn u op args IHa k σ t Hσ /= Ha H.
  rw -(map_id args); apply: otr_Lcamlprim_inst H _.
  by apply: (forallb_Forall_and _ _ _ _ IHa Ha) => a Ha' Hc T HT; exact: Ha' k σ T Hσ Hc HT.
Qed.

Lemma otr_lift j k t l : closedL k l -> otr Σ t l -> otr Σ (lift j k t) l.
Proof.
move=> Hc H; rw lift_rename rename_inst.
exact: otr_inst_closed (idk_lift j k) Hc H.
Qed.

(** The code of the functions of a block of fixpoints, scoped by [k] (and
    [m] recursive variables for the bodies), is code for the lifted block. *)
Lemma otr_defs_lift j k m mfix defs :
  otr_defs Σ mfix defs ->
  forallb (fun '(mk_lfixdef _ ty bd) => closedL k ty && closedL (k + m) bd) defs ->
  otr_defs Σ (map (map_def (lift j k) (lift j (m + k))) mfix) defs.
Proof.
rw /otr_defs; elim=> {mfix defs} [|d [r ty bd] mfix defs /= [Er [Ht Hb]] _ IH] /=.
  by constructor.
move=> /andP [/andP [Hct Hcb] Hcs]; constructor; last exact: IH.
split => //; split; first exact: otr_lift.
by apply: otr_lift Hb; rw Nat.add_comm.
Qed.

Lemma otr_cofix_defs_lift j k m mfix defs :
  otr_cofix_defs Σ mfix defs ->
  forallb (fun '(ty, bd) => closedL k ty && closedL (k + m) bd) defs ->
  otr_cofix_defs Σ (map (map_def (lift j k) (lift j (m + k))) mfix) defs.
Proof.
rw /otr_cofix_defs; elim=> {mfix defs} [|d [ty bd] mfix defs /=
  [Ht [[ns [x [E [Hn Hx]]]] Hok]] _ IH] /=.
  by constructor.
move=> /andP [/andP [Hct Hcb] Hcs]; constructor; last exact: IH.
split; first exact: otr_lift.
split; last by move: Hok; rw /cofix_rarg_ok /= prod_ind_lift prod_arity_lift.
exists ns, x; split => //; split; first by rw /= prod_arity_lift.
have Hcx : closedL (m + k + #|ns|) x.
  by rw (Nat.add_comm m k); apply: closedL_mkLlam_inv; rw -E.
have := otr_lift j _ _ _ Hcx Hx.
rw lift_mkApps map_lift_rels; first lia.
by rw /= (permute_lift (dbody d) j (m + k) #|ns| 0 (Nat.le_0_l _)).
Qed.

End OtrClosed.

Lemma lob_closed ctors brs lbs cs bs k :
  lambda_of_branches ctors brs (map Some lbs) = Some (cs, bs) ->
  closed_brs k (mk_lam_branches cs bs) ->
  Forall2 (fun br lb => closedL (k + #|bcontext br|) lb) brs lbs.
Proof.
elim: ctors brs lbs cs bs => [|cd ctors IH] [|br brs] [|lb lbs] cs bs //=;
  try by move=> _ _; constructor.
case: ifP => // /andP [_ /Nat.eqb_spec Hlen].
case E: (lambda_of_branches ctors brs (map Some lbs)) => [[cs' bs']|] //.
case: Nat.eqb_spec => Ha [<- <-] /andP [/= H1 H2].
- move: H1 => /andP [Hlb Hcs]; constructor; last by apply: (IH _ _ _ _ E); apply/andP.
  by rw Hlen Ha Nat.add_0_r.
- move: H2 => /andP [Hlb Hbs]; constructor; last by apply: (IH _ _ _ _ E); apply/andP.
  by move: Hlb; rw List.length_rev length_map.
Qed.

Lemma lob_map_ctx ctors f k brs lbs :
  lambda_of_branches ctors (map_branches_k f id k brs) lbs = lambda_of_branches ctors brs lbs.
Proof.
elim: ctors brs lbs => [|cd ctors IH] [|br brs] [|[lb|] lbs] //=.
by rw IH.
Qed.

Section DenoteLift.
Context (Σ : global_env) (n : nat).
Local Abbreviation r := (ren_val (Nat.add n)).

Lemma Forall2_denote_lift (l : list value) ts :
  Forall (fun v => forall t, denote Σ v t -> codeok v -> denote Σ (r v) (lift0 n t)) l ->
  Forall2 (denote Σ) l ts -> forallb codeok l ->
  Forall2 (denote Σ) (map r l) (map (lift0 n) ts).
Proof.
move=> HP H2; elim: H2 HP => //= v t l' ts' Hd _ IH HP /andP [Hc Hl].
inversion HP; subst; constructor; auto.
Qed.

Definition lift_ok (v : value) : Prop :=
  forall t, denote Σ v t -> codeok v -> denote Σ (r v) (lift0 n t).

Lemma lift_ok_arr es d : Forall lift_ok es -> lift_ok d -> lift_ok (Varr es d).
Proof.
move=> Hes Hd t Ht /= /andP [Hce Hcd]; inversion Ht as [| | | | | | | | | | | | | | | ? ? ts td u ty Hlen Hts Htd]; subst.
apply: den_arr; first by rw length_map.
  exact: Forall2_denote_lift Hes Hts Hce.
exact: Hd _ Htd Hcd.
Qed.

Lemma Forall_lift_ok (l : list value) :
  Forall (fun v => lift_ok v /\ match v with Vclos ρ _ _ => Forall lift_ok ρ | _ => True end) l ->
  Forall lift_ok l.
Proof. by move=> H; apply: (Forall_impl H) => x []. Qed.

Lemma denote_lift_all :
  (forall v t, denote Σ v t -> codeok v -> denote Σ (r v) (lift0 n t)) /\
  (forall a h, denote_atom Σ a h -> atom_codeok a ->
     denote_atom Σ (ren_atom (Nat.add n) a) (lift0 n h)).
Proof.
suff [H1 H2] : (forall v : value, lift_ok v /\
      match v with Vclos ρ _ _ => Forall lift_ok ρ | _ => True end) /\
    (forall (a : atom) (h : term), denote_atom (PT := PT) Σ a h -> atom_codeok a ->
       denote_atom (PT := PT) Σ (ren_atom (Nat.add n) a) (lift0 n h)).
  by split => // v; case: (H1 v).
apply: value_atom_ind.
- move=> ρ m b /Forall_lift_ok HP; split => // t Hd.
  inversion Hd as [? σ s ? ? Hρ Hm Hl Hb| | | | | | | |? u σ1 σ s ? ? Hρ Hs Hm Hl Hb Hcs| | | | | | |];
    subst => /= /andP [Hcρ Hcb].
  + have Hlen := Forall2_length Hρ.
    rw distr_lift_subst Nat.add_0_r; apply: den_clos => //.
      exact: Forall2_denote_lift.
      exact: lam_like_lift.
    have Hcb' : closedL (m + #|σ|) b by rw -Hlen.
    have := otr_lift Σ n (m + #|σ|) _ _ Hcb' Hb.
    rw lift_mkApps map_lift_rels; first lia.
    by rw (permute_lift s n #|σ| m 0 (Nat.le_0_l _)) (Nat.add_comm #|σ|).
  + move: HP Hcρ; rw map_app forallb_app => /Forall_app [HP _] /andP [Hcρ _].
    have := lift_subst_inst_closedn n 0 (Instance.of_level_instance u) 0 σ s.
    rw !Nat.add_0_r => -> //; apply: (den_clos_inst _ _ _ (map (lift0 n) σ1)) => //.
    * exact: Forall2_denote_lift.
    * exact: isubst_map.
    * by rw length_map.
- move=> tag; split => // t Hd; inversion Hd; subst => _ /=; last exact: den_uint.
  rw lift_mkApps /=; apply: den_int; eauto; by rw length_map.
- move=> tag vs HP; split => // t Hd.
  inversion Hd as [| |ind c u pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs
                  |vd A ρ σ m b na B0 HdA Hρ Hm HB0 Hb| | | | |
                  |vd A ρ u σ1 σ m b na B0 HdA Hρ Hs Hm HB0 Hb HcB| | | | | |]; subst => /= Hc.
  + rw lift_mkApps map_app /=; apply: den_block; eauto; rw ?length_map //.
    exact: Forall2_denote_lift (Forall_lift_ok _ HP) Hvs Hc.
  + inversion HP as [|? ? [HPd _] HP']; subst; inversion HP' as [|? ? [_ HPρ] _]; subst.
    move: Hc => /andP [Hcd /andP [/andP [Hcρ Hcb] _]].
    have Hlen := Forall2_length Hρ.
    have := distr_lift_subst_rec B0 σ n 1 0; rw !Nat.add_0_r => ->.
    apply: den_prod => //; first exact: HPd.
      exact: Forall2_denote_lift.
      exact: lam_like_lift.
    have Hcb' : closedL (m + #|σ|) b by rw -Hlen.
    have := otr_lift Σ n (m + #|σ|) _ _ Hcb' Hb.
    rw lift_mkApps map_lift_rels; first lia.
    rw (permute_lift B0 n (1 + #|σ|) (m - 1) 0 (Nat.le_0_l _)).
    by rw (_ : 1 + #|σ| + (m - 1) = m + #|σ|) //; lia.
  + inversion HP as [|? ? [HPd _] HP']; subst; inversion HP' as [|? ? [_ HPρ] _]; subst.
    move: Hc => /andP [Hcd /andP [/andP [Hcρ Hcb] _]].
    move: HPρ Hcρ; rw map_app forallb_app => /Forall_app [HPρ _] /andP [Hcρ _].
    have := lift_subst_inst_closedn n 0 (Instance.of_level_instance u) 1 σ B0.
    rw Nat.add_0_r Nat.add_1_r => -> //.
    apply: (den_prod_inst _ _ _ _ _ (map (lift0 n) σ1)) => //; first exact: HPd.
    * exact: Forall2_denote_lift.
    * exact: isubst_map.
    * by rw length_map.
- move=> a vs Ha HP; split => // t Hd.
  inversion Hd as [| | | |? ? h ts Hda Hvs| | | | | | | |? u ? ts Hvs|? u ? ts Hvs|? u ? ts Hvs |];
    subst => /= Hcv.
  + move: Hcv => /andP [Hca Hcv].
    rw lift_mkApps; apply: den_accu; first exact: Ha.
    exact: Forall2_denote_lift (Forall_lift_ok _ HP) Hvs Hcv.
  + move: HP => /Forall_cons_iff [_ HP]; rw lift_mkApps; apply: den_sort_inst.
    exact: Forall2_denote_lift (Forall_lift_ok _ HP) Hvs Hcv.
  + move: HP => /Forall_cons_iff [_ HP]; rw lift_mkApps; apply: den_ind_inst.
    exact: Forall2_denote_lift (Forall_lift_ok _ HP) Hvs Hcv.
  + move: HP => /Forall_cons_iff [_ HP]; rw lift_mkApps; apply: den_const_inst.
    exact: Forall2_denote_lift (Forall_lift_ok _ HP) Hvs Hcv.
- move=> ρ defs i args /Forall_lift_ok Hρ /Forall_lift_ok Hargs; split => // t Hd.
  inversion Hd as [| | | | | ? σ mfix ? ? ? ts Hdρ Hdefs Hdargs | | | | |? u σ1 σ mfix ? ? ? ts Hdρ Hs Hdefs Hdargs Hcf
                  | | | | |]; subst => Hc; have /= /andP [/andP [Hcρ Hcd] Hca] := Hc.
  + have Hlen := Forall2_length Hdρ; have Hld := Forall2_length Hdefs.
    have -> : tFix (map (map_def (subst0 σ) (subst σ (#|mfix| + 0))) mfix) i = subst σ 0 (tFix mfix i)
      by [].
    rw lift_mkApps distr_lift_subst Nat.add_0_r /=.
    apply: den_fix.
    * exact: Forall2_denote_lift Hρ Hdρ Hcρ.
    * have : closed_defs #|σ| defs by rw -Hlen.
      by rw /closed_defs -Hld; apply: otr_defs_lift.
    * exact: Forall2_denote_lift Hargs Hdargs Hca.
  + move: Hρ Hcρ; rw map_app forallb_app => /Forall_app [Hρ _] /andP [Hcρ _].
    have E := lift_subst_inst_closedn n 0 (Instance.of_level_instance u) 0 σ (tFix mfix i).
    rw !Nat.add_0_r in E.
    change (denote Σ ?V (lift0 n (mkApps _ ts))) with
      (denote Σ V (lift0 n (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tFix mfix i))) ts))).
    rw lift_mkApps E //=; apply: (den_fix_inst _ _ _ (map (lift0 n) σ1)) => //.
    * exact: Forall2_denote_lift Hρ Hdρ Hcρ.
    * exact: isubst_map.
    * exact: Forall2_denote_lift Hargs Hdargs Hca.
    * by rw length_map.
- move=> ρ defs i args /Forall_lift_ok Hρ /Forall_lift_ok Hargs; split => // t Hd.
  inversion Hd as [| | | | | | ? σ mfix ? ? ? ts Hdρ Hdefs Hdargs| | | | |? u σ1 σ mfix ? ? ? ts Hdρ Hs Hdefs Hdargs Hcf
                  | | | |]; subst => Hc; have /= /andP [/andP [Hcρ Hcd] Hca] := Hc.
  + have Hlen := Forall2_length Hdρ; have Hld := Forall2_length Hdefs.
    have -> : tCoFix (map (map_def (subst0 σ) (subst σ (#|mfix| + 0))) mfix) i =
              subst σ 0 (tCoFix mfix i) by [].
    rw lift_mkApps distr_lift_subst Nat.add_0_r /=.
    apply: den_cofix.
    * exact: Forall2_denote_lift Hρ Hdρ Hcρ.
    * have : closed_cofix_defs #|σ| defs by rw -Hlen.
      by rw /closed_cofix_defs -Hld; apply: otr_cofix_defs_lift.
    * exact: Forall2_denote_lift Hargs Hdargs Hca.
  + move: Hρ Hcρ; rw map_app forallb_app => /Forall_app [Hρ _] /andP [Hcρ _].
    have E := lift_subst_inst_closedn n 0 (Instance.of_level_instance u) 0 σ (tCoFix mfix i).
    rw !Nat.add_0_r in E.
    change (denote Σ ?V (lift0 n (mkApps _ ts))) with
      (denote Σ V (lift0 n (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tCoFix mfix i))) ts))).
    rw lift_mkApps E //=; apply: (den_cofix_inst _ _ _ (map (lift0 n) σ1)) => //.
    * exact: Forall2_denote_lift Hρ Hdρ Hcρ.
    * exact: isubst_map.
    * exact: Forall2_denote_lift Hargs Hdargs Hca.
    * by rw length_map.
- by move=> u; split => // t Hd; inversion Hd.
- by move=> es d /Forall_lift_ok Hes [Hd _]; split => //; apply: lift_ok_arr.
- move=> i h Hd; inversion Hd; subst => _ /=; exact: da_rel.
- move=> acc ci ρ pt brs [Hacc _] /Forall_lift_ok HP h Hd.
  inversion Hd as [|acc' t ? ? σ p tbrs mib oib lt ns lbs cs bs Hdacc Hρ Hi Hnp Hass Hlt Hns Hlbs Eb| | | | |
                  |acc' t ? ? u σ1 σ p tbrs mib oib lt ns lbs cs bs Hdacc Hρ Hs Hi Hnp Hass Hlt Hns Hlbs Eb Hcp Hcb|];
    subst; rw /= /closed_brs /= => /andP [/andP [/andP [Hcacc Hcρ] Hpt] /andP [Hcs Hbs]].
  + have Hlen := Forall2_length Hρ.
    rw lift_subst_pred lift_subst_brs.
    apply: (da_switch _ _ _ _ _ _ _ _ mib oib lt ns lbs) => //.
    * exact: Hacc.
    * exact: Forall2_denote_lift.
    * rw /=; apply: otr_lift Hlt.
      by move: (closedL_mkLlam_inv _ _ _ Hpt); rw Hns -Hlen Nat.add_comm.
    * have Hcl := lob_closed _ _ _ _ _ #|ρ| Eb ltac:(by rw /closed_brs Hcs Hbs).
      elim: Hlbs Hcl => {Eb} [|br lb brs' lbs' Hbr _ IH] Hcl /=; first by constructor.
      inversion Hcl as [|? ? ? ? Hc Hcl']; subst; constructor; last exact: IH.
      by rw /=; apply: otr_lift Hbr; rw -Hlen Nat.add_comm.
    * by rw lob_map_ctx.
  + move: HP Hcρ; rw map_app forallb_app => /Forall_app [HP _] /andP [Hcρ _].
    rw lift_subst_pred lift_subst_brs (lift_pred_inst_closedn _ _ #|σ| #|σ|) //.
    rw (lift_brs_inst_closedn _ _ #|σ| #|σ| p) //.
    apply: (da_switch_inst _ _ _ _ _ _ (map (lift0 n) σ1) _ _ _ mib oib lt ns lbs) => //; rw ?length_map //.
    * exact: Hacc.
    * exact: Forall2_denote_lift.
    * exact: isubst_map.
- move=> s h Hd; inversion Hd; subst => _ /=; exact: da_sort.
- move=> ind h Hd; inversion Hd; subst => _ /=; exact: da_ind.
- move=> acc ρ defs i args [Hacc _] /Forall_lift_ok Hρ /Forall_lift_ok Hargs h Hd.
  inversion Hd as [| | | |? tacc ? σ mfix ? ? ? ts d Hdacc Hdρ Hdefs Hdargs Hnth Hlen'| | |
                  |? tacc ? u σ1 σ mfix ? ? ? ts d Hdacc Hdρ Hs Hdefs Hdargs Hnth Hlen' Hcf];
    subst => Hc; have /= /andP [/andP [/andP [Hcacc Hcρ] Hcd] Hca] := Hc.
  + have Hlen := Forall2_length Hdρ; have Hld := Forall2_length Hdefs.
    have -> : tFix (map (map_def (subst0 σ) (subst σ (#|mfix| + 0))) mfix) i = subst σ 0 (tFix mfix i)
      by [].
    rw lift_mkApps map_app distr_lift_subst Nat.add_0_r /=.
    apply: da_fix Hnth _.
    * exact: Hacc.
    * exact: Forall2_denote_lift Hρ Hdρ Hcρ.
    * have : closed_defs #|σ| defs by rw -Hlen.
      by rw /closed_defs -Hld; apply: otr_defs_lift.
    * exact: Forall2_denote_lift Hargs Hdargs Hca.
    * by rw length_map.
  + move: Hρ Hcρ; rw map_app forallb_app => /Forall_app [Hρ _] /andP [Hcρ _].
    have E := lift_subst_inst_closedn n 0 (Instance.of_level_instance u) 0 σ (tFix mfix i).
    rw !Nat.add_0_r in E.
    change (denote_atom Σ ?V (lift0 n (mkApps _ (ts ++ [tacc])))) with
      (denote_atom Σ V (lift0 n (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tFix mfix i)))
         (ts ++ [tacc])))).
    rw lift_mkApps map_app E //=; apply: (da_fix_inst _ _ _ _ _ (map (lift0 n) σ1)) Hnth _ _.
    * exact: Hacc.
    * exact: Forall2_denote_lift Hρ Hdρ Hcρ.
    * exact: isubst_map.
    * done.
    * exact: Forall2_denote_lift Hargs Hdargs Hca.
    * by rw length_map.
    * by rw length_map.
- move=> m acc [Hacc _] h Hd.
  inversion Hd as [| | | | |acc' t p Hdacc| | |]; subst => /= Hc.
  exact: da_proj (Hacc _ Hdacc Hc).
- move=> kn h Hd; inversion Hd; subst => _ /=; exact: da_const.
Qed.

End DenoteLift.

Lemma denote_lift Σ n w t :
  denote Σ w t -> codeok w -> denote Σ (ren_val (Nat.add n) w) (lift0 n t).
Proof. exact: (denote_lift_all Σ n).1. Qed.

(** ** Levels and indices *)

(** At depth [k] (that is, under [k] binders), the level [l] is the de
    Bruijn index [k - 1 - l]. *)
Definition reindex (k : nat) (v : value) : value := ren_val (fun l => k - S l) v.

(** [den Σ k v t]: the value [v], whose free-variable atoms are levels,
    denotes [t] at depth [k]. *)
Definition den (Σ : global_env) (k : nat) (v : value) (t : term) : Prop :=
  denote Σ (reindex k v) t.

Lemma ren_comp_all f g :
  (forall v, ren_val f (ren_val g v) = ren_val (f \o g) v) /\
  (forall a, ren_atom f (ren_atom g a) = ren_atom (f \o g) a).
Proof.
have Hl (l : list value) : Forall (fun v => ren_val f (ren_val g v) = ren_val (f \o g) v) l ->
    map (ren_val f) (map (ren_val g) l) = map (ren_val (f \o g)) l.
  by rw map_map => H; apply: map_ext_Forall.
apply: value_atom_ind => //=.
- by move=> ρ m b /Hl ->.
- by move=> tag vs /Hl ->.
- by move=> a vs -> /Hl ->.
- by move=> ρ defs i args /Hl -> /Hl ->.
- by move=> ρ defs i args /Hl -> /Hl ->.
- by move=> es d /Hl -> ->.
- by move=> acc ci ρ pt brs -> /Hl ->.
- by move=> acc ρ defs i args -> /Hl -> /Hl ->.
- by move=> m acc ->.
Qed.

Lemma ren_ext_lt_all k f g : (forall l, l < k -> f l = g l) ->
  (forall v, levels_lt k v -> ren_val f v = ren_val g v) /\
  (forall a, atom_levels_lt k a -> ren_atom f a = ren_atom g a).
Proof.
move=> Hfg.
have Hl (l : list value) : Forall (fun v => levels_lt k v -> ren_val f v = ren_val g v) l ->
    forallb (levels_lt k) l -> map (ren_val f) l = map (ren_val g) l.
  by elim=> //= x l' Hx _ IH /andP [/Hx -> /IH ->].
apply: value_atom_ind => //=.
- by move=> ρ m b /Hl H /H ->.
- by move=> tag vs /Hl H /H ->.
- by move=> a vs Ha /Hl H /andP [/Ha -> /H ->].
- by move=> ρ defs i args /Hl H1 /Hl H2 /andP [/H1 -> /H2 ->].
- by move=> ρ defs i args /Hl H1 /Hl H2 /andP [/H1 -> /H2 ->].
- by move=> es d /Hl H Hd /andP [/H -> /Hd ->].
- by move=> l /Nat.ltb_spec0 /Hfg ->.
- by move=> acc ci ρ pt brs Hacc /Hl H /andP [/Hacc -> /H ->].
- by move=> acc ρ defs i args Hacc /Hl H1 /Hl H2 /andP [/andP [/Hacc -> /H1 ->] /H2 ->].
- by move=> m acc Hacc /Hacc ->.
Qed.

(** [reindex k] is an involution on values whose levels are below [k]. *)
Lemma reindex_invol k v : levels_lt k v -> reindex k (reindex k v) = v.
Proof.
move=> Hv; rw /reindex (ren_comp_all _ _).1.
have [H _] := ren_ext_lt_all k ((fun l => k - S l) \o (fun l => k - S l)) (fun l => l)
  ltac:(move=> l Hl /=; lia).
by rw (H _ Hv) (ren_val_id_all.1 v).
Qed.

Lemma reindex_invol_list k ρ :
  forallb (levels_lt k) ρ -> map (reindex k) (map (reindex k) ρ) = ρ.
Proof. by elim: ρ => //= v ρ IH /andP [/reindex_invol -> /IH ->]. Qed.

Lemma reindex_add k n v :
  levels_lt k v -> reindex (k + n) v = ren_val (Nat.add n) (reindex k v).
Proof.
move=> Hv; rw /reindex (ren_comp_all _ _).1.
have [H _] := ren_ext_lt_all k (fun l => k + n - S l) (Nat.add n \o (fun l => k - S l))
  ltac:(move=> l Hl /=; lia).
exact: H Hv.
Qed.

Lemma den_lift Σ k n v t :
  den Σ k v t -> codeok v -> levels_lt k v -> den Σ (k + n) v (lift0 n t).
Proof.
rw /den => Hd Hc Hl; rw reindex_add //; apply: denote_lift => //.
by rw /reindex codeok_ren.
Qed.

Lemma eval_reindex {G} k ρ l v :
  eval G ρ l v -> eval G (map (reindex k) ρ) l (reindex k v).
Proof. exact: eval_ren. Qed.

Lemma apply_reindex {G} k g vs v :
  apply G g vs v -> apply G (reindex k g) (map (reindex k) vs) (reindex k v).
Proof. exact: apply_ren. Qed.

Lemma force_reindex {G} k v w :
  force G v w -> force G (reindex k v) (reindex k w).
Proof. exact: force_ren. Qed.

(** ** Code for a closed term is closed *)

Lemma lob_Forall (Q : branch term -> lambda -> Prop) ctors brs lbs cs bs :
  lambda_of_branches ctors brs (map Some lbs) = Some (cs, bs) -> Forall2 Q brs lbs ->
  Forall (fun lb => exists br, Q br lb /\ #|bcontext br| = 0) cs /\
  Forall (fun p => exists br, Q br p.2 /\ #|bcontext br| = #|p.1|) bs.
Proof.
move=> E HQ; elim: HQ ctors cs bs E => [|br lb brs' lbs' Hbr _ IH] [|cd ctors] cs bs //=.
- by case=> <- <-.
- case: ifP => // /andP [_ /Nat.eqb_spec Hlen].
  case E: (lambda_of_branches ctors brs' (map Some lbs')) => [[cs' bs']|] //.
  have [IHc IHb] := IH _ _ _ E.
  case: Nat.eqb_spec => Ha [<- <-].
  + by split => //; constructor => //; exists br; split => //; lia.
  + split => //; constructor => //; exists br; split => //=.
    by rw List.length_rev length_map.
Qed.

Section OtrClosedn.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).

(** The new cases of [otr_closedn]. *)
Lemma otr_closedn_parray args def :
  Forall (fun a => (forall k t, otr Σ t a -> closedn k t -> closedL k a)) args -> (forall k t, otr Σ t def -> closedn k t -> closedL k def) ->
  (forall k t, otr Σ t (Lparray args def) -> closedn k t -> closedL k (Lparray args def)).
Proof.
move=> IH IHd k t /otr_Lparray_inv [u [ty [d [l [Hr [_ [Hargs Hd]]]]]]] Ht /=.
move: (sred_closedn _ wfΣ _ _ _ Hr Ht); rw closedn_arr_lit => /andP [/andP [Hl Hcd] _].
rw (IHd _ _ Hd Hcd) andbT.
elim: Hargs IH Hl => //= a l0 targs' ls Hal _ IHl /Forall_cons_iff [IHh IHt] /andP [Ha Hl].
by rw (IHh _ _ Hal Ha) (IHl IHt Hl).
Qed.

Lemma otr_closedn_camlprim kn u op args :
  Forall (fun a => (forall k t, otr Σ t a -> closedn k t -> closedL k a)) args ->
  (forall k t, otr Σ t (Lcamlprim kn u op args) -> closedn k t -> closedL k (Lcamlprim kn u op args)).
Proof.
move=> IH k t /otr_Lcamlprim_inv [targs [Hr [_ [_ Hargs]]]] Ht /=.
move: (sred_closedn _ wfΣ _ _ _ Hr Ht); rw closedn_mkApps => /andP [_].
elim: Hargs IH => //= a l targs' ls Hal _ IHl /Forall_cons_iff [IHh IHt] /andP [Ha Hl].
by rw (IHh _ _ Hal Ha) (IHl IHt Hl).
Qed.

(** Code for a term closed under [k] is closed under [k]. *)
Lemma otr_closedn l : forall k t, otr Σ t l -> closedn k t -> closedL k l.
Proof.
elim/lambda_ind_otr: l.
- move=> n k t /otr_Lrel_inv Hr Ht.
  by have := sred_closedn _ wfΣ _ _ _ Hr Ht.
- move=> ns b IH k t /otr_Llam_inv [Hn H] Ht /=.
  apply: IH H _; rw closedn_mkApps; apply/andP; split.
  + by have := closedn_lift #|ns| k 0 t Ht.
  + have : forall r, r <= k + #|ns| -> forallb (closedn (k + #|ns|)) (rels r).
      by elim=> //= r IHr Hr; rw IHr; [lia | rw andbT; apply/Nat.ltb_spec0; lia].
    by apply; lia.
- move=> f args IHf IHa k t /otr_Lapp_inv_gen [[h [targs [Hr [_ [Hh Ha]]]]]|
    [kn [kn' [uc [m [lb [targs [Hr [Ef [_ [_ [_ [Hlen Hm]]]]]]]]]]]]] Ht /=.
  + move: (sred_closedn _ wfΣ _ _ _ Hr Ht); rw closedn_mkApps => /andP [Hch Hcargs].
    rw (IHf _ _ Hh Hch) /=.
    elim: Ha IHa Hcargs => //= x y l l' Hxy _ IH /Forall_cons_iff [Hy IHl] /andP [Hx Hl].
    by rw (Hy _ _ Hxy Hx) (IH IHl Hl).
  + subst f; move: (sred_closedn _ wfΣ _ _ _ Hr Ht); rw closedn_mkApps => /andP [_ Hcargs] /=.
    apply/forallb_forall => l Hl.
    have [i Hi] := In_nth_error _ _ Hl.
    have [a Ha] : exists a, nth_error targs i = Some a.
      case Ea: (nth_error targs i) => [a|]; first by exists a.
      by move/nth_error_None: Ea; have := nth_error_Some_length Hi; lia.
    case: (Hm i a l Ha Hi) => [Hal|[_ ->]] //.
    have Hca : closedn k a by move/forallb_forall: Hcargs; apply; exact: nth_error_In Ha.
    by move/Forall_forall: IHa => /(_ l Hl) /(_ k a Hal Hca).
- by [].
- move=> tag args IHa k t
    /otr_Lmakeblock_inv [ind [c [u [pars [targs [mib [oib [cdecl [Hr [_ [_ [_ [_ Ha]]]]]]]]]]]]] Ht /=.
  move: (sred_closedn _ wfΣ _ _ _ Hr Ht); rw closedn_mkApps forallb_app => /andP [_ /andP [_ Hcargs]].
  elim: Ha IHa Hcargs => //= x y l l' Hxy _ IH /Forall_cons_iff [Hy IHl] /andP [Hx Hl].
  by rw (Hy _ _ Hxy Hx) (IH IHl Hl).
- move=> ci pt sc [cs bs] IHpt IHsc /= IHcs IHbs k t
    /otr_Lcase_inv [p [c [brs [mib [oib [lt [ns [lbs [cs' [bs'
      [Hr [Hc [_ [_ [_ [Hlt [Hns [Ept [Hlbs [Eb Ebrs]]]]]]]]]]]]]]]]]]]] Ht.
  case: Ebrs => ? ?; subst cs' bs'.
  move: (sred_closedn _ wfΣ _ _ _ Hr Ht) => /= /andP [/andP [Hp Hcc] Hbrs].
  move: Hp; rw /test_predicate_k => /andP [_ Hret].
  rw (IHsc _ _ Hc Hcc) andbT.
  have Hpt : closedL k pt.
    rw Ept; apply: closedL_mkLlam; apply: (IHpt _ _ Ept (k + #|ns|) _ Hlt).
    by rw Hns Nat.add_comm.
  rw Hpt /=.
  have HQ : Forall2 (fun br lb => otr Σ (bbody br) lb /\ closedn (#|bcontext br| + k) (bbody br)) brs lbs.
    elim: Hlbs Hbrs {Eb} => //= br lb brs' lbs' Hb _ IH /andP [/andP [_ Hcb] Hrest].
    by constructor; [split | apply: IH].
  have [Hcs Hbs] := lob_Forall _ _ _ _ _ _ Eb HQ.
  apply/andP; split.
  + elim: Hcs IHcs => //= x l [br [[Hb Hcb] H0]] _ IH /Forall_cons_iff [Hx IHl].
    rw IH // (Hx _ _ Hb) //; by rw H0 in Hcb.
  + elim: Hbs IHbs => //= -[ids x] l [br [[Hb Hcb] H0]] _ IH /Forall_cons_iff [Hx IHl] /=.
    rw IH // (Hx _ _ Hb) //; by rw -H0 Nat.add_comm.
- by [].
- by [].
- move=> d c IHd IHc IHb k t /otr_Lprod_inv_body [na [A [B [ns [b [Hr [HA [Ec [Hn [_ HB]]]]]]]]]] Ht.
  subst c; move: (sred_closedn _ wfΣ _ _ _ Hr Ht) => /= /andP [HcA HcB].
  rw (IHd _ _ HA HcA) /=.
  apply: (IHb _ _ erefl _ _ HB).
  exact: closedn_lift_rels_pred.
- move=> na d b IHd IHb k t /otr_Llet_inv [t1 [a [u [Hr [Hsp [Ha Hb]]]]]] Ht /=.
  have [Hca Hcu] := let_split_closedn _ _ _ _ Hsp (sred_closedn _ wfΣ _ _ _ Hr Ht).
  by rw (IHd _ _ Ha Hca) /=; apply: IHb Hb Hcu.
- by [].
- move=> init defs IH k t /otr_Lfix_inv [mfix [Hr Hd]] Ht /=.
  move: (sred_closedn _ wfΣ _ _ _ Hr Ht) => /= Hc.
  rw (Forall2_length Hd) in Hc; move: #|defs| Hc => m.
  rw /otr_defs in Hd.
  elim: Hd IH => //= d [r ty bd] mfix' defs' /= [_ [Hty Hbd]] _ IHd
    /Forall_cons_iff [/= [IHt IHb] IHs] /andP [Htd Hcs].
  move: Htd; rw /test_def => /andP [Hct Hcb].
  have Hcb' : closedn (k + m) (dbody d) by rw Nat.add_comm.
  by rw (IHt _ _ Hty Hct) (IHb _ _ Hbd Hcb') /=; apply: IHd.
- move=> p c IHc k t /otr_Lproj_inv [tc [Hr Hc]] Ht /=.
  move: (sred_closedn _ wfΣ _ _ _ Hr Ht) => /= Htc.
  exact: IHc _ _ Hc Htc.
- move=> init defs IH k t /otr_Lcofix_inv [mfix [Hr Hd]] Ht /=.
  move: (sred_closedn _ wfΣ _ _ _ Hr Ht) => /= Hc.
  rw (Forall2_length Hd) in Hc; move: #|defs| Hc => m.
  rw /otr_cofix_defs in Hd.
  elim: Hd IH => //= d [ty bd] mfix' defs' /= [Hty [[ns [x [E [_ Hx]]]] _]] _ IHd
    /Forall_cons_iff [/= [IHt IHb] IHs] /andP [Htd Hcs].
  move: Htd; rw /test_def => /andP [Hct Hcb].
  have Hcb' : closedL (k + m) bd.
  { rw E; apply: closedL_mkLlam; apply: (IHb _ _ E) Hx _.
    rw closedn_mkApps; apply/andP; split.
    + by have := closedn_lift #|ns| (m + k) 0 (dbody d) Hcb; rw (Nat.add_comm m k).
    + have : forall r, r <= k + m + #|ns| -> forallb (closedn (k + m + #|ns|)) (rels r).
        by elim=> //= r IHr Hle; rw IHr; [lia | rw andbT; apply/Nat.ltb_spec0; lia].
      by apply; lia. }
  by rw (IHt _ _ Hty Hct) Hcb' /=; apply: IHd.
- by [].
- by [].
- move=> kn op args IH k t /otr_Lprim_inv [targs [Hr [_ [_ Hargs]]]] Ht /=.
  move: (sred_closedn _ wfΣ _ _ _ Hr Ht); rw closedn_mkApps => /andP [_].
  elim: Hargs IH => //= a l targs' ls Hal _ IHl /Forall_cons_iff [IHh IHt] /andP [Ha Hl].
  by rw (IHh _ _ Hal Ha) (IHl IHt Hl).
- exact: otr_closedn_parray.
- exact: otr_closedn_camlprim.
Qed.

(** The compiled bodies of [ccode Σ] are closed: they are code for the
    (closed) bodies of their constants. *)
Lemma ccode_closed : ccode_sound Σ -> ctable_closed (ccode Σ).
Proof.
move=> Hcc; split=> [kn m lb Hkn|kn nu m lb Hkn].
  have [decl [b [Hd [Hb [_ Ho]]]]] := Hcc.1 _ _ _ Hkn.
  apply: otr_closedn Ho _.
  exact: PCUICClosedTyp.declared_constant_closed_body wfΣ Hd Hb.
have [decl [b [names [cstrs [Hd [Hb [_ [_ Ho]]]]]]]] := Hcc.2 _ _ _ _ Hkn.
have Hc0 : closedL 0 lb.
  apply: otr_closedn Ho _.
  exact: PCUICClosedTyp.declared_constant_closed_body wfΣ Hd Hb.
exact: (closedL_up 0 1 lb Hc0 (le_S _ _ (le_n 0))).
Qed.

End OtrClosedn.

End PrimTable.

(** Closing the section of the table resets the implicit arguments
    declared inside it. *)
Arguments ear_rel {G}. Arguments ear_lam {G}. Arguments ear_app {G}. Arguments ear_int {G}.
Arguments ear_makeblock {G}. Arguments ear_case_int {G}. Arguments ear_case_block {G}. Arguments ear_case_accu {G}.
Arguments ear_sort {G}. Arguments ear_inductive {G}. Arguments ear_prod {G}. Arguments ear_let {G}.
Arguments ear_sort_inst {G}. Arguments ear_inductive_inst {G}. Arguments ear_const_inst {G}.
Arguments ear_const_accu_inst {G}.
Arguments ear_val {G}. Arguments ear_fix {G}. Arguments ear_proj {G}. Arguments ear_proj_accu {G}.
Arguments ear_const {G}. Arguments ear_const_accu {G}. Arguments ear_uint {G}. Arguments ear_prim {G}.
Arguments ear_prim_accu {G}. Arguments ear_parray {G}. Arguments ear_camlprim {G}.
Arguments ear_camlprim_accu {G}. Arguments ear_args_nil {G}. Arguments ear_args_cons {G}. Arguments aar_exact {G}.
Arguments aar_partial {G}. Arguments aar_over {G}. Arguments aar_accu {G}. Arguments aar_fix_partial {G}.
Arguments aar_fix_accu {G}. Arguments aar_fix_exact {G}. Arguments aar_fix_grab {G}. Arguments aar_fix_over {G}.
Arguments ear_cofix {G}. Arguments ear_case_cofix_int {G}. Arguments ear_case_cofix_block {G}. Arguments ear_case_cofix_accu {G}.
Arguments ear_proj_cofix {G}. Arguments ear_proj_cofix_accu {G}. Arguments aar_cofix {G}. Arguments far_done {G}.
Arguments far_cofix {G}. Arguments eval_ar_mut {G}. Arguments eval_args_ar_mut {G}. Arguments apply_ar_mut {G}.
Arguments force_ar_mut {G}. Arguments eval_ren_all {G}. Arguments eval_ren {G}. Arguments apply_ren {G}.
Arguments force_ren {G}. Arguments eval_ar_eval_all {G}. Arguments eval_ar_eval {G}. Arguments apply_ar_apply {G}.
Arguments force_ar_force {G}. Arguments eval_codeok_all {G}. Arguments eval_codeok {G}. Arguments apply_codeok {G}.
Arguments force_codeok {G}.
