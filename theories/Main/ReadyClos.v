(** * Re-entries into a typed closure make progress; typed values are ready

    The L3 conversion test (Refine/ConvL3.v) applies closures to fresh
    variables ([Vm.decompose_vfun2]). For a closure that is [clos_typed]
    (Main/ReadyDefs.v) this application does not go wrong (L1 progress,
    [Progress.not_wrong_ren]) and its result is [vready] again:
    - [clos_reentry]: applied to [m <= n] fresh variables. A partial
      application ([m < n]) is a closure of the same body, [clos_typed]
      with the same witness ([fresh_add]); a full one runs the body, whose
      value denotes a reduct of the typed body ([Conv.eval_den], subject
      reduction), hence is ready by [typed_vready].
    - [typed_vready]: a value denoting a well-typed term ([typed_at]),
      scoped ([ok]) and whose stuck matches are stuck on accumulators
      ([swok]) is [vready], by induction on values. A closure denoting a
      function of [n] arguments ([lam_like]) is [clos_typed]: its source
      applied to [n] fresh variables is typed under [n] binders
      ([lam_like_spine], by [VmInv.lam_like_type_prod]: the type of such a
      function reduces to a product). The codomain closure of a product
      has arity 1 (a function of more arguments would have a product as
      type, not a sort). A stuck match is [sw_typed] by the typing of the
      match it denotes.
    - [clos_typed_weaken]: [clos_typed] survives going under [j] more
      binders: MetaRocq's weakening inserts [j] assumptions of type [Prop]
      between the context of [ρ] and the [n] binders of the body. The
      denotations of [ρ] are lifted by [lift j n] ([den_liftk], from
      [denote_liftk_all], the generalisation of [ConvLift.denote_lift_all]
      to liftings above [k]); those of the fresh variables are unchanged
      ([den_fresh_inv]). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICLiftSubst
  PCUICTyping PCUICInversion PCUICSR PCUICConversion PCUICWeakeningTyp PCUICValidity
  PCUICGeneration PCUICOnFreeVars.
From VMC.Spec Require Import ConvEta.
From VMC.Compile Require Import Sim SimBack Progress.
From VMC.Lambda Require Import Syntax Translate Eval Otr Denote ConvLift Conv Canonical VmEta VmInv
  OptimizeCorrect Ctable CtableSound.
From VMC.Main Require Import ReadyDefs ReadySwitch.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Lifting a denotation above [k] *)

Lemma closed_defs_up k k' defs : closed_defs k defs -> k <= k' -> closed_defs k' defs.
Proof.
move=> H Hk; apply: forallb_impl_Forall H; apply/Forall_forall => -[r ty bd] _ /=.
by move=> /andP [H1 H2]; rw (closedL_up _ _ _ H1) // (closedL_up _ _ _ H2) //; lia.
Qed.

Section DenoteLiftK.
Context (Σ : global_env) (n k : nat).

(** The renaming of indices done by [lift n k]. *)
Definition lren (i : nat) : nat := if k <=? i then n + i else i.
Local Abbreviation r := (ren_val lren).

Lemma Forall2_denote_liftk (l : list value) ts :
  Forall (fun v => forall t, denote Σ v t -> codeok v -> denote Σ (r v) (lift n k t)) l ->
  Forall2 (denote Σ) l ts -> forallb codeok l ->
  Forall2 (denote Σ) (map r l) (map (lift n k) ts).
Proof.
move=> HP H2; elim: H2 HP => //= v t l' ts' Hd _ IH HP /andP [Hc Hl].
inversion HP; subst; constructor; auto.
Qed.

Lemma lift_subst_pred_k σ p :
  map_predicate_k id (lift n) k (map_predicate_k id (subst σ) 0 p) =
  map_predicate_k id (subst (map (lift n k) σ)) 0 (map_predicate_k id (lift n) (#|σ| + k) p).
Proof.
case: p => [pars u ctx ret]; rw /map_predicate_k /=; f_equal.
- rw !map_map; apply: map_ext => x; by rw distr_lift_subst.
- rw !Nat.add_0_r; have := distr_lift_subst_rec ret σ n #|ctx| k.
  by rw Nat.add_assoc.
Qed.

Lemma lift_subst_brs_k σ (brs : list (branch term)) :
  map_branches_k (lift n) id k (map_branches_k (subst σ) id 0 brs) =
  map_branches_k (subst (map (lift n k) σ)) id 0 (map_branches_k (lift n) id (#|σ| + k) brs).
Proof.
rw !map_map; apply: map_ext => -[ctx b]; rw /map_branch_k /=; f_equal.
rw !Nat.add_0_r; have := distr_lift_subst_rec b σ n #|ctx| k.
by rw Nat.add_assoc.
Qed.

Definition lift_okk (v : value) : Prop :=
  forall t, denote Σ v t -> codeok v -> denote Σ (r v) (lift n k t).

Lemma lift_okk_arr es d : Forall lift_okk es -> lift_okk d -> lift_okk (Varr es d).
Proof.
move=> Hes Hd t Ht /= /andP [Hce Hcd]; inversion Ht as [| | | | | | | | | | | | | | | ? ? ts td u ty Hlen Hts Htd]; subst.
apply: den_arr; first by rw length_map.
  exact: Forall2_denote_liftk Hes Hts Hce.
exact: Hd _ Htd Hcd.
Qed.

Lemma Forall_lift_okk (l : list value) :
  Forall (fun v => lift_okk v /\ match v with Vclos ρ _ _ => Forall lift_okk ρ | _ => True end) l ->
  Forall lift_okk l.
Proof. by move=> H; apply: (Forall_impl H) => x []. Qed.

(** The body of a closure (or of the codomain of a product) of arity [m]. *)
Lemma otr_body_liftk m (σ : list term) s b :
  closedL (m + #|σ|) b -> otr Σ (mkApps (lift0 m s) (rels m)) b ->
  otr Σ (mkApps (lift0 m (lift n (#|σ| + k) s)) (rels m)) b.
Proof.
move=> Hcb Hb.
have Hcb' : closedL (m + (#|σ| + k)) b by apply: (closedL_up _ _ _ Hcb); lia.
have := otr_lift Σ n (m + (#|σ| + k)) _ _ Hcb' Hb.
rw lift_mkApps map_lift_rels; last lia.
by rw (permute_lift s n (#|σ| + k) m 0 (Nat.le_0_l _)) (Nat.add_comm (#|σ| + k)).
Qed.

Lemma lift_tFix_subst (σ : list term) mfix i :
  lift n k (subst σ 0 (tFix mfix i)) =
  subst (map (lift n k) σ) 0
    (tFix (map (map_def (lift n (#|σ| + k)) (lift n (#|mfix| + (#|σ| + k)))) mfix) i).
Proof. by rw distr_lift_subst. Qed.

Lemma otr_defs_liftk (σ : list term) mfix defs :
  otr_defs Σ mfix defs -> closed_defs #|σ| defs ->
  otr_defs Σ (map (map_def (lift n (#|σ| + k)) (lift n (#|mfix| + (#|σ| + k)))) mfix) defs.
Proof.
move=> Hd Hc; have Hld : #|mfix| = #|defs| by rw /otr_defs in Hd; exact: Forall2_length Hd.
have : closed_defs (#|σ| + k) defs by apply: (closed_defs_up _ _ _ Hc); lia.
by rw /closed_defs -Hld; apply: otr_defs_lift.
Qed.

Lemma lift_tCoFix_subst (σ : list term) mfix i :
  lift n k (subst σ 0 (tCoFix mfix i)) =
  subst (map (lift n k) σ) 0
    (tCoFix (map (map_def (lift n (#|σ| + k)) (lift n (#|mfix| + (#|σ| + k)))) mfix) i).
Proof. by rw distr_lift_subst. Qed.

Lemma closed_cofix_defs_up j j' defs :
  closed_cofix_defs j defs -> j <= j' -> closed_cofix_defs j' defs.
Proof.
move=> H Hk; apply: forallb_impl_Forall H; apply/Forall_forall => -[ty bd] _ /=.
by move=> /andP [H1 H2]; rw (closedL_up _ _ _ H1) // (closedL_up _ _ _ H2) //; lia.
Qed.

Lemma otr_cofix_defs_liftk (σ : list term) mfix defs :
  otr_cofix_defs Σ mfix defs -> closed_cofix_defs #|σ| defs ->
  otr_cofix_defs Σ (map (map_def (lift n (#|σ| + k)) (lift n (#|mfix| + (#|σ| + k)))) mfix) defs.
Proof.
move=> Hd Hc; have Hld : #|mfix| = #|defs| by rw /otr_cofix_defs in Hd; exact: Forall2_length Hd.
have : closed_cofix_defs (#|σ| + k) defs by apply: (closed_cofix_defs_up _ _ _ Hc); lia.
by rw /closed_cofix_defs -Hld; apply: otr_cofix_defs_lift.
Qed.

Lemma denote_liftk_all :
  (forall v t, denote Σ v t -> codeok v -> denote Σ (r v) (lift n k t)) /\
  (forall a h, denote_atom Σ a h -> atom_codeok a ->
     denote_atom Σ (ren_atom lren a) (lift n k h)).
Proof.
suff [H1 H2] : (forall v, lift_okk v /\ match v with Vclos ρ _ _ => Forall lift_okk ρ | _ => True end) /\
    (forall a h, @denote_atom PT Σ a h -> atom_codeok a ->
       @denote_atom PT Σ (ren_atom lren a) (lift n k h)).
  by split => // v; case: (H1 v).
apply: value_atom_ind.
- move=> ρ m b /Forall_lift_okk HP; split => // t Hd.
  inversion Hd as [? σ s ? ? Hρ Hm Hl Hb| | | | | | | |? u σ1 σ s ? ? Hρ Hs Hm Hl Hb Hcs| | | | | | |];
    subst => /= /andP [Hcρ Hcb].
  + have Hlen := Forall2_length Hρ.
    rw distr_lift_subst; apply: den_clos => //.
      exact: Forall2_denote_liftk.
      exact: lam_like_lift.
    by apply: otr_body_liftk => //; rw -Hlen.
  + move: HP Hcρ; rw map_app forallb_app => /Forall_app [HP _] /andP [Hcρ _].
    have := lift_subst_inst_closedn n k (Instance.of_level_instance u) 0 σ s.
    rw Nat.add_0_r Nat.add_0_l => -> //; apply: (den_clos_inst _ _ _ (map (lift n k) σ1)) => //.
    * exact: Forall2_denote_liftk.
    * exact: isubst_map.
    * by rw length_map.
- move=> tag; split => // t Hd; inversion Hd; subst => _ /=; last exact: den_uint.
  rw lift_mkApps /=; apply: den_int; eauto; by rw length_map.
- move=> tag vs HP; split => // t Hd.
  inversion Hd as [| |ind c u pars ? ts mib oib cdecl ? Hi Hp Ha Hpos Hvs
                  |vd A ρ σ m b na B0 HdA Hρ Hm HB0 Hb| | | | |
                  |vd A ρ u σ1 σ m b na B0 HdA Hρ Hs Hm HB0 Hb HcB| | | | | |]; subst => /= Hc.
  + rw lift_mkApps map_app /=; apply: den_block; eauto; rw ?length_map //.
    exact: Forall2_denote_liftk (Forall_lift_okk _ HP) Hvs Hc.
  + inversion HP as [|? ? [HPd _] HP']; subst; inversion HP' as [|? ? [_ HPρ] _]; subst.
    move: Hc => /andP [Hcd /andP [/andP [Hcρ Hcb] _]].
    have Hlen := Forall2_length Hρ.
    have := distr_lift_subst_rec B0 σ n 1 k; rw -/(lift n (S k)) => ->.
    apply: den_prod => //; first exact: HPd.
      exact: Forall2_denote_liftk.
      exact: lam_like_lift.
    have Hcb' : closedL ((m - 1) + #|1 :: map (fun _ => 0) σ|) b.
      by rw /= length_map; apply: (closedL_up _ _ _ Hcb); lia.
    have := otr_body_liftk (m - 1) (tRel 0 :: σ) B0 b _ Hb.
    by rw /= (_ : S (#|σ| + k) = 1 + #|σ| + k) //; apply; move: Hcb'; rw /= length_map.
  + inversion HP as [|? ? [HPd _] HP']; subst; inversion HP' as [|? ? [_ HPρ] _]; subst.
    move: Hc => /andP [Hcd /andP [/andP [Hcρ Hcb] _]].
    move: HPρ Hcρ; rw map_app forallb_app => /Forall_app [HPρ _] /andP [Hcρ _].
    have E := lift_subst_inst_closedn n k (Instance.of_level_instance u) 1 σ B0.
    rw Nat.add_1_r /= in E; rw E //.
    apply: (den_prod_inst _ _ _ _ _ (map (lift n k) σ1)) => //; first exact: HPd.
    * exact: Forall2_denote_liftk.
    * exact: isubst_map.
    * by rw length_map.
- move=> a vs Ha HP; split => // t Hd.
  inversion Hd as [| | | |? ? h ts Hda Hvs| | | | | | | |? u ? ts Hvs|? u ? ts Hvs|? u ? ts Hvs |];
    subst => /= Hcv.
  + move: Hcv => /andP [Hca Hcv].
    rw lift_mkApps; apply: den_accu; first exact: Ha.
    exact: Forall2_denote_liftk (Forall_lift_okk _ HP) Hvs Hcv.
  + move: HP => /Forall_cons_iff [_ HP]; rw lift_mkApps; apply: den_sort_inst.
    exact: Forall2_denote_liftk (Forall_lift_okk _ HP) Hvs Hcv.
  + move: HP => /Forall_cons_iff [_ HP]; rw lift_mkApps; apply: den_ind_inst.
    exact: Forall2_denote_liftk (Forall_lift_okk _ HP) Hvs Hcv.
  + move: HP => /Forall_cons_iff [_ HP]; rw lift_mkApps; apply: den_const_inst.
    exact: Forall2_denote_liftk (Forall_lift_okk _ HP) Hvs Hcv.
- move=> ρ defs i args /Forall_lift_okk Hρ /Forall_lift_okk Hargs; split => // t Hd.
  inversion Hd as [| | | | | ? σ mfix ? ? ? ts Hdρ Hdefs Hdargs| | | | |? u σ1 σ mfix ? ? ? ts Hdρ Hs Hdefs Hdargs Hcf
                  | | | | |]; subst => Hc; have /= /andP [/andP [Hcρ Hcd] Hca] := Hc.
  + have Hlen := Forall2_length Hdρ.
    have -> : tFix (map (map_def (subst0 σ) (subst σ (#|mfix| + 0))) mfix) i = subst σ 0 (tFix mfix i)
      by [].
    rw lift_mkApps lift_tFix_subst.
    apply: den_fix.
    * exact: Forall2_denote_liftk Hρ Hdρ Hcρ.
    * by apply: otr_defs_liftk => //; rw -Hlen.
    * exact: Forall2_denote_liftk Hargs Hdargs Hca.
  + move: Hρ Hcρ; rw map_app forallb_app => /Forall_app [Hρ _] /andP [Hcρ _].
    have E := lift_subst_inst_closedn n k (Instance.of_level_instance u) 0 σ (tFix mfix i).
    rw Nat.add_0_r Nat.add_0_l in E.
    change (denote Σ ?V (lift n k (mkApps _ ts))) with
      (denote Σ V (lift n k (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tFix mfix i))) ts))).
    rw lift_mkApps E //=; apply: (den_fix_inst _ _ _ (map (lift n k) σ1)) => //.
    * exact: Forall2_denote_liftk Hρ Hdρ Hcρ.
    * exact: isubst_map.
    * exact: Forall2_denote_liftk Hargs Hdargs Hca.
    * by rw length_map.
- move=> ρ defs i args /Forall_lift_okk Hρ /Forall_lift_okk Hargs; split => // t Hd.
  inversion Hd as [| | | | | | ? σ mfix ? ? ? ts Hdρ Hdefs Hdargs| | | | |? u σ1 σ mfix ? ? ? ts Hdρ Hs Hdefs Hdargs Hcf
                  | | | |]; subst => Hc; have /= /andP [/andP [Hcρ Hcd] Hca] := Hc.
  + have Hlen := Forall2_length Hdρ.
    have -> : tCoFix (map (map_def (subst0 σ) (subst σ (#|mfix| + 0))) mfix) i =
              subst σ 0 (tCoFix mfix i) by [].
    rw lift_mkApps lift_tCoFix_subst.
    apply: den_cofix.
    * exact: Forall2_denote_liftk Hρ Hdρ Hcρ.
    * by apply: otr_cofix_defs_liftk => //; rw -Hlen.
    * exact: Forall2_denote_liftk Hargs Hdargs Hca.
  + move: Hρ Hcρ; rw map_app forallb_app => /Forall_app [Hρ _] /andP [Hcρ _].
    have E := lift_subst_inst_closedn n k (Instance.of_level_instance u) 0 σ (tCoFix mfix i).
    rw Nat.add_0_r Nat.add_0_l in E.
    change (denote Σ ?V (lift n k (mkApps _ ts))) with
      (denote Σ V (lift n k (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tCoFix mfix i))) ts))).
    rw lift_mkApps E //=; apply: (den_cofix_inst _ _ _ (map (lift n k) σ1)) => //.
    * exact: Forall2_denote_liftk Hρ Hdρ Hcρ.
    * exact: isubst_map.
    * exact: Forall2_denote_liftk Hargs Hdargs Hca.
    * by rw length_map.
- by move=> u; split => // t Hd; inversion Hd.
- by move=> es d /Forall_lift_okk Hes [Hd _]; split => //; apply: lift_okk_arr.
- move=> i h Hd; inversion Hd; subst => _ /=.
  by rw /lren; case: (k <=? i); exact: da_rel.
- move=> acc ci ρ pt brs [Hacc _] /Forall_lift_okk HP h Hd.
  inversion Hd as [|acc' t ? ? σ p tbrs mib oib lt ns lbs cs bs Hdacc Hρ Hi Hnp Hass Hlt Hns Hlbs Eb| | | | |
                  |acc' t ? ? u σ1 σ p tbrs mib oib lt ns lbs cs bs Hdacc Hρ Hs Hi Hnp Hass Hlt Hns Hlbs Eb Hcp Hcb|];
    subst; rw /= /closed_brs /= => /andP [/andP [/andP [Hcacc Hcρ] Hpt] /andP [Hcs Hbs]].
  + have Hlen := Forall2_length Hρ.
    rw lift_subst_pred_k lift_subst_brs_k.
    apply: (da_switch _ _ _ _ _ _ _ _ mib oib lt ns lbs) => //.
    * exact: Hacc.
    * exact: Forall2_denote_liftk.
    * rw /=; apply: otr_lift Hlt.
      move: (closedL_mkLlam_inv _ _ _ Hpt); rw Hns -Hlen => H.
      by apply: (closedL_up _ _ _ H); lia.
    * have Hcl := lob_closed _ _ _ _ _ #|ρ| Eb ltac:(by rw /closed_brs Hcs Hbs).
      elim: Hlbs Hcl => {Eb} [|br lb brs' lbs' Hbr _ IH] Hcl /=; first by constructor.
      inversion Hcl as [|? ? ? ? Hc Hcl']; subst; constructor; last exact: IH.
      rw /=; apply: otr_lift Hbr; rw -Hlen; apply: (closedL_up _ _ _ Hc); lia.
    * by rw lob_map_ctx.
  + move: HP Hcρ; rw map_app forallb_app => /Forall_app [HP _] /andP [Hcρ _].
    rw lift_subst_pred_k lift_subst_brs_k (lift_pred_inst_closedn _ _ #|σ| (#|σ| + k)) //; last lia.
    rw (lift_brs_inst_closedn _ _ #|σ| (#|σ| + k) p) //; last lia.
    apply: (da_switch_inst _ _ _ _ _ _ (map (lift n k) σ1) _ _ _ mib oib lt ns lbs) => //; rw ?length_map //.
    * exact: Hacc.
    * exact: Forall2_denote_liftk.
    * exact: isubst_map.
- move=> s h Hd; inversion Hd; subst => _ /=; exact: da_sort.
- move=> ind h Hd; inversion Hd; subst => _ /=; exact: da_ind.
- move=> acc ρ defs i args [Hacc _] /Forall_lift_okk Hρ /Forall_lift_okk Hargs h Hd.
  inversion Hd as [| | | |? tacc ? σ mfix ? ? ? ts d Hdacc Hdρ Hdefs Hdargs Hnth Hlen'| | |
                  |? tacc ? u σ1 σ mfix ? ? ? ts d Hdacc Hdρ Hs Hdefs Hdargs Hnth Hlen' Hcf];
    subst => Hc; have /= /andP [/andP [/andP [Hcacc Hcρ] Hcd] Hca] := Hc.
  + have Hlen := Forall2_length Hdρ.
    have -> : tFix (map (map_def (subst0 σ) (subst σ (#|mfix| + 0))) mfix) i = subst σ 0 (tFix mfix i)
      by [].
    rw lift_mkApps map_app lift_tFix_subst.
    apply: da_fix Hnth _.
    * exact: Hacc.
    * exact: Forall2_denote_liftk Hρ Hdρ Hcρ.
    * by apply: otr_defs_liftk => //; rw -Hlen.
    * exact: Forall2_denote_liftk Hargs Hdargs Hca.
    * by rw length_map.
  + move: Hρ Hcρ; rw map_app forallb_app => /Forall_app [Hρ _] /andP [Hcρ _].
    have E := lift_subst_inst_closedn n k (Instance.of_level_instance u) 0 σ (tFix mfix i).
    rw Nat.add_0_r Nat.add_0_l in E.
    change (denote_atom Σ ?V (lift n k (mkApps _ (ts ++ [tacc])))) with
      (denote_atom Σ V (lift n k (mkApps (subst σ 0 (subst_instance (Instance.of_level_instance u) (tFix mfix i)))
         (ts ++ [tacc])))).
    rw lift_mkApps map_app E //=; apply: (da_fix_inst _ _ _ _ _ (map (lift n k) σ1)) Hnth _ _.
    * exact: Hacc.
    * exact: Forall2_denote_liftk Hρ Hdρ Hcρ.
    * exact: isubst_map.
    * done.
    * exact: Forall2_denote_liftk Hargs Hdargs Hca.
    * by rw length_map.
    * by rw length_map.
- move=> m acc [Hacc _] h Hd.
  inversion Hd as [| | | | |acc' t p Hdacc| | |]; subst => /= Hc.
  exact: da_proj (Hacc _ Hdacc Hc).
- move=> kn h Hd; inversion Hd; subst => _ /=; exact: da_const.
Qed.

End DenoteLiftK.

(** ** Denotations at depth [K + n] of values below [K], under [j] new binders *)

Lemma reindex_liftk K n j v :
  levels_lt K v -> reindex (K + j + n) v = ren_val (lren j n) (reindex (K + n) v).
Proof.
move=> Hv; rw /reindex (ren_comp_all _ _).1.
have [H _] := ren_ext_lt_all K (fun l => K + j + n - S l) (lren j n \o (fun l => K + n - S l))
  ltac:(move=> l Hl /=; rw /lren; case: Nat.leb_spec; lia).
exact: H Hv.
Qed.

Lemma den_liftk Σ K n j v t :
  den Σ (K + n) v t -> ok K v -> den Σ (K + j + n) v (lift j n t).
Proof.
rw /den => Hd /andP [Hc Hl]; rw reindex_liftk //.
by apply: (denote_liftk_all Σ j n).1 => //; rw /reindex codeok_ren.
Qed.

Lemma Forall2_den_liftk Σ K n j vs ts :
  Forall2 (den Σ (K + n)) vs ts -> forallb (ok K) vs ->
  Forall2 (den Σ (K + j + n)) vs (map (lift j n) ts).
Proof.
elim=> //= v t vs' ts' Hd _ IH /andP [Hv Hvs].
by constructor; [exact: den_liftk | exact: IH].
Qed.

(** The denotations of fresh variables are determined. *)
Lemma den_fresh_inv Σ k m ts : Forall2 (den Σ (k + m)) (fresh k m) ts -> ts = rels m.
Proof.
elim: m k ts => [|m IH] k ts /=; first by move=> H; inversion H.
move=> H; inversion H as [|? t ? ts' Hd Hts]; subst.
have E : S k + m = k + S m by lia.
rw -E in Hts; rw (IH _ _ Hts).
move: Hd; rw /den /reindex /= => Hd.
inversion Hd as [| | | |? ? h ts0 Hda Hts0| | | | | | | | | | |]; subst.
inversion Hts0; subst; inversion Hda; subst => /=.
by congr (_ :: _); congr tRel; lia.
Qed.

Lemma denv_liftk Σ K n j ι ρv σ :
  denv Σ (K + n) ι ρv σ -> forallb (ok K) ρv -> denv Σ (K + j + n) ι ρv (map (lift j n) σ).
Proof.
case: ι => [u [σ1 [H Hs]]|H] Ho /=; last exact: Forall2_den_liftk.
by exists (map (lift j n) σ1); split; [exact: Forall2_den_liftk | exact: isubst_map].
Qed.

Lemma denv_fresh_inv Σ K n ι ρv σ : denv Σ (K + n) ι (List.rev (fresh K n) ++ ρv) σ ->
  exists σ2, σ = List.rev (rels n) ++ σ2 /\ denv Σ (K + n) ι ρv σ2.
Proof.
have H : forall σ0, Forall2 (den Σ (K + n)) (List.rev (fresh K n) ++ ρv) σ0 ->
    exists σ2, σ0 = List.rev (rels n) ++ σ2 /\ Forall2 (den Σ (K + n)) ρv σ2.
  move=> σ0 /Forall2_app_inv_l [σ1 [σ2 [H1 [H2 ->]]]]; exists σ2; split => //.
  have := Forall2_rev _ _ _ _ _ H1; rw List.rev_involutive (Nat.add_comm K n).
  rw (Nat.add_comm n K) => /den_fresh_inv <-.
  by rw List.rev_involutive.
case: ι => [u [σ1 [/H [σ2 [-> H2]] [->|[σ3 ->]]]]|/H //].
- by exists σ2; split => //; exists σ2; split => //; left.
- exists (σ2 ++ ipoison :: σ3); rw app_assoc; split => //.
  by exists σ2; split => //; right; exists σ3.
Qed.

Lemma fresh_add k a b : fresh k (a + b) = fresh k a ++ fresh (k + a) b.
Proof.
elim: a k => [|a IH] k /=; first by rw Nat.add_0_r.
by rw IH (_ : S k + a = k + S a) //; lia.
Qed.

Section Clos.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
(** Genlambda's dummy for an erased parameter has a denotation (Denote.v). *)
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** The function slots ([ReadyDefs.slots_ok]). *)
Variable (sl : nat -> Prop).
Let Hcc := ccode_soundness Σ wfΣ.
Let Hccons := ccode_consts Σ wfΣ HPT.
Local Abbreviation fixok := (fixok (ccode Σ)).
Local Abbreviation swok := (swok (ccode Σ)).
Local Abbreviation atom_swok := (atom_swok (ccode Σ)).
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation wrong := (wrong (ccode Σ)).
Local Abbreviation wrong_apply := (wrong_apply (ccode Σ)).

(** ** Weakening *)

Lemma clos_typed_weaken K j ρ n b : clos_typed Σ sl K ρ n b -> clos_typed Σ sl (K + j) ρ n b.
Proof.
move=> [Hn [Hoρ [Hfρ [Hsρ [Hb [Hkb [Ξ [ρv [ι [σ [t [Eρ [HΞ [Hσ [Ht [Hcl [[T HT] Hsl]]]]]]]]]]]]]]]]].
split => //; split; first by apply: forallb_ok_mono Hoρ; lia.
do 4 (split => //).
have Hoρv : forallb (ok K) ρv by move: Hoρ; rw Eρ forallb_app => /andP [].
have [σ2 [Eσ H2]] := denv_fresh_inv _ _ _ _ _ _ Hσ; subst σ.
set Γ := skipn n Ξ; set Γ' := firstn n Ξ.
have HΓ' : #|Γ'| = n by rw /Γ' length_firstn; lia.
have EΞ : Ξ = Γ ,,, Γ' by rw /Γ /Γ' /app_context firstn_skipn.
have Hlσ : #|List.rev (rels n) ++ map (lift j n) σ2| = #|List.rev (rels n) ++ σ2|.
  by rw !length_app length_map.
exists (Γ ,,, sprop_ctx j ,,, lift_context j 0 Γ'), ρv, ι,
  (List.rev (rels n) ++ map (lift j n) σ2), (lift j (#|List.rev (rels n) ++ σ2| + n) t).
split => //.
split; first by rw !app_context_length lift_context_length sprop_ctx_length HΓ' /Γ length_skipn; lia.
split.
  have Hf := Forall2_rev _ _ _ _ _ (den_fresh Σ (K + j) n).
  move: (denv_liftk Σ K n j _ _ _ H2 Hoρv); case: (ι) => [u [σ1 [H Hs]]|H] /=;
    last exact: Forall2_app.
  by exists (List.rev (rels n) ++ σ1); split; [exact: Forall2_app | exact: isubst_app].
split.
  case: Hcl => [Eι|Hc]; last by rw lift_closed //; apply: (closed_upwards _ Hc); lia.
  subst ι; have Hl2 := Forall2_length H2.
  apply: otr_lift Ht; apply: (closedL_up _ _ _ Hb).
  by rw Eρ /= app_nil_r length_app List.length_rev length_rels; lia.
split.
  case: Hcl => [->|Hc]; [by left|right].
  by rw Hlσ lift_closed //; apply: (closed_upwards _ Hc); lia.
have Hw : wf_local_x Σ (Γ ,,, sprop_ctx j).
  apply: (wf_local_x_sprop Σ).
  have Hw0 := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT HT.
  rw EΞ in Hw0; exact: (All_local_env_app_inv Hw0).1.
rw EΞ in HT; have := rmb_weakening_typing MB Σ (wfΣ := wfΣ) Γ Γ' (sprop_ctx j) _ _ HPT Hw HT.
rw sprop_ctx_length HΓ' distr_lift_subst map_app inst_term_lift.
rw (map_rev (lift j n)) map_lift_rels //.
move=> H; split; first by exists (lift j n T).
have -> : n = #|lift_context j 0 Γ'| by rw lift_context_length HΓ'.
rw /app_context skipn_all_app; apply: (slots_ok_app Σ wfΣ HPT) => //.
exact: (wf_local_x_closed Σ wfΣ HPT (MB := MB) _ Hw).
Qed.

(** ** Iterated products *)

Lemma app_rel0_typed Ξ t na A B :
  Σ ;;; Ξ |-x t : tProd na A B -> Σ ;;; Ξ ,, vass na A |-x tApp (lift0 1 t) (tRel 0) : B.
Proof.
move=> Ht.
have Hw : wf_local_x Σ (Ξ ,, vass na A).
  have [_ [s [Hs _]]] := rmb_validity MB Σ (wfΣ := wfΣ) _ _ _ HPT Ht.
  have [s1 [s2 [_ HB _]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT Hs.
  exact: (rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT HB).
have Hl := rmb_weakening MB Σ (wfΣ := wfΣ) Ξ [vass na A] t _ HPT Hw Ht; rw /= in Hl.
have Hx : Σ ;;; Ξ ,, vass na A |-x tRel 0 : lift0 1 A.
  exact: (@typeg_Rel _ cumulx Σ _ 0 _ Hw erefl).
have := type_App'_x (MB := MB) (wfΣ := wfΣ) Σ (prim_env HPT) _ _ _ _ _ _ Hl Hx.
by rw /subst1 subst_rel0_lift_id.
Qed.

(** A well-typed function of [n] arguments ([lam_like]) applied to [n]
    fresh variables is well typed under [n] binders. *)
Lemma lam_like_spine n : forall Ξ t T, lam_like Σ n t -> Σ ;;; Ξ |-x t : T ->
  exists Δ, #|Δ| = n /\ welltyped_x Σ (Ξ ,,, Δ) (mkApps (lift0 n t) (rels n)).
Proof.
elim: n => [|n IH] Ξ t T HL HT.
  by exists []; split => //=; rw lift0_p; exact: iswelltyped_x HT.
have [na [A [B [Hr]]]] := lam_like_type_prod Σ wfΣ HPT Ξ n t T HL HT.
have Happ := app_rel0_typed _ _ _ _ _
  (type_reduction_x (MB := MB) (SR := SR) (wfΣ := wfΣ) Σ _ _ _ _ HPT HT (redp_redx _ _ _ _ Hr)).
have HL' : lam_like Σ n (tApp (lift0 1 t) (tRel 0)).
  by have := lam_like_app _ _ _ (tRel 0) (lam_like_lift _ _ 0 1 _ HL); rw /= Nat.sub_0_r.
have [Δ [HΔ Hw]] := IH _ _ _ HL' Happ.
exists (Δ ++ [vass na A]); split; first by rw length_app HΔ /=; lia.
move: Hw; rw /app_context -app_assoc /= simpl_lift; [|lia|lia].
by rw Nat.add_0_r Nat.add_1_r.
Qed.


(** ** Typed values are ready *)

Lemma list_ready K Ξ vs ts : #|Ξ| = K -> slots_ok Σ sl Ξ ->
  Forall (fun v => typed_at Σ sl K v -> ok K v -> swok v -> vready Σ sl K v) vs ->
  Forall2 (den Σ K) vs ts -> Forall (welltyped_x Σ Ξ) ts -> forallb (ok K) vs -> forallb swok vs ->
  forall v, In v vs -> vready Σ sl K v.
Proof.
move=> HK Hsl HP H2; elim: H2 HP => [|v t vs' ts' Hd _ IH] HP Hw Ho Hs w //=.
inversion HP as [|? ? Hv HP']; subst; inversion Hw as [|? ? Ht Hw']; subst.
move: Ho Hs => /= /andP [Hov Hovs] /andP [Hsv Hsvs] [<-|Hin].
- by apply: Hv => //; exists Ξ, t.
- exact: IH.
Qed.

Lemma inst_term_sat ι n t :
  inst_term ι (mkApps (lift0 n t) (rels n)) = mkApps (lift0 n (inst_term ι t)) (rels n).
Proof. by rw inst_term_mkApps inst_term_lift inst_term_rels. Qed.

Lemma den_clos_inv K ρ n b t : den Σ K (Vclos ρ n b) t ->
  exists ρv ι σ t0, ρ = ρv ++ inst_slot ι /\ t = subst σ 0 (inst_term ι t0) /\
    denv Σ K ι ρv σ /\ 0 < n /\ lam_like Σ n t0 /\
    otr Σ (mkApps (lift0 n t0) (rels n)) b /\ (ι = None \/ closedn #|σ| t0).
Proof.
rw /den /reindex /= => Hd.
inversion Hd as [? σ t0 ? ? Hρ Hn HL Hb| | | | | | | |? u σ1 σ t0 ? ? Hρ Hs Hn HL Hb Hc| | | | | | |]; subst.
- exists ρ, None, σ, t0; rw /= app_nil_r; do 2 (split => //).
  split; first exact: (Forall2_den_reindex Σ K ρ σ).2.
  by do 3 (split => //); left.
- match goal with E : _ ++ [Vuinst _] = map _ ρ |- _ => have [ρv [-> E0]] := map_reindex_snoc _ _ _ _ (esym E) end.
  exists ρv, (Some u), σ, t0; do 2 (split => //).
  split; first by match goal with Hs : isubst ?s1 _ |- _ =>
    exists s1; split => //; apply/Forall2_den_reindex; rw E0 end.
  by do 3 (split => //); right.
Qed.

Lemma den_block_inv K tag vs t : den Σ K (Vblock tag vs) t ->
  (exists f ts, t = mkApps f ts /\ Forall2 (den Σ K) vs ts) \/
  (exists vd A ρv ι σ n b na B0, vs = [vd; Vclos (ρv ++ inst_slot ι) n b] /\
     t = tProd na A (subst σ 1 (inst_term ι B0)) /\
     den Σ K vd A /\ denv Σ K ι ρv σ /\ 0 < n /\ lam_like Σ (n - 1) B0 /\
     otr Σ (mkApps (lift0 (n - 1) B0) (rels (n - 1))) b /\ (ι = None \/ closedn (S #|σ|) B0)).
Proof.
rw /den /reindex /= => Hd.
inversion Hd as [| |ind c u pars vs0 ts mib oib cdecl tag0 Hi Hp Ha Hpos Hvs
                |vd A ρ σ n b na B0 HdA Hρ Hn HB0 Hb| | | | |
                |vd A ρ u σ1 σ n b na B0 HdA Hρ Hs Hn HB0 Hb Hc| | | | | |]; subst.
- left; exists (mkApps (tConstruct ind c u) pars), ts; split; first by rw mkApps_app.
  exact: (Forall2_den_reindex Σ K vs ts).2.
- right; clear Hd; case: vs H0 => [|x [|y [|? ?]]] //= [Ex Ey].
  case: y Ey => //= ρ0 n0 b0 [Eρ En Eb]; subst.
  exists x, A, ρ0, None, σ, n0, b0, na, B0; rw /= app_nil_r; do 2 (split => //); split => //.
  split; first exact: (Forall2_den_reindex Σ K ρ0 σ).2.
  by do 3 (split => //); left.
- right; clear Hd; case: vs H0 => [|x [|y [|? ?]]] //= [Ex Ey].
  case: y Ey => //= ρ0 n0 b0 [Eρ En Eb]; subst.
  have [ρv [-> E0]] := map_reindex_snoc _ _ _ _ (esym Eρ).
  exists x, A, ρv, (Some u), σ, n0, b0, na, B0; do 2 (split => //); split => //.
  split; first by match goal with Hs : isubst ?s1 _ |- _ =>
    exists s1; split => //; apply/Forall2_den_reindex; rw E0 end.
  by do 3 (split => //); right.
Qed.

Lemma da_switch_inv K acc ci ρ pt brs h :
  denote_atom Σ (ren_atom (fun l => K - S l) (Aswitch acc ci ρ pt brs)) h ->
  exists ρv ι σ p tbrs mib oib lt ns lbs cs bs t,
    ρ = ρv ++ inst_slot ι /\ den Σ K acc t /\ denv Σ K ι ρv σ /\
    lookup_inductive Σ (ci_ind ci) = Some (mib, oib) /\ ci_npar ci = ind_npars mib /\
    is_assumption_context (pcontext p) /\ otr Σ (preturn p) lt /\ #|ns| = #|pcontext p| /\
    Forall2 (fun br lb => otr Σ (bbody br) lb) tbrs lbs /\
    lambda_of_branches (ind_ctors oib) tbrs (map Some lbs) = Some (cs, bs) /\
    pt = mkLlam ns lt /\ brs = mk_lam_branches cs bs /\
    (ι = None \/ test_predicate_k (fun _ => true) closedn #|σ| p && test_branches_k p closedn #|σ| tbrs) /\
    h = tCase ci (map_predicate_k id (subst σ) 0 (inst_pred ι p)) t
          (map_branches_k (subst σ) id 0 (inst_brs ι tbrs)).
Proof.
move=> Hd; inversion Hd as [|acc' t ? ? σ p tbrs mib oib lt ns lbs cs bs Hdacc Hρ Hi Hnp Hass Hlt Hns Hlbs Eb
  | | | | |
  |acc' t ? ? u σ1 σ p tbrs mib oib lt ns lbs cs bs Hdacc Hρ Hs Hi Hnp Hass Hlt Hns Hlbs Eb Hcp Hcb|]; subst.
- exists ρ, None, σ, p, tbrs, mib, oib, lt, ns, lbs, cs, bs, t; rw /= app_nil_r.
  split => //; split => //; split; first exact: (Forall2_den_reindex Σ K ρ σ).2.
  by do 9 (split => //); split; [left|].
- match goal with E : _ ++ [Vuinst _] = map _ ρ |- _ => have [ρv [-> E0]] := map_reindex_snoc _ _ _ _ (esym E) end.
  exists ρv, (Some u), σ, p, tbrs, mib, oib, lt, ns, lbs, cs, bs, t.
  split => //; split => //; split; first by match goal with Hs : isubst ?s1 _ |- _ =>
    exists s1; split => //; apply/Forall2_den_reindex; rw E0 end.
  by do 9 (split => //); split; [right; apply/andP|].
Qed.

Lemma da_fix_inv K acc ρ defs i args h :
  denote_atom Σ (ren_atom (fun l => K - S l) (Afix acc ρ defs i args)) h ->
  exists ρv ι σ mfix tacc ts d,
    ρ = ρv ++ inst_slot ι /\ den Σ K acc tacc /\ denv Σ K ι ρv σ /\ otr_defs Σ mfix defs /\
    Forall2 (den Σ K) args ts /\ nth_error defs i = Some d /\ #|args| = lf_rarg d /\
    (ι = None \/ closedn #|σ| (tFix mfix i)) /\
    h = mkApps (subst σ 0 (inst_term ι (tFix mfix i))) (ts ++ [tacc]).
Proof.
move=> Hd; inversion Hd as [| | | |? tacc ? σ mfix ? ? ? ts d Hdacc Hdρ Hdefs Hdargs Hnth Hlen'| | |
  |? tacc ? u σ1 σ mfix ? ? ? ts d Hdacc Hdρ Hs Hdefs Hdargs Hnth Hlen' Hcf]; subst.
- exists ρ, None, σ, mfix, tacc, ts, d; rw /= app_nil_r.
  split => //; split => //; split; first exact: (Forall2_den_reindex Σ K ρ σ).2.
  split => //; split; first exact: (Forall2_den_reindex Σ K args ts).2.
  rw length_map in Hlen'; by do 3 (split => //); left.
- match goal with E : _ ++ [Vuinst _] = map _ ρ |- _ => have [ρv [-> E0]] := map_reindex_snoc _ _ _ _ (esym E) end.
  exists ρv, (Some u), σ, mfix, tacc, ts, d.
  split => //; split => //; split; first by match goal with Hs : isubst ?s1 _ |- _ =>
    exists s1; split => //; apply/Forall2_den_reindex; rw E0 end.
  split => //; split; first exact: (Forall2_den_reindex Σ K args ts).2.
  rw length_map in Hlen'; by do 3 (split => //); right.
Qed.

Lemma typed_vready_arr K es d :
  Forall (fun v => typed_at Σ sl K v -> ok K v -> swok v -> vready Σ sl K v) es ->
  (typed_at Σ sl K d -> ok K d -> swok d -> vready Σ sl K d) ->
  typed_at Σ sl K (Varr es d) -> ok K (Varr es d) -> swok (Varr es d) -> vready Σ sl K (Varr es d).
Proof using wfΣ HPT MB SR sl.
move=> IHes IHd [Ξ [t [HK [Hd [Hw Hsl]]]]]; rw ok_arr => /andP [Hoe Hod] /= /andP [Hse Hsd].
have [u [ty [td [ts [Et [Hts Htd]]]]]] :
    exists u ty td ts, t = arr_lit u ty td ts /\ Forall2 (den Σ K) es ts /\ den Σ K d td.
{ move: Hd; rw /den /reindex /= => H; inversion H; subst.
  do 4 eexists; split; first reflexivity.
  by split; [exact/Forall2_den_reindex|]. }
subst t; have := wt_arr_lit Σ _ _ _ _ _ _ _ Hw => /(_ wfΣ HPT MB) [Hwd Hwl].
apply: rd_arr.
- exact: list_ready HK Hsl IHes Hts Hwl Hoe Hse.
- by apply: IHd => //; exists Ξ, td.
Qed.

Lemma typed_vready_all K :
  (forall v, typed_at Σ sl K v -> ok K v -> swok v -> vready Σ sl K v) /\
  (forall a, forall Ξ h, #|Ξ| = K -> slots_ok Σ sl Ξ -> denote_atom Σ (ren_atom (fun l => K - S l) a) h ->
     welltyped_x Σ Ξ h -> atom_codeok a -> atom_levels_lt K a -> atom_swok a -> aready Σ sl K a).
Proof.
apply: value_atom_ind.
- move=> ρ n b _ [Ξ [t [HK [Hd [[T HT] Hsl]]]]] /andP [/= /andP [Hcρ Hcb] Hlρ] /andP [Hsρ Hkb].
  have [ρv [ι [σ [t0 [Eρ [Et [Hρ' [Hn [HL [Hb Hcl]]]]]]]]]] := den_clos_inv _ _ _ _ _ Hd; subst t.
  apply: rd_clos.
  have Hoρ : forallb (ok K) ρ by rw ok_split Hcρ.
  have Hoρv : forallb (ok K) ρv by move: Hoρ; rw Eρ forallb_app => /andP [].
  have [Δ [HΔ Hw]] := lam_like_spine n Ξ _ T (lam_like_subst _ σ 0 _ _ (lam_like_inst_term _ ι _ _ HL)) HT.
  do 2 (split => //); split; first exact: forallb_swok_fixok.
  do 3 (split => //).
  exists (Ξ ,,, Δ), ρv, ι, (List.rev (rels n) ++ map (lift0 n) σ),
    (lift n (n + #|σ|) (mkApps (lift0 n t0) (rels n))).
  have Hlσ : #|List.rev (rels n) ++ map (lift0 n) σ| = n + #|σ|.
    by rw length_app List.length_rev length_rels length_map.
  split => //.
  split; first by rw app_context_length HΔ HK; lia.
  split; first exact: denv_fresh.
  split.
    case: Hcl => [Eι|Hc]; last by rw lift_closed //; apply: closedn_lift_rels.
    by subst ι; apply: otr_lift Hb; move: Hcb; rw Eρ /= app_nil_r -(Forall2_length Hρ').
  split.
    case: Hcl => [->|Hc]; [by left|right].
    by rw Hlσ lift_closed //; apply: closedn_lift_rels.
  rw inst_term_lift inst_term_sat.
  have E1 := subst_peel σ n 0 (lift0 n (inst_term ι t0)); rw /= in E1.
  have E2 := commut_lift_subst_rec (inst_term ι t0) σ n 0 0 (le_n 0); rw /= in E2.
  have E3 := subst_rels (rels n) (map (lift0 n) σ); rw length_rels in E3.
  rw lift_mkApps map_lift_rels; last lia.
  split; first by rw subst_mkApps E3 E1 -E2.
  by rw -HΔ /app_context skipn_all_app.
- by move=> tag *; apply: rd_int.
- move=> tag vs IH [Ξ [t [HK [Hd [Hw Hsl]]]]] Ho /= Hs.
  move: Ho; rw ok_block => Ho.
  case/den_block_inv: Hd => [[f [ts [Et Hts]]]|
    [vd [A [ρv [ι [σ [n [b [na [B0 [Evs [Et [HdA [Hρ [Hn [HB0 [Hb Hcl]]]]]]]]]]]]]]]]].
    subst t; have [_ Hwts] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ Hw.
    by apply: rd_block; exact: list_ready HK Hsl IH Hts Hwts Ho Hs.
  subst vs t; move/Forall_cons_iff: IH => [IHvd _].
  move: Ho Hs => /= /andP [Hovd /andP [/andP [/= /andP [Hcρ Hcb] Hlρ] _]]
    /andP [Hsvd /andP [/andP [Hsρ Hkb] _]].
  have Hoρ : forallb (ok K) (ρv ++ inst_slot ι) by rw ok_split Hcρ.
  have Hoρv : forallb (ok K) ρv by move: Hoρ; rw forallb_app => /andP [].
  move: Hw => [T HT].
  have [s1 [s2 [_ HB _]]] := rmb_inversion_Prod MB Σ (wfΣ := wfΣ) _ _ _ _ _ HPT HT.
  have En : n = 1.
    move: HB0; case E: (n - 1) => [|m] HB0'; first lia.
    exfalso; have HL := lam_like_subst _ σ 1 _ _ (lam_like_inst_term _ ι _ _ HB0').
    have [na' [A' [B' [/redp_redx Hr]]]] := lam_like_type_prod Σ wfΣ HPT _ _ _ _ HL HB.
    by move: (rmb_invert_redx_sort MB Σ (wfΣ := wfΣ) _ _ _ HPT Hr).
  subst n; move: Hb; rw /= lift0_p => Hb.
  apply: rd_block => w /= [<-|[<-|[]]].
    apply: IHvd => //; exists Ξ, A; do 3 (split => //).
    exact: (welltyped_prod_dom Σ wfΣ _ HPT _ _ _ (iswelltyped_x HT)).
  apply: rd_clos; do 2 (split => //); split; first exact: forallb_swok_fixok.
  do 3 (split => //).
  exists (Ξ ,, vass na A), ρv, ι, (List.rev (rels 1) ++ map (lift0 1) σ), (lift 1 (0 + 1 + #|σ|) B0).
  split => //.
  split; first by rw /= HK; lia.
  split; first exact: denv_fresh.
  split.
    case: Hcl => [Eι|Hc]; last by rw lift_closed //; apply: (closed_upwards _ Hc); lia.
    by subst ι; apply: otr_lift Hb; move: Hcb; rw /= app_nil_r -(Forall2_length Hρ).
  split.
    case: Hcl => [->|Hc]; [by left|right].
    by rw /= length_map lift_closed //; apply: (closed_upwards _ Hc); lia.
  by rw inst_term_lift subst_peel; split; first exists (tSort s2).
- move=> a args IHa IH [Ξ [t [HK [Hd [Hw Hsl]]]]] /andP [/= /andP [Hca Hcargs] /andP [Hla Hlargs]]
    /= /andP [Hsa Hsargs].
  move: Hd; rw /den /reindex /= => Hd.
  move: HK; inversion Hd as [| | | |? ? h ts Hda Hts| | | | | | | |? u ? ts Hts|? u ? ts Hts|? u ? ts Hts |];
    subst => HK.
    have [Hwh Hwts] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ Hw.
    apply: rd_accu; first exact: IHa Ξ h HK Hsl Hda Hwh Hca Hla Hsa.
    apply: list_ready HK Hsl IH _ Hwts _ Hsargs; first exact: (Forall2_den_reindex Σ K args ts).2.
    by rw ok_split Hcargs Hlargs.
  all: case: args IH Hcargs Hlargs Hsargs H0 Hd => [|x args'] //= IH Hcargs Hlargs Hsargs [Ex Eargs] Hd;
    subst args0.
  all: case: x Ex IH Hcargs Hlargs Hsargs Hd => //= u' _ /Forall_cons_iff [_ IH] /= Hcargs Hlargs Hsargs _.
  all: have [_ Hwts] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ Hw.
  all: apply: rd_accu; first by case: a H {IHa Hca Hla Hsa} => //= *; constructor.
  all: move=> w /= [<-|Hin]; first exact: rd_uinst.
  all: have Hts' := (Forall2_den_reindex Σ K args' ts).2 Hts.
  all: have Ho : forallb (ok K) args' by rw ok_split Hcargs Hlargs.
  all: exact: list_ready HK Hsl IH Hts' Hwts Ho Hsargs _ Hin.
- move=> ρ defs i args _ IH Ht Ho Hs.
  apply: rd_fix; first by split.
  move: Ht => [Ξ [t [HK [Hd [Hw Hsl]]]]].
  move: Hd; rw /den /reindex /= => Hd.
  move: HK; inversion Hd as [| | | | |? σ mfix ? ? ? ts Hρ Hdefs Hargs| | | | |? ? σ1 σ mfix ? ? ? ts Hρ Hs1 Hdefs Hargs
    | | | | |]; subst => HK.
  all: have [_ Hwts] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ Hw.
  all: move: Ho Hs => /andP [/= /andP [_ Hcargs] /andP [_ Hlargs]] /= /andP [/andP [/andP [_ Hsargs] _] _].
  all: apply: list_ready HK Hsl IH _ Hwts _ Hsargs; first exact: (Forall2_den_reindex Σ K args ts).2.
  all: by rw ok_split Hcargs Hlargs.
- move=> ρ defs i args _ IH Ht Ho Hs.
  apply: rd_cofix; first by split.
  move: Ht => [Ξ [t [HK [Hd [Hw Hsl]]]]].
  move: Hd; rw /den /reindex /= => Hd.
  move: HK; inversion Hd as [| | | | | |? σ mfix ? ? ? ts Hρ Hdefs Hargs| | | | |? ? σ1 σ mfix ? ? ? ts Hρ Hs1 Hdefs Hargs
    | | | |]; subst => HK.
  all: have [_ Hwts] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ Hw.
  all: move: Ho Hs => /andP [/= /andP [_ Hcargs] /andP [_ Hlargs]] /= /andP [/andP [/andP [_ Hsargs] _] _].
  all: apply: list_ready HK Hsl IH _ Hwts _ Hsargs; first exact: (Forall2_den_reindex Σ K args ts).2.
  all: by rw ok_split Hcargs Hlargs.
- by move=> *; exact: rd_uinst.
- exact: typed_vready_arr.
- by move=> *; exact: ard_rel.
- move=> acc ci ρ pt brs IHacc _ Ξ h HK Hsl /= Hda Hwh /= Hc Hl Hs.
  move: Hc Hl => /andP [/andP [/andP [Hcacc Hcρ] Hpt] Hbrs] /andP [Hlacc Hlρ].
  have [a [args Eacc]] : exists a args, acc = Vaccu a args.
    by case: (acc) Hs => //= a args _; exists a, args.
  subst acc; move: Hs => /= /andP [/andP [/andP [Hsacc Hsρ] Hkpt] Hkbrs].
  have [ρv [ι [σ [p [tbrs [mib [oib [lt [ns [lbs [cs [bs [t [Eρ [Hdacc [Hρ [Hi [Hnp [Hass
    [Hlt [Hns [Hlbs [Eb [Ept [Ebrs [Hcl Eh]]]]]]]]]]]]]]]]]]]]]]]]]] :=
    da_switch_inv K (Vaccu a args) ci ρ pt brs h Hda.
  subst h.
  apply: ard_switch.
  + apply: IHacc => //.
      exists Ξ, t; do 3 (split => //).
      exact: (welltyped_case_scrut Σ wfΣ _ HPT _ _ _ _ Hwh).
    by rw /ok Hcacc Hlacc.
  + (* the scrutinee has an applied inductive type, a slot a product type *)
    move=> [m [Em Hm]]; case: Em => ? ?; subst a args.
    move: Hdacc; rw /den /reindex -HK => /= Hdacc.
    inversion Hdacc as [| | | |? ? h0 ts0 Hda0 Hts0| | | | | | | | | | |]; subst.
    inversion Hts0; subst; inversion Hda0; subst.
    have [u [iargs [Ht]]] := case_scrut_ind Σ wfΣ HPT Ξ _ _ _ _ Hwh.
    exact: (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ #|Ξ| erefl Hsl m _ _ _ Hm Ht).
  + split; first by rw ok_split Hcρ Hlρ.
  split; first exact: forallb_swok_fixok.
  do 5 (split => //).
  exists Ξ, ρv, ι, σ, p, tbrs, mib, oib, lt, ns, lbs, cs, bs, t.
  by do 14 (split => //).
- by move=> *; exact: ard_sort.
- by move=> *; exact: ard_ind.
- move=> acc ρ defs i args IHacc _ IHargs Ξ h HK Hsl /= Hda Hwh /= Hc Hl Hs.
  move: Hc Hl Hs => /andP [/andP [/andP [Hcacc Hcρ] Hcdefs] Hcargs]
    /andP [/andP [Hlacc Hlρ] Hlargs] /andP [/andP [/andP [/andP [Hva Hsacc] Hsρ] Hsargs] Hkdefs].
  have [a0 [args0 Eacc]] : exists a0 args0, acc = Vaccu a0 args0.
    by case: (acc) Hva => //= a0 args0 _; exists a0, args0.
  subst acc.
  have [ρv [ι [σ [mfix [tacc [ts [d [Eρ [Hdacc [Hdρ [Hdefs [Hdargs [Hnth [Hlen' [Hcl Eh]]]]]]]]]]]]]]] :=
    da_fix_inv K (Vaccu a0 args0) ρ defs i args h Hda.
  subst h.
  move: Hwh; rw mkApps_app => Hwh.
  have [Hwf Hlast] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ Hwh.
  move/Forall_cons_iff: Hlast => [Htacc _].
  have [_ Hwts] := welltyped_mkApps_inv Σ wfΣ _ HPT _ _ Hwf.
  apply: ard_fix.
  + apply: IHacc => //; last by rw /ok Hcacc Hlacc.
    by exists Ξ, tacc.
  + (* the recursive argument has an applied inductive type, a slot a product type *)
    move=> [m [Eacc Hm]]; case: Eacc => ? ?; subst a0 args0.
    move: Hdacc; rw /den /reindex -HK => /= Hdacc.
    inversion Hdacc as [| | | |? ? h0 ts0 Hda0 Hts0| | | | | | | | | | |]; subst.
    inversion Hts0; subst; inversion Hda0; subst.
    move: Hwh; rw -mkApps_app subst_inst_tFix => -[T HT].
    have [dd [Hdd [Hrarg _]]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Hnth Hdefs.
    have [d0 [Hn0 [Hr' _]]] := nth_error_inst_mfix ι _ _ _ Hdd.
    have Hn' : nth_error (msub σ (inst_mfix ι mfix)) i = Some (map_def (subst σ 0) (subst σ (#|inst_mfix ι mfix| + 0)) d0)
      by rw /msub nth_error_map Hn0.
    have Ha' : nth_error (ts ++ [tRel (#|Ξ| - S m)]) (rarg d0) = Some (tRel (#|Ξ| - S m)).
      by rw Hr' Hrarg -Hlen' (Forall2_length Hdargs) nth_error_app2 // Nat.sub_diag.
    have [ind [u [iargs [Hty _]]]] := fix_rarg_ind Σ wfΣ (prim_env HPT) Ξ _ _ _ _ _ _ Hn' Ha' HT.
    exact: (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ #|Ξ| erefl Hsl m _ _ _ Hm Hty).
  + split; last split.
    * exists Ξ, (mkApps (subst σ 0 (inst_term ι (tFix mfix i))) ts); split => //; split => //.
      have Hargs' := (Forall2_den_reindex Σ K args ts).1 Hdargs.
      rw Eρ /den; apply: den_fix_gen => //.
      by apply: ienv_inst_env; exact: denv_slot.
    * by rw /ok /= Hcρ Hcdefs Hcargs Hlρ Hlargs.
    * by rw swok_vfix Hsρ Hsargs Hnth -Hlen' Nat.leb_refl Hkdefs.
  + apply: list_ready HK Hsl IHargs Hdargs Hwts _ Hsargs.
    by rw ok_split Hcargs Hlargs.
- (* a projection stuck on an accumulator *)
  move=> n acc IHacc Ξ h HK Hsl /= Hda Hwh /= Hc Hl Hs.
  have [a [args Eacc]] : exists a args, acc = Vaccu a args.
    by case: (acc) Hs => //= a args _; exists a, args.
  subst acc; move: Hs => /= Hsacc.
  move: HK; inversion Hda as [| | | | |? t p Hdacc| | |]; subst => HK.
  apply: ard_proj.
  + apply: IHacc => //.
      exists Ξ, t; do 3 (split => //).
      exact: (welltyped_proj_scrut Σ wfΣ _ HPT _ _ Hwh).
    by rw /ok Hc Hl.
  + (* the argument has an applied inductive type, a slot a product type *)
    move=> [m [Em Hm]]; case: Em => ? ?; subst a args.
    move: Hdacc; rw -HK => /= Hdacc; inversion Hdacc as [| | | |? ? h0 ts0 Hda0 Hts0| | | | | | | | | | |]; subst.
    inversion Hts0; subst; inversion Hda0; subst.
    move: Hwh => [T /(rmb_inversion_Proj MB Σ (wfΣ := wfΣ) _ _ _ _ HPT) [u [mdecl [idecl [cdecl [pdecl [iargs [_ Ht _ _]]]]]]]].
    exact: (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ #|Ξ| erefl Hsl m _ _ _ Hm Ht).
- by move=> *; exact: ard_const.
Qed.

Theorem typed_vready K v : typed_at Σ sl K v -> ok K v -> fixok v -> swok v -> vready Σ sl K v.
Proof. by move=> Ht Ho _; exact: (typed_vready_all K).1 v Ht Ho. Qed.

(** ** Applying a typed closure to fresh variables *)

Lemma wrong_apply_clos ρ n b vs : wrong_apply sl (Vclos ρ n b) vs ->
  n < #|vs| \/ (#|vs| = n /\ wrong sl (List.rev vs ++ ρ) b).
Proof.
move=> H; inversion H; subst.
all: first [ by right
           | match goal with Hf : ~ is_fun _ |- _ => by exfalso; exact (Hf I) end
           | left; match goal with Hne : ?l <> [] |- _ =>
               destruct l; [by case: Hne | rw length_app /=; lia] end ].
Qed.

Lemma apply_ok_clos ρ n b vs w : apply_ok (Vclos ρ n b) vs w ->
  (#|vs| = n /\ eval_ok (List.rev vs ++ ρ) b w) \/
  (#|vs| < n /\ w = Vclos (List.rev vs ++ ρ) (n - #|vs|) b) \/ n < #|vs|.
Proof.
move=> H; inversion H; subst.
all: first [ by left
           | by right; left
           | right; right; match goal with Hne : ?l <> [] |- _ =>
               destruct l; [by case: Hne | rw length_app /=; lia] end ].
Qed.

Theorem clos_reentry K ρ n b m :
  clos_typed Σ sl K ρ n b -> 0 < m -> m <= n ->
  ~ wrong_apply sl (Vclos ρ n b) (fresh K m) /\
  (forall w, apply_ok (Vclos ρ n b) (fresh K m) w -> vready Σ sl (K + m) w).
Proof.
move=> Hc Hm Hmn.
have [Hn [Hoρ [Hfρ [Hsρ [Hb [Hkb [Ξ [ρ0 [ι [σ [t [Eρ [HΞ [Hσ [Ht [Hic [[T HT] Hsl]]]]]]]]]]]]]]]]] := Hc.
have Hie : ienv Σ (K + n) (List.rev (fresh K n) ++ ρ) σ ι.
  by rw Eρ app_assoc; exact: denv_slot.
have Hicl : iclosed ι #|σ| t by case: (ι) Hic => [u [//|]|].
move: HT; rw /= => HT.
pose proof (slots_ok_skipn Σ wfΣ HPT (MB := MB) sl Ξ n (typed_ctx_closed Σ wfΣ HPT (MB := MB) _ _ _ HT) Hsl) as HslΞ.
have Hoe : forallb (ok (K + n)) (List.rev (fresh K n) ++ ρ).
  rw forallb_rev_app ok_fresh /=; last lia.
  apply: forallb_ok_mono Hoρ; lia.
have Hce : forallb codeok (List.rev (fresh K n) ++ ρ) by move: Hoe; rw ok_split => /andP [].
have Hfe : forallb fixok (List.rev (fresh K n) ++ ρ) by rw forallb_rev_app fixok_fresh.
have Hse : forallb swok (List.rev (fresh K n) ++ ρ) by rw forallb_rev_app swok_fresh.
have Hbe : closedL #|List.rev (fresh K n) ++ ρ| b.
  by rw length_app List.length_rev length_fresh.
split.
- move/wrong_apply_clos; rw length_fresh => -[|[Em Hwr]]; first lia.
  subst m; apply: (not_wrong_inst_ren_sl Σ wfΣ HPT Hcc Hccons Hmk sl (fun l => K + n - S l) Ξ _ _ ι t σ T _ _ Ht _
    Hic HT Hbe Hkb Hce Hfe Hwr).
  * exact: (slots_Hsl_K Σ wfΣ HPT (MB := MB) sl Ξ (K + n) HΞ HslΞ).
  * exact: (slots_Hslp_K Σ wfΣ HPT (MB := MB) sl Ξ (K + n) HΞ HslΞ).
  * exact: ienv_inst_env Hie.
- move=> w /apply_ok_clos; rw length_fresh => -[[Em He]|[[Hlt ->]|]]; last lia.
  + subst m.
    have [t' [Hr [Hd Ho]]] := eval_den_inst Σ wfΣ Hcc Hmk HPT Ξ (K + n) _ _ _ _ _ ι
      ((eval_ok_eval (ccode Σ)).1 _ _ _ He) Ht Hie Hoe Hbe Hicl (wt_in_of Σ _ _ (iswelltyped_x HT)).
    apply: typed_vready => //.
    * exists Ξ, t'; do 3 (split => //); exact: (welltyped_x_redp (SR := SR) (wfΣ := wfΣ) Σ HPT _ _ _ (iswelltyped_x HT) Hr).
    * exact: (eval_ok_fixok _ Hccons).1 _ _ _ He Hfe Hkb.
    * exact: (eval_ok_swok _ Hccons).1 _ _ _ He Hse Hkb.
  + apply: rd_clos.
    split; first lia.
    split.
      rw forallb_rev_app ok_fresh /=; last lia.
      apply: forallb_ok_mono Hoρ; lia.
    split; first by rw forallb_rev_app fixok_fresh.
    split; first by rw forallb_rev_app swok_fresh.
    split.
      by rw length_app List.length_rev length_fresh (_ : n - m + (m + #|ρ|) = n + #|ρ|) //; lia.
    split; first exact: Hkb.
    exists Ξ, (List.rev (fresh K m) ++ ρ0), ι, σ, t; split; first by rw Eρ app_assoc.
    split; first by rw HΞ; lia.
    split; last split; last split; last split; [|by []|exact: Hic|by exists T|].
    * have -> : K + m + (n - m) = K + n by lia.
      by rw app_assoc -List.rev_app_distr -fresh_add (_ : m + (n - m) = n) //; lia.
    * have Ew : is_closed_context (skipn (n - m) Ξ).
        apply: (wf_local_x_closed Σ wfΣ HPT (MB := MB)).
        have Hw0 := rmb_typing_wf_local MB Σ (wfΣ := wfΣ) _ _ _ HPT HT.
        move: Hw0; rw -[X in wf_local_x _ X](firstn_skipn (n - m) Ξ) => Hw0.
        exact: (All_local_env_app_inv (Γ := skipn (n - m) Ξ) (Γ' := firstn (n - m) Ξ) Hw0).1.
      apply: (slots_ok_skipn Σ wfΣ HPT (MB := MB) sl _ m Ew).
      rw skipn_skipn; match goal with |- context [skipn ?a Ξ] => have -> : a = n by lia end.
      exact: Hsl.
Qed.

End Clos.

End PrimTable.
