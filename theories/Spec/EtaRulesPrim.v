(** * Eta: the integer rules satisfy the condition on left-hand sides

    [rew_rules_eta_prim]: [EtaDefs.rew_rules_eta prim_rules]. A left-hand
    side of [PrimRed.prim_step] is an operation applied to integer
    literals, patterns without variable ([re_pattern]: the right-hand
    side is the closed result), its head is an operation, not a primitive
    type ([RewPrim.prim_type_no_rule]), and its last argument is a
    literal, never [tRel 0], so there is no auxiliary rule, iterated or
    not ([re_aux_prod]) and no trailing pattern variable ([re_ntrail] is 0:
    [prim_ntrail]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping.
From VMC.Spec Require Import PrimRed RewRules RewPrim EtaDefs EtaBasic.
Import ListNotations.

Set Default Goal Selector "!".

Section Prim.
Context `{PT : prim_table} {cf : checker_flags}.

Lemma rpat_inst_ints xs xss : rpat_inst (map rp_int xs) xss -> xss = map (fun _ => []) xs.
Proof.
  elim: xs xss => [|x xs ih] xss h /=; first by inversion h.
  inversion h as [|? xs0 ? l e hl]; subst; clear h.
  by case: xs0 e => // _; rw (ih _ hl).
Qed.

Lemma rpat_fill_ints xs : map2 rpat_fill (map rp_int xs) (map (fun _ => []) xs) = map (fun i => tInt i) xs.
Proof. by elim: xs => //= x xs ->. Qed.

Lemma concat_nils {A} (xs : list A) : concat (map (fun _ => @nil term) xs) = [].
Proof. by elim: xs. Qed.

Lemma prim_step_not_app_rel0 t r : prim_step (tApp t (tRel 0)) r -> False.
Proof.
  move E: (tApp t (tRel 0)) => t0 h; case: h E => kn op xs res _ _.
  elim/(@rev_ind PrimInt63.int): xs => [|x xs _]; first by [].
  by rw map_app mkApps_app /= => -[].
Qed.

(** The instance of the patterns [ps] by [tRel 0] everywhere. *)
Definition rpat_rel0 (ps : list rpat) : list (list term) :=
  map (fun p => repeat (tRel 0) (rpat_arity p)) ps.

Lemma rpat_inst_rel0 ps : rpat_inst ps (rpat_rel0 ps).
Proof. by elim: ps => /= [|p ps ih]; constructor => //; rw repeat_length. Qed.

Lemma rpat_fill_rel0_last qs :
  map2 rpat_fill (qs ++ [rp_var]) (rpat_rel0 (qs ++ [rp_var])) =
  map2 rpat_fill qs (rpat_rel0 qs) ++ [tRel 0].
Proof. by elim: qs => //= q qs ->. Qed.

(** A rule of [prim_rules] has no trailing pattern variable. *)
Lemma prim_ntrail Σ kn ui ps r : @rpat_rule prim_rules Σ kn ui ps r -> rpat_ntrail ps = 0.
Proof.
  rw /rpat_ntrail; case E: (List.rev ps) => [|[] qs] //=.
  have -> : ps = List.rev qs ++ [rp_var].
  { by have := f_equal (@List.rev _) E; rw rev_involutive. }
  move/(_ _ (rpat_inst_rel0 _)); rw rpat_fill_rel0_last mkApps_app /=.
  by move/prim_step_not_app_rel0.
Qed.

#[export] Instance rew_rules_eta_prim : @rew_rules_eta prim_rules cf.
Proof.
  refine {| re_pattern := _; re_prim_type := _; re_aux_prod := _; re_ntrail _ _ := 0;
            re_ntrail_max := _; re_ntrail_cover := _ |}.
  - move=> Σ t u _ /= h; case: h => kn op xs res hop hr.
    exists kn, [], (map rp_int xs), (map (fun _ => []) xs), (prim_res_term res).
    rw concat_nils subst_empty rpat_fill_ints; split => //.
    + by elim: xs {hop hr} => /= [|x xs ih]; constructor.
    + exact: prim_step_noevar_r Σ _ _ (prim_step_intro _ _ _ _ hop hr).
    + move=> xss' /rpat_inst_ints ->; rw concat_nils subst_empty rpat_fill_ints.
      exact: (prim_step_intro _ _ _ _ hop hr).
  - move=> Σ k cdecl tag ui args u wfΣ hE hd hinv h.
    exact: (prim_type_no_rule Σ (wfΣ := wfΣ) hE k cdecl tag ui args u hd hinv h).
  - move=> Σ Γ t T u _ _ _ h; exfalso.
    by elim: h => {t u} [na D t r /= /prim_step_not_app_rel0|na D t r _ ih].
  - by move=> Σ kn ui ps r _ /prim_ntrail ->.
  - move=> Σ t u _ /= h; case: h => kn op xs res hop hr.
    exists kn, [], (map rp_int xs), (map (fun _ => []) xs), (prim_res_term res).
    rw concat_nils subst_empty rpat_fill_ints; split => //.
    + by elim: xs {hop hr} => /= [|x xs ih]; constructor.
    + exact: prim_step_noevar_r Σ _ _ (prim_step_intro _ _ _ _ hop hr).
    + move=> xss' /rpat_inst_ints ->; rw concat_nils subst_empty rpat_fill_ints.
      exact: (prim_step_intro _ _ _ _ hop hr).
    + exact: Nat.le_0_l.
Qed.

End Prim.
