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
From VMC.Spec Require Import ArrOps PrimRed RewRules RewTyping RewPrim EtaDefs EtaBasic.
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

(** An integer rule never ends with [tRel 0]. *)
Lemma prim_step_not_app_rel0 t r : prim_step (tApp t (tRel 0)) r -> arr_step (tApp t (tRel 0)) r.
Proof.
  move E: (tApp t (tRel 0)) => t0 h; case: h E => [kn op xs res _ _|t1 u1 h] E; last by subst t1.
  elim/(@rev_ind PrimInt63.int): xs E => [|x xs _]; first by [].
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

(** The number of trailing pattern variables of the rules of a head: one
    for [make] and [set], whose last argument is any term, none
    otherwise. *)
Definition arr_ntrail (op : arr_op) : nat :=
  match op with Arraymake | Arrayset => 1 | _ => 0 end.

Definition prim_ntrail_of (kn : kername) : nat :=
  match pt_arr_op kn with Some op => arr_ntrail op | None => 0 end.

(** A rule of an integer operation has no trailing pattern variable. *)
Lemma prim_ntrail Σ kn ui ps r : pt_arr_op kn = None ->
  @rpat_rule prim_rules Σ kn ui ps r -> rpat_ntrail ps = 0.
Proof.
  move=> ha; rw /rpat_ntrail; case E: (List.rev ps) => [|[] qs] //=.
  have -> : ps = List.rev qs ++ [rp_var].
  { by have := f_equal (@List.rev _) E; rw rev_involutive. }
  move/(_ _ (rpat_inst_rel0 _)); rw rpat_fill_rel0_last mkApps_app /=.
  move/prim_step_not_app_rel0; rw -[tApp _ _]/(mkApps (mkApps (tConst kn ui) _) [tRel 0]).
  rw -mkApps_app => /arr_step_head_inv [op]; by rw ha.
Qed.

(** The conditions of [rew_rules_eta] on the rules on arrays. *)

(* lot A *)
Lemma arr_pattern Σ t u : prim_table_wf Σ -> arr_step t u ->
  ∑ kn ui ps xss r, [× t = mkApps (tConst kn ui) (map2 rpat_fill ps xss),
    u = subst0 (concat xss) r, rpat_inst ps xss, noevar r &
    forall xss', rpat_inst ps xss' ->
      prim_step (mkApps (tConst kn ui) (map2 rpat_fill ps xss')) (subst0 (concat xss') r)].
Admitted. (* INTERFACE: to prove *)

(** The auxiliary rules: only [make] and [set] have them, at a partial
    application whose type is a product. *)
(* lot A *)
Lemma prim_aux_prod (Σ : global_env_ext) Γ t T u : wf Σ -> prim_table_wf Σ ->
  Σ ;;; Γ |-x t : T -> @eta_rule prim_rules Σ t u ->
  ∑ na D B, Σ ;;; Γ |- T ⇝x* tProd na D B.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_ntrail_max Σ kn op ui ps r : prim_table_wf Σ -> pt_arr_op kn = Some op ->
  @rpat_rule prim_rules Σ kn ui ps r -> rpat_ntrail ps <= arr_ntrail op.
Admitted. (* INTERFACE: to prove *)

(* lot A *)
Lemma arr_ntrail_cover Σ t u : prim_table_wf Σ -> arr_step t u ->
  ∑ kn ui ps xss r, [× t = mkApps (tConst kn ui) (map2 rpat_fill ps xss),
    u = subst0 (concat xss) r, rpat_inst ps xss, noevar r, @rpat_rule prim_rules Σ kn ui ps r &
    prim_ntrail_of kn <= rpat_ntrail ps].
Admitted. (* INTERFACE: to prove *)

Lemma rew_rules_eta_prim : @rew_rules_eta prim_rules cf.
Proof.
  refine {| re_pattern := _; re_prim_type := _; re_aux_prod := _;
            re_ntrail _ kn := prim_ntrail_of kn;
            re_ntrail_max := _; re_ntrail_cover := _ |}.
  - move=> Σ t u HT /= h; case: h => [kn op xs res hop hr|t0 u0 h]; last exact: arr_pattern HT h.
    exists kn, [], (map rp_int xs), (map (fun _ => []) xs), (prim_res_term res).
    rw concat_nils subst_empty rpat_fill_ints; split => //.
    + by elim: xs {hop hr} => /= [|x xs ih]; constructor.
    + exact: prim_step_noevar_r hop hr.
    + move=> xss' /rpat_inst_ints ->; rw concat_nils subst_empty rpat_fill_ints.
      exact: (prim_step_intro _ _ _ _ hop hr).
  - move=> Σ k cdecl tag ui args u wfΣ hE hd hinv h.
    exact: (prim_type_no_rule Σ (wfΣ := wfΣ) hE k cdecl tag ui args u hd hinv h).
  - move=> Σ Γ t T u wfΣ HT ht h; exact: prim_aux_prod wfΣ HT ht h.
  - move=> Σ kn ui ps r HT /=; rw /prim_ntrail_of.
    case E: (pt_arr_op kn) => [op|]; first exact: arr_ntrail_max HT E.
    by move/(prim_ntrail _ _ _ _ _ E) ->.
  - move=> Σ t u HT /= h; case: h => [kn op xs res hop hr|t0 u0 h]; last exact: arr_ntrail_cover HT h.
    exists kn, [], (map rp_int xs), (map (fun _ => []) xs), (prim_res_term res).
    rw concat_nils subst_empty rpat_fill_ints; split => //.
    + by elim: xs {hop hr} => /= [|x xs ih]; constructor.
    + exact: prim_step_noevar_r hop hr.
    + move=> xss' /rpat_inst_ints ->; rw concat_nils subst_empty rpat_fill_ints.
      exact: (prim_step_intro _ _ _ _ hop hr).
    + have ha : pt_arr_op kn = None by apply: pt_op_arr_op; rw hop.
      rw /prim_ntrail_of ha; exact: Nat.le_0_l.
Qed.

#[export] Existing Instance rew_rules_eta_prim.

End Prim.
