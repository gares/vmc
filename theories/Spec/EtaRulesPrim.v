(** * Eta: the primitive rules satisfy the condition on left-hand sides

    [rew_rules_eta_prim]: [EtaDefs.rew_rules_eta prim_rules]. A left-hand
    side of [PrimRed.prim_step] on integers is an operation applied to
    integer literals, patterns without variable ([re_pattern]: the
    right-hand side is the closed result), its head is an operation, not a
    primitive type ([RewPrim.prim_type_no_rule]), and its last argument is
    a literal, never [tRel 0], so there is no auxiliary rule, iterated or
    not ([re_aux_prod]) and no trailing pattern variable ([re_ntrail] is 0:
    [prim_ntrail]). A rule on arrays ([arr_cover]) has a variable for the
    type parameter and the element argument of [make] and [set], the
    integer literal at hand for an integer argument and an array pattern
    for an array argument; only [make] and [set] end with a variable
    ([arr_ntrail]), and their auxiliary rule applies at a partial
    application of product type ([prim_aux_prod]). *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICTyping.
From VMC.Spec Require Import ArrOps PrimRed RewRules RewEvar RewTyping RewTypingClosed RewPrim
     RewMetaCumulWs RewMetaInv RewMetaInj RewMetaSubst EtaDefs EtaBasic.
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

Lemma rpat_fill_rel0_map ps :
  map2 rpat_fill ps (rpat_rel0 ps) = map (fun p => rpat_fill p (repeat (tRel 0) (rpat_arity p))) ps.
Proof. by elim: ps => //= p ps ->. Qed.

Lemma nth_rpat_vars qs j : j < rpat_nvars_rev qs ->
  nth_error (map (fun p => rpat_fill p (repeat (tRel 0) (rpat_arity p))) qs) j = Some (tRel 0).
Proof.
  elim: qs j => [|q qs ih] j /=.
  - move=> h; lia.
  - case: q => [|?|?|??] h; try lia.
    case: j h => [|j] //= h; apply: ih; lia.
Qed.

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

(** The conditions of [rew_rules_eta] on the rules on arrays. A rule of
    an operation on arrays is an instance of the patterns: a variable for
    the type parameter and for the element arguments of [make] and [set],
    the integer literal at hand for an integer argument, and the array
    pattern of the length at hand for an array argument. *)

Lemma subst0_rels pre l post :
  map (subst0 (pre ++ l ++ post)) (map tRel (seq #|pre| #|l|)) = l.
Proof.
  elim: l pre => //= x l ih pre.
  rw Nat.sub_0_r nth_error_app2 // Nat.sub_diag /= lift0_id.
  by have := ih (pre ++ [x]); rw -app_assoc /= length_app /= Nat.add_1_r => ->.
Qed.

Lemma subst0_nth s L D k : subst0 s (nth k L D) = nth k (map (subst0 s) L) (subst0 s D).
Proof. by elim: L k => [|x L ih] [|k] //=. Qed.

Lemma map_list_set {A B} (f : A -> B) L k e : map f (list_set L k e) = list_set (map f L) k (f e).
Proof. by elim: L k => [|x L ih] [|k] //=; rw ih. Qed.

Lemma forallb_rels k n : forallb noevar (map tRel (seq k n)).
Proof. by elim: n k => //= n ih k; exact: ih. Qed.

Lemma forallb_list_set {A} (p : A -> bool) L k e : forallb p L -> p e -> forallb p (list_set L k e).
Proof.
  move=> hL he; elim: L k hL => [|x L ih] [|k] //= /andP [hx hL].
  all: apply/andP; split => //.
  exact: ih.
Qed.

Lemma forallb_nth {A} (p : A -> bool) L D k : forallb p L -> p D -> p (nth k L D).
Proof. move=> + hD; elim: L k => [|x L ih] [|k] //= /andP [hx hL] //; exact: ih. Qed.

Lemma forallb_repeat {A} (p : A -> bool) x n : p x -> forallb p (repeat x n).
Proof. by move=> hx; elim: n => //= n ->; rw hx. Qed.

Lemma rpat_inst_cons p ps xss : rpat_inst (p :: ps) xss ->
  ∑ xs xss', (xss = xs :: xss') × (#|xs| = rpat_arity p) × rpat_inst ps xss'.
Proof. by case: xss => [|xs xss] h; inversion h; subst; exists xs, xss. Qed.

Lemma rpat_inst_nil xss : rpat_inst [] xss -> xss = [].
Proof. by case: xss => // xs xss h; inversion h. Qed.

Lemma subst_arr_lit s k w ty d l :
  subst s k (arr_lit w ty d l) = arr_lit w (subst s k ty) (subst s k d) (map (subst s k) l).
Proof. by []. Qed.

Lemma arr_step_intro' kn op u A args r t : pt_arr_op kn = Some op ->
  arr_eval term_int term_arr op args = Some r -> arr_res_term u A r = t ->
  arr_step (mkApps (tConst kn [u]) (A :: args)) t.
Proof. move=> h1 h2 <-; exact: (arr_step_intro kn op u A args r h1 h2). Qed.

Lemma arr_cover Σ t u : arr_step t u ->
  ∑ kn ui ps xss r, [× t = mkApps (tConst kn ui) (map2 rpat_fill ps xss),
    u = subst0 (concat xss) r, rpat_inst ps xss, noevar r, @rpat_rule prim_rules Σ kn ui ps r &
    prim_ntrail_of kn = rpat_ntrail ps].
Proof.
  case=> kn op v A args r0 hop hev; exists kn, [v].
  rw /prim_ntrail_of hop.
  have inst2 : forall p1 p2 xss, rpat_inst [p1; p2] xss ->
    ∑ x1 x2, (xss = [x1; x2]) × (#|x1| = rpat_arity p1) × (#|x2| = rpat_arity p2).
  { move=> p1 p2 xss /rpat_inst_cons [x1 [? [-> [h1 /rpat_inst_cons [x2 [? [-> [h2
      /rpat_inst_nil ->]]]]]]]].
    by exists x1, x2. }
  have inst3 : forall p1 p2 p3 xss, rpat_inst [p1; p2; p3] xss ->
    ∑ x1 x2 x3, (xss = [x1; x2; x3]) × (#|x1| = rpat_arity p1) × (#|x2| = rpat_arity p2) ×
      (#|x3| = rpat_arity p3).
  { move=> p1 p2 p3 xss /rpat_inst_cons [x1 [? [-> [h1 /rpat_inst_cons [x2 [? [-> [h2
      /rpat_inst_cons [x3 [? [-> [h3 /rpat_inst_nil ->]]]]]]]]]]]].
    by exists x1, x2, x3. }
  have inst4 : forall p1 p2 p3 p4 xss, rpat_inst [p1; p2; p3; p4] xss ->
    ∑ x1 x2 x3 x4, (xss = [x1; x2; x3; x4]) × (#|x1| = rpat_arity p1) ×
      (#|x2| = rpat_arity p2) × (#|x3| = rpat_arity p3) × (#|x4| = rpat_arity p4).
  { move=> p1 p2 p3 p4 xss /rpat_inst_cons [x1 [? [-> [h1 /rpat_inst_cons [x2 [? [-> [h2
      /rpat_inst_cons [x3 [? [-> [h3 /rpat_inst_cons [x4 [? [-> [h4 /rpat_inst_nil ->]]]]]]]]]]]]]]]].
    by exists x1, x2, x3, x4. }
  case: op hop hev => hop; case: args => [|a1 [|a2 [|a3 [|a4 args]]]] //= hev.
  - (* make *)
    case E: (term_int a1) hev => [m|] // [<-]; move/term_int_inv: E => ->.
    set r := arr_lit v (tRel 0) (tRel 1) (arr_make m (tRel 1)).
    have e : forall A' x', arr_res_term v A' (ARarr (arr_make m x') x') =
      subst0 (concat [[A']; []; [x']]) r.
    { by move=> A' x'; rw /r subst_arr_lit /arr_make map_repeat /= !lift0_id. }
    exists [rp_var; rp_int m; rp_var], [[A]; []; [a2]], r; split => //.
    + by repeat constructor.
    + rw /r /= /arr_make; exact: forallb_repeat.
    + move=> xss' /inst3 [x1 [x2 [x3 [-> [h1 [h2 h3]]]]]].
      case: x1 h1 => [|A' []] //= _; case: x2 h2 => // _; case: x3 h3 => [|x' []] //= _.
      apply: prim_step_arr.
      exact: (arr_step_intro' kn Arraymake v A' [tInt m; x'] _ _ hop erefl (e A' x')).
  - (* get *)
    case E1: (term_arr a1) hev => [[l d]|] //; case E2: (term_int a2) => [i|] // [<-].
    move/term_int_inv: E2 => ->; move/term_arr_inv: E1 => [w [ty [-> hl]]].
    set r := arr_get (map tRel (seq 3 #|l|)) (tRel 2) i.
    have e : forall A' ty' d' l', #|l'| = #|l| ->
      arr_res_term v A' (ARval (arr_get l' d' i)) = subst0 (concat [[A']; ty' :: d' :: l'; []]) r.
    { move=> A' ty' d' l' hl'; rw /r /arr_get subst0_nth /= app_nil_r lift0_id -hl'.
      by have := subst0_rels [A'; ty'; d'] l' []; rw app_nil_r /= => ->. }
    exists [rp_var; rp_array w #|l|; rp_int i], [[A]; ty :: d :: l; []], r; split => //.
    + exact: e.
    + by repeat constructor.
    + rw /r /arr_get; apply: forallb_nth => //; exact: forallb_rels.
    + move=> xss' /inst3 [x1 [x2 [x3 [-> [h1 [h2 h3]]]]]].
      case: x1 h1 => [|A' []] //= _; case: x2 h2 => [|ty' [|d' l']] //= [hl'].
      case: x3 h3 => //= _.
      have ht : term_arr (arr_lit w ty' d' l') = Some (l', d') by apply: term_arr_lit; rw hl'.
      apply: prim_step_arr; apply: (arr_step_intro' kn Arrayget v A' [arr_lit w ty' d' l'; tInt i]
        _ _ hop _ (e A' ty' d' l' hl')).
      by rw /arr_eval ht.
  - (* default *)
    case E1: (term_arr a1) hev => [[l d]|] // [<-].
    move/term_arr_inv: E1 => [w [ty [-> hl]]].
    exists [rp_var; rp_array w #|l|], [[A]; ty :: d :: l], (tRel 2); split => //.
    + by rw /= lift0_id.
    + by repeat constructor.
    + move=> xss' /inst2 [x1 [x2 [-> [h1 h2]]]].
      case: x1 h1 => [|A' []] //= _; case: x2 h2 => [|ty' [|d' l']] //= [hl'].
      have ht : term_arr (arr_lit w ty' d' l') = Some (l', d') by apply: term_arr_lit; rw hl'.
      apply: prim_step_arr; apply: (arr_step_intro' kn Arraydefault v A' [arr_lit w ty' d' l']
        (ARval d') _ hop).
      * by rw /arr_eval ht.
      * by rw /= lift0_id.
  - (* set *)
    case E1: (term_arr a1) hev => [[l d]|] //; case E2: (term_int a2) => [i|] // [<-].
    move/term_int_inv: E2 => ->; move/term_arr_inv: E1 => [w [ty [-> hl]]].
    set r := arr_lit v (tRel 0) (tRel 2) (arr_set (map tRel (seq 3 #|l|)) i (tRel (3 + #|l|))).
    have e : forall A' ty' d' l' x', #|l'| = #|l| ->
      arr_res_term v A' (ARarr (arr_set l' i x') d') =
      subst0 (concat [[A']; ty' :: d' :: l'; []; [x']]) r.
    { move=> A' ty' d' l' x' hl'; rw /r subst_arr_lit /arr_set map_list_set -hl'.
      have := subst0_rels [A'; ty'; d'] l' [x']; rw /= => ->.
      by rw nth_error_app2 // Nat.sub_diag /= !lift0_id. }
    exists [rp_var; rp_array w #|l|; rp_int i; rp_var], [[A]; ty :: d :: l; []; [a3]], r.
    split => //.
    + exact: e.
    + by repeat constructor.
    + rw /r /= /arr_set; apply: forallb_list_set => //; exact: forallb_rels.
    + move=> xss' /inst4 [x1 [x2 [x3 [x4 [-> [h1 [h2 [h3 h4]]]]]]]].
      case: x1 h1 => [|A' []] //= _; case: x2 h2 => [|ty' [|d' l']] //= [hl'].
      case: x3 h3 => //= _; case: x4 h4 => [|x' []] //= _.
      have ht : term_arr (arr_lit w ty' d' l') = Some (l', d') by apply: term_arr_lit; rw hl'.
      apply: prim_step_arr; apply: (arr_step_intro' kn Arrayset v A'
        [arr_lit w ty' d' l'; tInt i; x'] _ _ hop _ (e A' ty' d' l' x' hl')).
      by rw /arr_eval ht.
  - (* copy *)
    case E1: (term_arr a1) hev => [[l d]|] // [<-].
    move/term_arr_inv: E1 => [w [ty [-> hl]]].
    set r := arr_lit v (tRel 0) (tRel 2) (map tRel (seq 3 #|l|)).
    have e : forall A' ty' d' l', #|l'| = #|l| ->
      arr_res_term v A' (ARarr l' d') = subst0 (concat [[A']; ty' :: d' :: l']) r.
    { move=> A' ty' d' l' hl'; rw /r subst_arr_lit -hl'.
      have := subst0_rels [A'; ty'; d'] l' []; rw /= !app_nil_r => ->.
      by rw /= !lift0_id. }
    exists [rp_var; rp_array w #|l|], [[A]; ty :: d :: l], r; split => //.
    + exact: e.
    + by repeat constructor.
    + by rw /r /= forallb_rels.
    + move=> xss' /inst2 [x1 [x2 [-> [h1 h2]]]].
      case: x1 h1 => [|A' []] //= _; case: x2 h2 => [|ty' [|d' l']] //= [hl'].
      have ht : term_arr (arr_lit w ty' d' l') = Some (l', d') by apply: term_arr_lit; rw hl'.
      apply: prim_step_arr; apply: (arr_step_intro' kn Arraycopy v A' [arr_lit w ty' d' l']
        _ _ hop _ (e A' ty' d' l' hl')).
      by rw /arr_eval ht.
  - (* length *)
    case E1: (term_arr a1) hev => [[l d]|] // [<-].
    move/term_arr_inv: E1 => [w [ty [-> hl]]].
    exists [rp_var; rp_array w #|l|], [[A]; ty :: d :: l], (tInt (arr_length l)); split => //.
    + by repeat constructor.
    + move=> xss' /inst2 [x1 [x2 [-> [h1 h2]]]].
      case: x1 h1 => [|A' []] //= _; case: x2 h2 => [|ty' [|d' l']] //= [hl'].
      have ht : term_arr (arr_lit w ty' d' l') = Some (l', d') by apply: term_arr_lit; rw hl'.
      apply: prim_step_arr; apply: (arr_step_intro' kn Arraylength v A' [arr_lit w ty' d' l']
        (ARint (arr_length l')) _ hop).
      * by rw /arr_eval ht.
      * by rw /= /arr_length hl'.
Qed.

Lemma arr_pattern Σ t u : prim_table_wf Σ -> arr_step t u ->
  ∑ kn ui ps xss r, [× t = mkApps (tConst kn ui) (map2 rpat_fill ps xss),
    u = subst0 (concat xss) r, rpat_inst ps xss, noevar r &
    forall xss', rpat_inst ps xss' ->
      prim_step (mkApps (tConst kn ui) (map2 rpat_fill ps xss')) (subst0 (concat xss') r)].
Proof.
  move=> _ /(arr_cover Σ) [kn [ui [ps [xss [r [e1 e2 hi hr hrule _]]]]]].
  by exists kn, ui, ps, xss, r.
Qed.

(** The auxiliary rules: only [make] and [set] have them, at a partial
    application whose type is a product. *)
(** A partial application with an auxiliary rule is [make] or [set]
    missing its element argument: its last argument is an integer
    literal, never [tRel 0], so the rule is not iterated. *)
Lemma eta_rule_arr_shape (Σ : global_env) t u : @eta_rule prim_rules Σ t u ->
  ∑ kn op v pre i, (t = mkApps (tConst kn [v]) (pre ++ [tInt i])) × (pt_arr_op kn = Some op) ×
    (S #|pre| = arr_nargs op) × (arr_ntrail op = 1).
Proof.
  elim=> {t u} na D t r h.
  - move/prim_step_not_app_rel0: h; move E: (tApp _ _) => t0 h.
    case: h E => kn op v A args r0 hop hev E.
    have et : t = subst0 [tRel 0] (lift0 1 t) by rw simpl_subst_k.
    case: op hop hev; case: args E => [|a1 [|a2 [|a3 [|a4 ?]]]] //= E hop hev.
    all: case: E => e1 ?; subst.
    + case E: (term_int a1) hev => [m|] // _; move/term_int_inv: E => ?; subst a1.
      exists kn, Arraymake, v, [subst0 [tRel 0] A], m; split => //.
      by rw et e1.
    + by case: (term_arr a1) hev => [[]|].
    + by [].
    + case E1: (term_arr a1) hev => [[l d]|] //; case E2: (term_int a2) => [i|] // _.
      move/term_int_inv: E2 => ?; subst a2.
      exists kn, Arrayset, v, [subst0 [tRel 0] A; subst0 [tRel 0] a1], i; split => //.
      by rw et e1.
    + by [].
    + by [].
  - by move=> [kn [op [v [pre [i [+ _]]]]]]; rw mkApps_app => -[].
Qed.

(** The type [F] of [f] instantiated by the arguments [args]. *)
Fixpoint prod_inst (F : term) (args : list term) : option term :=
  match args with
  | [] => Some F
  | a :: args => match F with tProd _ _ B => prod_inst (B {0 := a}) args | _ => None end
  end.

Lemma typed_prod_inst (Σ : global_env_ext) {wfΣ : wf Σ} Γ f F args P T : prim_table_wf Σ ->
  (forall T', Σ ;;; Γ |-x f : T' -> ws_cumul_pb_x Cumul Σ Γ F T') ->
  prod_inst F args = Some P -> Σ ;;; Γ |-x mkApps f args : T -> ws_cumul_pb_x Cumul Σ Γ P T.
Proof.
  move=> HE; elim: args f F => [|a args ih] f F hf /=.
  - by move=> [<-]; exact: hf.
  - case: F hf => // na A B hf hP; apply: (ih (tApp f a) (B {0 := a})) => // T' hT'.
    have [na1 [A1 [B1 [h1 h2 h3]]]] := inversion_App_xm prim_rules_ok
      (rmb_cumul_ws_proof prim_rules_ok) Σ Γ f a T' HE hT'.
    have [_ _ hB] := Prod_Prod_inv_x prim_rules_ok Σ Γ Cumul na na1 A A1 B B1 HE (hf _ h1).
    have hs := rmb_substitution_ws_cumul_vass_proof prim_rules_ok Σ Cumul Γ na1 A1 B B1 a HE h2 hB.
    have [nΓ _ nP] := typing_x_noevar Σ Γ f _ h1.
    have [_ na0 _] := typing_x_noevar Σ Γ a _ h2.
    apply: (ws_x_trans_noevar prim_rules_ok Σ Γ Cumul _ (B1 {0 := a}) _ HE nΓ _ (hs wfΣ) h3).
    apply: noevar_subst; first by rw /= na0.
    by move: nP => /= /andP [].
Qed.

Lemma prim_aux_prod (Σ : global_env_ext) Γ t T u : wf Σ -> prim_table_wf Σ ->
  Σ ;;; Γ |-x t : T -> @eta_rule prim_rules Σ t u ->
  ∑ na D B, Σ ;;; Γ |- T ⇝x* tProd na D B.
Proof.
  move=> wfΣ HT ht /eta_rule_arr_shape [kn [op [v [pre [i [et [hop [hn h1]]]]]]]]; subst t.
  case ek: (primitive_constant Σ primInt) => [kint|]; last first.
  { exfalso; have [kint [cb' [hk _]]] := ptw_arr_op _ HT _ _ hop; by rw ek in hk. }
  pose P := fun cb => cst_type cb = arr_op_type_n (prod_name 0 (cst_type cb))
    (prod_name 1 (cst_type cb)) (prod_name 2 (cst_type cb)) (prod_name 3 (cst_type cb)) kint
    (@pt_array PT) arr_univ op.
  have [cb [hd eT]] : ∑ cb, declared_constant Σ kn cb × P cb.
  { apply: declared_constant_sig.
    have [kint' [cb' [hk [hd' [hb [hu [hty]]]]]]] := ptw_arr_op _ HT _ _ hop.
    rw ek in hk; case: hk => ?; subst kint'.
    exists cb'; split => //; exact: arr_op_type_upto. }
  have hf : forall T', Σ ;;; Γ |-x tConst kn [v] : T' ->
    ws_cumul_pb_x Cumul Σ Γ (arr_op_type_n (prod_name 0 (cst_type cb)) (prod_name 1 (cst_type cb))
      (prod_name 2 (cst_type cb)) (prod_name 3 (cst_type cb)) kint (@pt_array PT) v op) T'.
  { move=> T' hT'.
    have [decl [_ hd' _ hc]] := inversion_Const_xm prim_rules_ok
      (rmb_cumul_ws_proof prim_rules_ok) Σ Γ _ _ _ HT hT'.
    have ecb := PCUICGlobalEnv.declared_constant_inj _ _
      (declared_constant_to_gen (wfΣ := wfΣ) hd) (declared_constant_to_gen (wfΣ := wfΣ) hd').
    subst decl; by move: hc; rw {1}eT arr_op_type_n_inst. }
  move: hf; set n0 := prod_name 0 _; set n1 := prod_name 1 _; set n2 := prod_name 2 _.
  set n3 := prod_name 3 _ => hf.
  clear eT P hd; case: op hop hn h1 hf => //= hop hn _ hf;
    case: pre ht hn => [|A [|a1 [|? ?]]] //= ht _.
  - have hc := typed_prod_inst Σ Γ _ _ [A; tInt i] _ T HT hf erefl ht.
    have [na' [A' [B' [hr _ _ _]]]] := Prod_l_inv_x prim_rules_ok Σ Γ Cumul _ _ _ T HT (hc wfΣ).
    by exists na', A', B'.
  - have hc := typed_prod_inst Σ Γ _ _ [A; a1; tInt i] _ T HT hf erefl ht.
    have [na' [A' [B' [hr _ _ _]]]] := Prod_l_inv_x prim_rules_ok Σ Γ Cumul _ _ _ T HT (hc wfΣ).
    by exists na', A', B'.
Qed.

Lemma arr_ntrail_max Σ kn op ui ps r : prim_table_wf Σ -> pt_arr_op kn = Some op ->
  @rpat_rule prim_rules Σ kn ui ps r -> rpat_ntrail ps <= arr_ntrail op.
Proof.
  move=> _ hop /(_ _ (rpat_inst_rel0 ps)); rw rpat_fill_rel0_map.
  set F := map _ ps => h.
  have hF : forall j, j < rpat_ntrail ps -> nth_error (List.rev F) j = Some (tRel 0).
  { move=> j; rw /rpat_ntrail /F -List.map_rev; exact: nth_rpat_vars. }
  have {h} : arr_step (mkApps (tConst kn ui) F) (subst0 (concat (rpat_rel0 ps)) r).
  { move: h => /=; move E: (mkApps _ F) => t0 h.
    case: h E => [kn' op' xs res hop' _|t1 u1 h] E; last by subst.
    move/mkApps_eq_inj: E => /(_ erefl erefl) [[? _] _]; subst kn'.
    exfalso; have : pt_arr_op kn = None by apply: pt_op_arr_op; rw hop'.
    by rw hop. }
  move E: (mkApps _ F) => t0 h; case: h E => kn' op' v A args0 r0 hop' hev.
  move/mkApps_eq_inj => /(_ erefl erefl) [[? _] eF]; subst kn'.
  move: hop'; rw hop => -[?]; subst op'.
  apply/Nat.nlt_ge => /hF; rw eF.
  clear eF hF; case: op hop hev => hop; case: args0 => [|a1 [|a2 [|a3 [|a4 ?]]]] //= hev.
  all: move=> [?]; subst; move: hev => /=.
  all: try by [].
  all: by case: (term_arr a1) => [[? ?]|].
Qed.

Lemma arr_ntrail_cover Σ t u : prim_table_wf Σ -> arr_step t u ->
  ∑ kn ui ps xss r, [× t = mkApps (tConst kn ui) (map2 rpat_fill ps xss),
    u = subst0 (concat xss) r, rpat_inst ps xss, noevar r, @rpat_rule prim_rules Σ kn ui ps r &
    prim_ntrail_of kn <= rpat_ntrail ps].
Proof.
  move=> _ /(arr_cover Σ) [kn [ui [ps [xss [r [e1 e2 hi hr hrule hn]]]]]].
  by exists kn, ui, ps, xss, r; split => //; rw hn.
Qed.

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
