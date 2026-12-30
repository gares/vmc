(** * The foreign words of the live values stay inert along a run

    The keys of the foreign values of a reading are [inert] ([fgn_inert],
    Refine/ReprGood.v). Along a run of [ModelParrayStep.vm_step_pa] that refines an L2 run,
    this holds of the live part of the L2 state: the accumulator, the
    environment, the stack and the cells reached from them and from the
    global data ([lreach]). The machine creates no foreign value, a
    collection keeps the blocks that the readings of its roots traverse, and
    the other writes go to fresh blocks or to cells. The dead cells are not
    covered: a collection may drop the block of one of their foreign words,
    and an allocation reuse it; [fgn_star] drops them from the location map
    at the end of the run. *)
From Stdlib Require Import ssreflect ssrfun Lia.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine ForeignKeys.
From VMC.Refine Require ForeignKeysRepr.
From VMC.Repr Require Import Model ModelCofix ModelInst ModelInt63 ModelParrayStep Loop ParrayWords RulesParraySpec.
From VMC.Refine Require Import Repr Sim SimFix SimSwitch SimCofix SimInt63 SimParray ReprGood.

Module M := VMC.Machine.Machine.
Coercion M.cwords : M.code >-> list.
Module FK := VMC.Machine.ForeignKeys.

(** ** The blocks a handler keeps *)

(** The blocks reached from the words [ws] in [H]. *)
Inductive reach (H : gmap blk block) (ws : list word) : blk → Prop :=
| rc_root w b : w ∈ ws → word_blk w = Some b → reach H ws b
| rc_field b bl w b' : reach H ws b → H !! b = Some bl → w ∈ blk_fields bl →
    word_blk w = Some b' → reach H ws b'.

Lemma reach_sub H H' ws b : H ⊆ H' → reach H ws b → reach H' ws b.
Proof.
  move=> Hs. elim=> [w b0 Hw Hb|b0 bl w b' _ IH Hb Hw Hb']; first exact: rc_root Hw Hb.
  exact: rc_field IH (lookup_weaken _ _ _ _ Hb Hs) Hw Hb'.
Qed.

Lemma reach_roots H ws ws' b :
  (∀ w b, w ∈ ws → word_blk w = Some b → reach H ws' b) → reach H ws b → reach H ws' b.
Proof.
  move=> Hr. elim=> [w b0 Hw Hb|b0 bl w b' _ IH Hb Hw Hb']; first exact: Hr Hw Hb.
  exact: rc_field IH Hb Hw Hb'.
Qed.

Lemma reach_incl H ws ws' b : (∀ w, w ∈ ws → w ∈ ws') → reach H ws b → reach H ws' b.
Proof. move=> Hw. apply: reach_roots => w b0 H1 H2. exact: rc_root (Hw _ H1) H2. Qed.

Lemma filter_keep (R : gset blk) (H : gmap blk block) b :
  b ∈ R → filter (λ kv, kv.1 ∈ R) H !! b = H !! b.
Proof.
  move=> Hb. case E: (H !! b) => [bl|].
  - apply/map_lookup_filter_Some. by split.
  - apply/map_lookup_filter_None. by left.
Qed.

(** A collection keeps the blocks reached from its roots. *)
Lemma collect_reach ws' H H' ws b :
  collect ws' H H' → (∀ w, w ∈ ws → w ∈ ws') → reach H ws b → H' !! b = H !! b ∧ reach H' ws b.
Proof.
  move=> [R [HR [Hc ->]]] Hw Hr.
  have HbR : ∀ b, reach H ws b → b ∈ R.
  { move=> b0. elim=> [w b1 Hw1 Hb|b1 bl w b' _ IH Hb Hw1 Hb']; first exact: HR (Hw _ Hw1) Hb.
    exact: Hc IH Hb Hw1 Hb'. }
  split; first exact: filter_keep (HbR _ Hr).
  elim: Hr HbR => [w b0 Hw1 Hb|b0 bl w b' Hr IH Hb Hw1 Hb'] HbR; first exact: rc_root Hw1 Hb.
  apply: rc_field (IH HbR) _ Hw1 Hb'. by rw (filter_keep _ _ _ (HbR _ Hr)).
Qed.

(** The inert blocks reached from [ws] are kept from [h] to [h']. *)
Definition keep (h h' : gmap blk block) (ws : list word) : Prop :=
  ∀ b, reach h ws b → inert h (WPtr b) → h' !! b = h !! b.

Lemma inert_some h b : inert h (WPtr b) → ∃ bl, h !! b = Some bl.
Proof. move=> [t [ns Hb]]. by eexists. Qed.

Lemma keep_sub h h' ws : h ⊆ h' → keep h h' ws.
Proof. move=> Hs b _ /inert_some [bl Hb]. rw Hb. exact: lookup_weaken Hb Hs. Qed.

Lemma keep_incl h h' ws ws' : (∀ w, w ∈ ws → w ∈ ws') → keep h h' ws' → keep h h' ws.
Proof. move=> Hw Hk b Hr. apply: Hk. exact: reach_incl Hw Hr. Qed.

Lemma keep_trans h h1 h2 ws : keep h h1 ws → keep h1 h2 ws →
  (∀ b, reach h ws b → inert h (WPtr b) → reach h1 ws b) → keep h h2 ws.
Proof.
  move=> K1 K2 Hr b Hb Hi. have E := K1 _ Hb Hi.
  rw -E. apply: K2 (Hr _ Hb Hi) _. by rw /inert E.
Qed.

(** An allocation, then a collection whose roots contain [ws]. *)
Lemma keep_ins_collect h b0 bl0 ws' h1 ws :
  h !! b0 = None → collect ws' (<[b0 := bl0]> h) h1 → (∀ w, w ∈ ws → w ∈ ws') →
  ∀ b, reach h ws b → inert h (WPtr b) → h1 !! b = h !! b ∧ reach h1 ws b.
Proof.
  move=> Hb0 Hc Hw b Hr /inert_some [bl Hb].
  have Hs : h ⊆ <[b0 := bl0]> h by exact: insert_subseteq.
  case: (collect_reach _ _ _ _ _ Hc Hw (reach_sub _ _ _ _ Hs Hr)) => -> Hr1. split=> //.
  rw lookup_insert_ne //. congruence.
Qed.

Local Ltac mem := move=> ?; rw ?elem_of_cons ?elem_of_app ?elem_of_cons ?elem_of_app ?elem_of_cons; tauto.
Local Ltac memr := rw ?elem_of_cons ?elem_of_app ?elem_of_cons ?elem_of_app ?elem_of_cons; tauto.
Local Ltac memh := rw ?elem_of_cons ?elem_of_app ?elem_of_cons ?elem_of_app ?elem_of_cons; tauto.
Local Instance word_eq_dec : EqDecision word.
Proof. solve_decision. Defined.
Section handlers.
Context (prog : list Z) (acc : Z) (gdp : iroots).
(** The handlers whose collection does not root [accu]. *)
Definition dropcase (op : opcode) (σ : state) : Prop :=
  match op with
  | CLOSUREREC | CLOSURECOFIX => operand prog (st_pc σ + 1) = Some 0
  | GRABREC => ∃ rp w, operand prog (st_pc σ) = Some rp ∧ 0 ≤ rp ≤ st_extra σ ∧
      st_stack σ !! Z.to_nat rp = Some w ∧ is_accu_word (st_heap σ) w = Some true
  | _ => False
  end.
(** The handlers keep the inert blocks reached from the roots, without
    [accu] when its last use precedes a collection inside the handler. *)
Lemma handler_y_keep op σ σ' : handler_y prog acc gdp op σ σ' →
  keep (st_heap σ) (st_heap σ') (st_roots σ ++ ir_list gdp) ∨
  (dropcase op σ ∧ keep (st_heap σ) (st_heap σ') (st_env σ :: st_stack σ ++ ir_list gdp)).
Proof.
  move=> H; destruct H; simpl in *.
  all: try (left; apply: keep_sub;
    repeat match goal with
      | |- ?h ⊆ ?h => reflexivity
      | |- ?h ⊆ <[_ := _]> _ => etransitivity; [|apply: insert_subseteq; eassumption]
    end; fail).
  - (* MAKESWITCHBLOCK *)
    left. apply: keep_sub.
    match goal with Hs : save_stack _ _ _ _ _ ?h1, Hf : Forall _ _ |- _ =>
      transitivity h1; [exact: save_stack_sub Hs|exact: switch_heap_sub Hf] end.
  - (* PROJ on an accumulator *)
    left. apply: keep_sub.
    match goal with
      | Nab : ?ba ≠ ?bc, Ha : ?h !! ?ba = None, Hc : ?h !! ?bc = None
        |- ?h ⊆ <[?bc := ?B2]> (<[?ba := ?B1]> ?h) =>
          transitivity (<[ba := B1]> h);
            [exact: insert_subseteq|apply: insert_subseteq; by rw lookup_insert_ne]
      end.
  - (* CLOSUREREC *)
    have K : ∀ ws, (∀ w, w ∈ ws → w ∈ WPtr bt :: env :: WPtr bt :: stk' ++ ir_list gdp) →
        keep h (<[bc := Block Closure_tag (rec_funs cs ++ take (Z.to_nat nv) stk' ++ [WPtr bt])]> h1) ws.
    { move=> ws Hw b Hr Hi. case: (keep_ins_collect _ _ _ _ _ _ H7 H8 Hw b Hr Hi) => E _.
      rw lookup_insert_ne //. move=> ?; subst. case: (inert_some _ _ Hi) => ? ?; congruence. }
    case: (bool_decide_reflect (0 < nv)) => Hnv.
    + have E : stk' = accu :: stk by rw /stk'; case_bool_decide.
      left. move: (K (accu :: env :: stk ++ ir_list gdp)). rw E => K'. apply: K'. mem.
    + have E : stk' = stk by rw /stk'; case_bool_decide.
      right. split. { have Hz : nv = 0 by lia. by rw -Hz. }
      move: (K (env :: stk ++ ir_list gdp)). rw E => K'. apply: K'. mem.
  - (* GRABREC on an accumulator *)
    subst stk. right. split.
    { exists rp, w.
      have Hl : (args ++ w :: rest ++ WRet c :: e :: WInt x' :: stk3) !! Z.to_nat rp = Some w.
      { rw lookup_app_r; last lia. by rw H2 Nat.sub_diag. }
      by do 3 (split; first done). }
    set B1 := Block Closure_tag (WCode (pc + 1) :: WInt 2 :: env :: args).
    set B2 := Block Atom_fix_tag [w; WPtr b1].
    move=> b Hr /inert_some [bl Hb].
    have S1 : h ⊆ <[b1 := B1]> h by exact: insert_subseteq.
    have Hr1 : reach (<[b1 := B1]> h)
      (WPtr b1 :: env :: (w :: rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp) b.
    { apply: reach_roots (reach_sub _ _ _ _ S1 Hr) => u bu Hu Hbu.
      case: (decide (u ∈ args)) => Ha.
      - apply: (rc_field _ _ b1 B1 u); [apply: (rc_root _ _ (WPtr b1) b1); [memr|done]|exact: lookup_insert_eq|rw /B1 /=; memr|done].
      - apply: rc_root Hbu. move: Hu Ha. rw ?elem_of_cons ?elem_of_app ?elem_of_cons ?elem_of_app ?elem_of_cons. tauto. }
    case: (collect_reach _ _ _ _ _ H6 (λ _ H, H) Hr1) => E1 Hr1'.
    have Nb1 : b ≠ b1 by move=> ?; subst; congruence.
    rw lookup_insert_ne // in E1.
    have S2 : h1 ⊆ <[b2 := B2]> h1 by exact: insert_subseteq.
    have Hr2 : reach (<[b2 := B2]> h1)
      (WPtr b2 :: env :: (rest ++ WRet c :: e :: WInt x' :: stk3) ++ ir_list gdp) b.
    { apply: reach_roots (reach_sub _ _ _ _ S2 Hr1') => u bu Hu Hbu.
      case: (decide (u = WPtr b1 ∨ u = w)) => Hb'.
      - apply: (rc_field _ _ b2 B2 u); [apply: (rc_root _ _ (WPtr b2) b2); [memr|done]|exact: lookup_insert_eq|rw /B2 /=; memr|done].
      - apply: rc_root Hbu. move: Hu Hb'. rw ?elem_of_cons ?elem_of_app ?elem_of_cons ?elem_of_app ?elem_of_cons. tauto. }
    case: (collect_reach _ _ _ _ _ H8 (λ _ H, H) Hr2) => E2 _.
    have Nb2 : b ≠ b2 by move=> ?; subst; congruence.
    rw lookup_insert_ne // in E2.
    rw lookup_insert_ne; last (move=> ?; subst; congruence). congruence.
Qed.

Lemma handler_z_keep op σ σ' : handler_z prog acc gdp op σ σ' →
  (op = SETFIELD → ∀ b, st_accu σ = WPtr b → ¬ inert (st_heap σ) (WPtr b)) →
  keep (st_heap σ) (st_heap σ') (st_roots σ ++ ir_list gdp) ∨
  (dropcase op σ ∧ keep (st_heap σ) (st_heap σ') (st_env σ :: st_stack σ ++ ir_list gdp)).
Proof.
  move=> H Hsf; destruct H; simpl in *.
  all: try (left; apply: keep_sub; reflexivity).
  - (* CLOSURECOFIX *)
    have K : ∀ ws, (∀ w, w ∈ ws → w ∈ WPtr bt :: env :: WPtr bt :: stk' ++ ir_list gdp) →
        keep h (cofix_heap acc cs (take (Z.to_nat nv) stk') bt bas bfs bxs h1) ws.
    { move=> ws Hw b Hr Hi. case: (keep_ins_collect _ _ _ _ _ _ H7 H8 Hw b Hr Hi) => E1 _.
      case: (inert_some _ _ Hi) => bl Hb.
      have Hn : ∀ bs (vs : list block), (∀ b', b' ∈ bs → h1 !! b' = None) →
                (list_to_map (zip bs vs) : gmap blk block) !! b = None.
      { move=> bs vs Hbs. apply: SimCofix.zmap_none => Hin. move: (Hbs _ Hin). congruence. }
      move: H13 => /Forall_app [Ha /Forall_app [Hf Hx]].
      rw /cofix_heap !lookup_union_r //.
      all: apply: Hn => b' Hb'; first [exact: (proj1 (Forall_forall _ _) Ha _ Hb')
        | exact: (proj1 (Forall_forall _ _) Hf _ Hb') | exact: (proj1 (Forall_forall _ _) Hx _ Hb')]. }
    case: (bool_decide_reflect (0 < nv)) => Hnv.
    + have E : stk' = accu :: stk by rw /stk'; case_bool_decide.
      left. move: (K (accu :: env :: stk ++ ir_list gdp)). rw E => K'. apply: K'. mem.
    + have E : stk' = stk by rw /stk'; case_bool_decide.
      right. split. { have Hz : nv = 0 by lia. by rw -Hz. }
      move: (K (env :: stk ++ ir_list gdp)). rw E => K'. apply: K'. mem.
  - (* SETFIELD *)
    left. move=> b' _ Hi. rw lookup_insert_ne //. move=> E; subst b'.
    apply: (Hsf erefl b); last exact: Hi. by subst.
Qed.

Lemma handler_i_sub op σ σ' : handler_i prog acc gdp op σ σ' → st_heap σ ⊆ st_heap σ'.
Proof. case=> /= *; try reflexivity. by apply: insert_subseteq. Qed.

Definition keep_or (op : opcode) (σ : state) (h' : gmap blk block) : Prop :=
  keep (st_heap σ) h' (st_roots σ ++ ir_list gdp) ∨
  (dropcase op σ ∧ keep (st_heap σ) h' (st_env σ :: st_stack σ ++ ir_list gdp)).

Lemma step_pi_keep σ σ' : step_pi prog acc gdp σ σ' →
  ∃ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
    ((op = SETFIELD → ∀ b, st_accu σ = WPtr b → ¬ inert (st_heap σ) (WPtr b)) →
     keep_or op (fetched σ) (st_heap σ')).
Proof.
  move=> [op [Hop H]]. exists op. split=> // Hsf. rw /keep_or.
  case: H => [[[[H|H]|H]|H]|[H|H]].
  - left. exact: keep_sub (handler_heap_sub _ _ _ _ H).
  - left. exact: keep_sub (handler_x_heap_sub _ _ _ _ H).
  - exact: handler_y_keep H.
  - exact: handler_z_keep H Hsf.
  - left. exact: keep_sub (handler_i_sub _ _ _ H).
  - left. exact: keep_sub (handler_u_heap_sub _ _ _ _ _ H).
Qed.

Lemma gc_keep σ σ' : gc_step_full gdp σ σ' → keep (st_heap σ) (st_heap σ') (st_roots σ ++ ir_list gdp).
Proof. move=> [Hc _] b Hr _. exact: (collect_reach _ _ _ _ _ Hc (λ _ H, H) Hr).1. Qed.
End handlers.

(** ** The live part of an L2 state *)

(** The values of the roots of an L2 state. *)
Definition root_vals (s : M.state) : list value :=
  M.st_accu s :: M.st_env s :: flat_map (λ i, match i with SVal v => [v] | _ => [] end) (M.st_sp s).

(** The live locations of [s]: reached from its roots and the global data
    [gd] through the cells. *)
Inductive lreach (gd : list value) (s : M.state) : nat → Prop :=
| lr_root v l : In v (root_vals s ++ gd) → In (FK.LRef l) (FK.leaves v) → lreach gd s l
| lr_cell l c y l' : lreach gd s l → nth_error (M.st_store s) l = Some c →
    In y (cell_atom c :: cell_args c) → In (FK.LRef l') (FK.leaves y) → lreach gd s l'.

(** The live part of [s] has inert foreign words in [h]. *)
Definition fgn_live (fw : nat → word) (gd : list value) (h : gmap blk block) (s : M.state) : Prop :=
  (∀ v, In v (root_vals s) → fgn_inert fw h v) ∧
  ∀ l c, lreach gd s l → nth_error (M.st_store s) l = Some c → fgn_cell fw h c.

(** [s] with an immediate in place of its accumulator. *)
Definition with_accu (s : M.state) : M.state :=
  M.mkState (M.st_pc s) (M.st_sp s) (Vint 0) (M.st_env s) (M.st_extra s) (M.st_store s).

Lemma in_root_vals_sp s v : SVal v ∈ M.st_sp s → In v (root_vals s).
Proof.
  move=> /list_elem_of_In Hv. right. right. apply/in_flat_map. exists (SVal v). split=> //. by left.
Qed.

Lemma lreach_with_accu gd s l : lreach gd (with_accu s) l → lreach gd s l.
Proof.
  elim=> [v l0 Hv Hl|l0 c y l' _ IH Hc Hy Hl]; last exact: lr_cell IH Hc Hy Hl.
  move: Hv Hl => /= [<-|Hv] Hl //. apply: lr_root _ Hl. by right.
Qed.

Lemma fgn_live_with_accu fw gd h s : fgn_live fw gd h s → fgn_live fw gd h (with_accu s).
Proof.
  move=> [Hv Hc]. split.
  - move=> v [<-|Hv']; first by move=> k [].
    apply: Hv. by right.
  - move=> l c Hl. exact: Hc _ _ (lreach_with_accu _ _ _ Hl).
Qed.

Lemma inert_keep h h' w : inert h w → (∀ b, w = WPtr b → h' !! b = h !! b) → inert h' w.
Proof. case: w => //= b Hi Hk. by rw (Hk b erefl). Qed.

Lemma leaves_flat x fs : In x (flat_map FK.leaves fs) → ∃ y, y ∈ fs ∧ In x (FK.leaves y).
Proof. move=> /in_flat_map [y [Hy Hx]]. exists y. split=> //. exact/list_elem_of_In. Qed.

(** ** The live locations, computed *)

(** The locations of cells in a value. *)
Definition vlocs (v : value) : list nat :=
  flat_map (λ x, match x with FK.LRef l => [l] | _ => [] end) (FK.leaves v).

Lemma vlocs_spec v l : In l (vlocs v) ↔ In (FK.LRef l) (FK.leaves v).
Proof.
  rw /vlocs in_flat_map. split.
  - move=> [[k|l'] [Hx /= Hl]] //. by case: Hl => [<-|[]].
  - move=> H. exists (FK.LRef l). split=> //. by left.
Qed.

(** The locations of cells in the cell [l] of [st]. *)
Definition crefs (st : list cell) (l : nat) : list nat :=
  match nth_error st l with Some c => flat_map vlocs (cell_atom c :: cell_args c) | None => [] end.

Definition lstep (st : list cell) (X : gset nat) : gset nat :=
  X ∪ list_to_set (flat_map (crefs st) (elements X)).

(** The closure of [S0] under [crefs st], reached within [size U] steps. *)
Section closure.
  Context (st : list cell) (S0 : gset nat).
  Local Definition liter (n : nat) : gset nat := Nat.iter n (lstep st) S0.
  Local Definition U : gset nat := S0 ∪ list_to_set (flat_map (crefs st) (seq 0 (length st))).

  Lemma crefs_U l x : In x (crefs st l) → x ∈ U.
  Proof.
    rw /crefs. case E: (nth_error st l) => [c|] // Hx. apply/elem_of_union. right.
    apply/elem_of_list_to_set. apply/list_elem_of_In. apply/in_flat_map. exists l. split; last by rw /crefs E.
    apply in_seq. have [H _] := nth_error_Some st l. split; first lia. simpl. apply: H. by rw E.
  Qed.

  Lemma lstep_U X : X ⊆ U → lstep st X ⊆ U.
  Proof.
    move=> HS x /elem_of_union [Hx|/elem_of_list_to_set /list_elem_of_In /in_flat_map [l [_ Hl]]].
    - exact: HS.
    - exact: crefs_U Hl.
  Qed.

  Lemma liter_U n : liter n ⊆ U.
  Proof. elim: n => [|n IH] /=; [exact: union_subseteq_l|exact: lstep_U]. Qed.

  Lemma liter_fix k n : lstep st (liter k) = liter k → liter (n + k) = liter k.
  Proof. move=> H. elim: n => //= n IH. rw /liter /= in IH *. rw IH. exact: H. Qed.

  Lemma liter_grow n : (∃ k, (k ≤ n)%nat ∧ lstep st (liter k) = liter k) ∨ (n ≤ size (liter n))%nat.
  Proof.
    elim: n => [|n [[k [Hk E]]|IH]]; [by right; lia|by left; exists k; split=> //; lia|].
    case: (decide (lstep st (liter n) = liter n)) => E; first by left; exists n; split=> //; lia.
    right. have Hlt : (size (liter n) < size (lstep st (liter n)))%nat.
    { apply: subset_size. split; first exact: union_subseteq_l.
      move=> H. apply: E. apply: leibniz_equiv. apply/set_equiv_subseteq. split=> //. exact: union_subseteq_l. }
    rw /liter /= in Hlt IH *. lia.
  Qed.

  Definition lfix : gset nat := liter (S (size U)).

  Lemma lfix_stable : lstep st lfix = lfix.
  Proof.
    rw /lfix. case: (liter_grow (S (size U))) => [[k [Hk E]]|H].
    - have E' := liter_fix k (S (size U) - k) E. rw (_ : S (size U) = (S (size U) - k + k)%nat); last lia.
      rw E'. exact: E.
    - have Hs : (size (liter (S (size U))) ≤ size U)%nat by apply: subseteq_size; exact: liter_U.
      lia.
  Qed.

  Lemma lfix_S0 : S0 ⊆ lfix.
  Proof.
    rw /lfix. elim: (S (size U)) => [|n IH] /=; first done.
    etransitivity; [exact: IH|exact: union_subseteq_l].
  Qed.

  Lemma lfix_closed l x : l ∈ lfix → In x (crefs st l) → x ∈ lfix.
  Proof.
    move=> Hl Hx. rw -lfix_stable. apply/elem_of_union. right. apply/elem_of_list_to_set.
    apply/list_elem_of_In. apply/in_flat_map. exists l. split=> //. exact/list_elem_of_In/elem_of_elements.
  Qed.

  Lemma lfix_ind (P : nat → Prop) :
    (∀ x, x ∈ S0 → P x) → (∀ l x, P l → In x (crefs st l) → P x) → ∀ x, x ∈ lfix → P x.
  Proof.
    move=> H0 Hs. rw /lfix. elim: (S (size U)) => [|n IH] x /=; first exact: H0.
    move=> /elem_of_union [Hx|/elem_of_list_to_set /list_elem_of_In /in_flat_map [l [Hl Hx]]].
    - exact: IH.
    - apply: Hs Hx. apply: IH. exact/elem_of_elements/list_elem_of_In.
  Qed.
End closure.

Section run.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).
  Context {na : nat}.
  Local Abbreviation repr_gd := (repr_gd_n gd acc_pc fw gdp na).
  Local Abbreviation repr_val := (repr_val acc_pc fw).

  (** The leaves of a reading of a word reached from [ws]. *)
  Lemma repr_leaves m h ws v w :
    repr_val m h v w → (∀ b, word_blk w = Some b → reach h ws b) →
    ∀ x, In x (FK.leaves v) → match x with
      | FK.LForeign k => ∀ b, fw k = WPtr b → reach h ws b
      | FK.LRef l => ∃ b, m !! l = Some b ∧ reach h ws b
      end.
  Proof.
    have Hfs : ∀ b bl fs ws' (P : value → word → Prop),
      h !! b = Some bl → (∀ u, u ∈ ws' → u ∈ blk_fields bl) → reach h ws b →
      Forall2 (λ v w, P v w) fs ws' →
      (∀ v u, P v u → (∀ b, word_blk u = Some b → reach h ws b) →
         ∀ x, In x (FK.leaves v) → match x with
           | FK.LForeign k => ∀ b, fw k = WPtr b → reach h ws b
           | FK.LRef l => ∃ b, m !! l = Some b ∧ reach h ws b
           end) →
      ∀ x, In x (flat_map FK.leaves fs) → match x with
        | FK.LForeign k => ∀ b, fw k = WPtr b → reach h ws b
        | FK.LRef l => ∃ b, m !! l = Some b ∧ reach h ws b
        end.
    { move=> b bl fs ws' P Hb Hin Hr HF HP x /leaves_flat [y [/list_elem_of_lookup [j Hj] Hx]].
      case: (Forall2_lookup_l _ _ _ _ _ HF Hj) => u [Hu HPu].
      apply: HP HPu _ _ Hx => b' Hb'. apply: rc_field Hr Hb _ Hb'.
      apply: Hin. exact: list_elem_of_lookup_2 Hu. }
    move=> Hv. elim/repr_val_ind': Hv
      => [n|t|t fs b ws' Hb _ _ IH Hn|cp info env b c ws' Hb Hc _ IH Hn|k Hk|cp b c Hb Hc Hn|cp c Hc
         |cps env i b cs ws' Hb Hc _ IH Hi Hl Hn|cps b cs Hb Hc Hn|l b Hl|n
         |es d b ws' wd Hb _ IH _ IHd Hn|op b Hb Hn] Hw x //=.
    - exact: Hfs Hb (λ u H, H) (Hw b erefl) IH (λ v u H, H) x.
    - apply: Hfs Hb _ (Hw b erefl) IH (λ v u H, H) x => u Hu. by do 2 apply: list_elem_of_further.
    - move=> [<-|[]] b' Hb'. apply: Hw. by rw Hb'.
    - apply: Hfs Hb _ (Hw b (word_blk_ptr_word _ _)) IH (λ v u H, H) x => u Hu.
      apply/elem_of_app. by right.
    - move=> [<-|[]]. exists b. split=> //. exact: Hw.
    - move=> /in_app_iff [Hx|Hx].
      + have Hin : ∀ u, u ∈ ws' → u ∈ wd :: ws' by move=> u Hu; exact: list_elem_of_further.
        exact: Hfs Hb Hin (Hw b erefl) IH (λ v u H, H) x Hx.
      + have Hr : ∀ b', word_blk wd = Some b' → reach h ws b'.
        { move=> b' Hb'. apply: rc_field (Hw b erefl) Hb _ Hb'. exact: list_elem_of_here. }
        exact: IHd Hr x Hx.
  Qed.

  (** The values of the live part are read at words reached from [ws]. *)
  Definition rooted m h ws (s : M.state) : Prop :=
    ∀ v, In v (root_vals s ++ gd) →
      FK.leaves v = [] ∨ ∃ w, (∀ b, word_blk w = Some b → reach h ws b) ∧ repr_val m h v w.

  Lemma lreach_rooted m h ws s l :
    rooted m h ws s → store_inv acc_pc fw m h (M.st_store s) → lreach gd s l →
    ∃ b, m !! l = Some b ∧ reach h ws b ∧
      ∀ c, nth_error (M.st_store s) l = Some c → ∀ y, In y (cell_atom c :: cell_args c) →
        ∃ u, (∀ b', word_blk u = Some b' → reach h ws b') ∧ repr_val m h y u.
  Proof.
    move=> Hro [_ Hsi].
    have Hcell : ∀ l b, m !! l = Some b → reach h ws b →
        ∀ c, nth_error (M.st_store s) l = Some c → ∀ y, In y (cell_atom c :: cell_args c) →
        ∃ u, (∀ b', word_blk u = Some b' → reach h ws b') ∧ repr_val m h y u.
    { move=> l0 b Hl Hr c Hc y Hy.
      case: (Hsi _ _ Hl) => c' [wa [ws' [Hc' [Hb [Ha Hws]]]]].
      have E : c' = c by congruence. subst c'.
      have Hf : ∀ u, u ∈ wa :: ws' → ∀ b', word_blk u = Some b' → reach h ws b'.
      { move=> u Hu b' Hb'. apply: rc_field Hr Hb _ Hb'. by do 2 apply: list_elem_of_further. }
      case: Hy => [<-|/list_elem_of_In /list_elem_of_lookup [j Hj]].
      - exists wa. split=> //. apply: Hf. exact: list_elem_of_here.
      - case: (Forall2_lookup_l _ _ _ _ _ Hws Hj) => u [Hu Hyu]. exists u. split=> //.
        apply: Hf. apply: list_elem_of_further. exact: list_elem_of_lookup_2 Hu. }
    elim=> [v l0 Hv Hl|l0 c y l' _ [b [Hb [Hr _]]] Hc Hy Hl].
    - case: (Hro _ Hv) => [E|[w [Hw Hvw]]]; first by rw E in Hl.
      case: (repr_leaves _ _ _ _ _ Hvw Hw _ Hl) => b [Hb Hr]. exists b. split_and! => //.
      exact: Hcell.
    - case: (Hcell _ _ Hb Hr _ Hc _ Hy) => u [Hu Hyu].
      case: (repr_leaves _ _ _ _ _ Hyu Hu _ Hl) => b' [Hb' Hr']. exists b'. split_and! => //.
      exact: Hcell.
  Qed.

  Lemma fgn_keep m h h' ws v w :
    keep h h' ws → repr_val m h v w → (∀ b, word_blk w = Some b → reach h ws b) →
    fgn_inert fw h v → ∀ k, In k (fkeys v) → inert h' (fw k).
  Proof.
    move=> K Hv Hw Hf k Hk. apply: (inert_keep h _ _ (Hf _ Hk)) => b Eb.
    have Hr := repr_leaves _ _ _ _ _ Hv Hw (FK.LForeign k) (proj2 (ForeignKeysRepr.leaves_fkeys _ _) Hk) _ Eb.
    apply: K Hr _. rw -Eb. exact: Hf.
  Qed.

  Definition live_q (h' : gmap blk block) (s : M.state) : FK.leaf → Prop :=
    FK.lq (λ k, inert h' (fw k)) (λ l, lreach gd s l ∨ (length (M.st_store s) ≤ l)%nat).

  (** The live keys of [s] are inert in [h'] if [h'] keeps the blocks
      reached from [ws]. *)
  Lemma transfer m h h' ws s :
    rooted m h ws s → store_inv acc_pc fw m h (M.st_store s) → keep h h' ws →
    fgn_live fw gd h s → Forall (fgn_inert fw h) gd →
    FK.fk (live_q h' s) s ∧ FK.fvs (live_q h' s) gd.
  Proof.
    move=> Hro Hsi K [Hlv Hlc] Hgd.
    have Hval : ∀ v, In v (root_vals s ++ gd) → fgn_inert fw h v → FK.fv (live_q h' s) v.
    { move=> v Hv Hf. apply/ForeignKeysRepr.fv_fkeys. split.
      - move=> k Hk. case: (Hro _ Hv) => [E|[w [Hw Hvw]]].
        + by move/ForeignKeysRepr.leaves_fkeys: Hk; rw E.
        + exact: fgn_keep K Hvw Hw Hf _ Hk.
      - move=> l Hl. left. exact: lr_root Hv Hl. }
    have Hroot : ∀ v, In v (root_vals s) → FK.fv (live_q h' s) v.
    { move=> v Hv. apply: Hval (Hlv _ Hv). apply/in_app_iff. by left. }
    have Hcellv : ∀ l c y, lreach gd s l → nth_error (M.st_store s) l = Some c →
        In y (cell_atom c :: cell_args c) → fgn_inert fw h y → FK.fv (live_q h' s) y.
    { move=> l c y Hl Hc Hy Hf. apply/ForeignKeysRepr.fv_fkeys. split.
      - move=> k Hk. case: (lreach_rooted _ _ _ _ _ Hro Hsi Hl) => b [_ [_ Hu]].
        case: (Hu _ Hc _ Hy) => u [Hu' Hyu]. exact: fgn_keep K Hyu Hu' Hf _ Hk.
      - move=> l' Hl'. left. exact: lr_cell Hl Hc Hy Hl'. }
    split; last first.
    { apply/Forall_forall => v /list_elem_of_In Hv. apply: Hval; first by apply/in_app_iff; right.
      exact: (proj1 (Forall_forall _ _) Hgd _ (proj2 (list_elem_of_In _ _) Hv)). }
    split.
    - apply: Hroot. by left.
    - apply: Hroot. by right; left.
    - apply/Forall_forall => -[v|?|?] Hi //=. exact: Hroot (in_root_vals_sp _ _ Hi).
    - move=> l c [Hl|Hl] Hc /=.
      + case: (Hlc _ _ Hl Hc) => Ha Hs. split.
        * apply: Hcellv Hl Hc _ Ha. by left.
        * apply/Forall_forall => y Hy. apply: Hcellv Hl Hc _ (Hs _ Hy).
          right. exact/list_elem_of_In.
      + by rw (proj2 (nth_error_None _ _) Hl) in Hc.
    - move=> l Hl /=. by right.
  Qed.

  (** Back from the invariant of ForeignKeys. *)
  Lemma live_of_fk h P L s :
    FK.fk (FK.lq P L) s → FK.fvs (FK.lq P L) gd → (∀ k, P k → inert h (fw k)) →
    (∀ l, lreach gd s l → L l) ∧ fgn_live fw gd h s ∧ Forall (fgn_inert fw h) gd.
  Proof.
    move=> Hfk Hgd HP.
    have Hroot : ∀ v, In v (root_vals s) → FK.fv (FK.lq P L) v.
    { case: Hfk => Ha He Hs _ _ v [<-|[<-|Hv]] //.
      move: Hv => /in_flat_map [[v'|?|?] [Hi /= Hv]] //. case: Hv => [<-|[]].
      exact: (proj1 (Forall_forall _ _) Hs _ (proj2 (list_elem_of_In _ _) Hi)). }
    have Hall : ∀ v, In v (root_vals s ++ gd) → FK.fv (FK.lq P L) v.
    { move=> v /in_app_iff [Hv|Hv]; first exact: Hroot.
      exact: (proj1 (Forall_forall _ _) Hgd _ (proj2 (list_elem_of_In _ _) Hv)). }
    have Hin : ∀ v, FK.fv (FK.lq P L) v → fgn_inert fw h v.
    { move=> v /ForeignKeysRepr.fv_fkeys [H _] k Hk. exact: HP (H _ Hk). }
    have HL : ∀ l, lreach gd s l → L l.
    { move=> l0. elim=> [v l Hv Hl|l c y l' _ IH Hc Hy Hl].
      - exact: (proj2 (proj1 (ForeignKeysRepr.fv_fkeys _ _ _) (Hall _ Hv))) _ Hl.
      - case: (FK.fk_store _ _ Hfk _ _ IH Hc) => Ha Hs.
        have Hfy : FK.fv (FK.lq P L) y.
        { case: Hy => [<-|Hy] //. exact: (proj1 (Forall_forall _ _) Hs _ (proj2 (list_elem_of_In _ _) Hy)). }
        exact: (proj2 (proj1 (ForeignKeysRepr.fv_fkeys _ _ _) Hfy)) _ Hl. }
    split=> //. split; last first.
    { apply/Forall_forall => v Hv. apply: Hin. exact: (proj1 (Forall_forall _ _) Hgd _ Hv). }
    split; first by move=> v Hv; apply: Hin; exact: Hroot.
    move=> l c Hl Hc. case: (FK.fk_store _ _ Hfk _ _ (HL _ Hl) Hc) => Ha Hs. split.
    - exact: Hin.
    - move=> y Hy. apply: Hin. exact: (proj1 (Forall_forall _ _) Hs _ Hy).
  Qed.

  Lemma rooted_of m σ s :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    rooted m (st_heap σ) (st_roots σ ++ ir_list gdp) s ∧
    rooted m (st_heap σ) (st_env σ :: st_stack σ ++ ir_list gdp) (with_accu s).
  Proof.
    move=> [_ Hst Ha He _ _] [Hg _].
    have Hroot : ∀ ws w, w ∈ ws → ∀ b, word_blk w = Some b → reach (st_heap σ) ws b.
    { move=> ws w Hw b Hb. exact: rc_root Hw Hb. }
    have Hgd : ∀ ws, ir_gdata gdp ∈ ws → ∀ v, In v gd →
        ∃ w, (∀ b, word_blk w = Some b → reach (st_heap σ) ws b) ∧ repr_val m (st_heap σ) v w.
    { move=> ws Hws v /list_elem_of_In /list_elem_of_lookup [j Hj].
      move: Hws. inversion Hg; subst => Hws; first done.
      case: (Forall2_lookup_l _ _ _ _ _ H4 Hj) => u [Hu Hvu]. exists u. split=> // b' Hb'.
      apply: (rc_field _ _ b _ u b' (rc_root _ _ _ b Hws erefl) H2) => //.
      exact: list_elem_of_lookup_2 Hu. }
    have Hsp : ∀ ws, (∀ w, w ∈ st_stack σ → w ∈ ws) → ∀ v, SVal v ∈ M.st_sp s →
        ∃ w, (∀ b, word_blk w = Some b → reach (st_heap σ) ws b) ∧ repr_val m (st_heap σ) v w.
    { move=> ws Hws v /list_elem_of_lookup [j Hj].
      case: (Forall2_lookup_l _ _ _ _ _ Hst Hj) => u [Hu Hvu]. exists u. split=> //.
      apply: Hroot. apply: Hws. exact: list_elem_of_lookup_2 Hu. }
    have Hsp' : ∀ v, In v (flat_map (λ i, match i with SVal v => [v] | _ => [] end) (M.st_sp s)) →
        SVal v ∈ M.st_sp s.
    { move=> v /in_flat_map [[v'|?|?] [Hi /= Hv]] //. case: Hv => [<-|[]]. exact/list_elem_of_In. }
    split.
    - move=> v /in_app_iff [[<-|[<-|Hv]]|Hv]; right.
      + exists (st_accu σ). split=> //. apply: Hroot. memr.
      + exists (st_env σ). split=> //. apply: Hroot. memr.
      + apply: Hsp (Hsp' _ Hv) => w Hw. memh.
      + apply: Hgd Hv. memr.
    - move=> v /in_app_iff [[<-|[<-|Hv]]|Hv]; [by left|right..].
      + exists (st_env σ). split=> //. apply: Hroot. memr.
      + apply: Hsp (Hsp' _ Hv) => w Hw. memh.
      + apply: Hgd Hv. memr.
  Qed.

  Lemma lreach_mapped m σ s l :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) → lreach gd s l → is_Some (m !! l).
  Proof.
    move=> Hr Hgd Hl. case: (rooted_of _ _ _ Hr Hgd) => Hro _.
    case: (lreach_rooted _ _ _ _ _ Hro (rs_store _ _ _ _ Hr) Hl) => b [Hb _]. by exists b.
  Qed.

  Lemma fgn_live_of_store m σ s :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    (∀ v, In v (root_vals s) → fgn_inert fw (st_heap σ) v) →
    fgn_store fw m (st_heap σ) (M.st_store s) → fgn_live fw gd (st_heap σ) s.
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Hv Hs. split=> // l c Hl Hc. exact: Hs _ _ (lreach_mapped _ _ _ _ Hr Hgd Hl) Hc.
  Qed.

  Local Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw M.opcode_of_word_number; cbn beta iota zeta; rw ?Z.sub_add.
  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count M.fetch_labels
          M.code_val M.block_index field M.fields_from M.offset_closure M.is_accu
          Nat.leb Nat.ltb Z.leb Z.ltb Z.shiftr Z.land Z.modulo Z.pow].

  Lemma drop_step m σ s s' op :
    repr_state acc_pc fw m σ s → operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    dropcase prog op (fetched σ) → M.step prog gd s = Some (M.Continue s') →
    M.step prog gd (with_accu s) = Some (M.Continue s').
  Proof.
    move=> Hr Hop Hd.
    have := pc_ok_repr prog acc_pc prog_acc op σ (M.st_pc s) (rs_pc _ _ _ _ Hr) Hop.
    rw /pc_ok Z.add_simpl_r.
    case: s Hr => pc2 sp accu env extra sto [/= _ Hst _ _ Hx Hsi] [[-> Hf]|[_ E]]; last by subst op.
    move: Hd. rw /dropcase /fetched /=. rw /with_accu /=.
    case: op Hop Hf => // Hop Hf.
    1: { move=> [rp [w [Hrp [Hrx [Hw Hacc]]]]]. dec Hf.
      rw (fetch_count_of _ _ _ Hrp); last lia. simpl_exec.
      have -> : (Z.to_nat rp <=? extra)%nat = true by apply Nat.leb_le; lia.
      case Ev: M.nth_val => [v|] //.
      have Hv : repr_val m (st_heap σ) v w by apply: nth_val_repr Hst Hw Ev.
      by rw (is_accu_repr acc_pc fw _ _ _ _ _ Hsi Hv Hacc). }
    all: move=> H0; have H1 : operand prog (st_pc σ + 1 + 1) = Some 0 := H0;
      dec Hf; case: M.fetch_count => [nf|] //=; rw (fetch_count_of _ _ _ H1) //=;
      case: M.fetch_count => [st|] //=; case: M.fetch_labels => [tl|] //=; case: M.fetch_labels => [ll|] //=.
  Qed.

  Lemma setfield_cell m σ s s' b :
    repr_state acc_pc fw m σ s → operand prog (st_pc σ) = Some (Z.of_nat (opcode_number SETFIELD)) →
    st_accu σ = WPtr b → M.step prog gd s = Some (M.Continue s') → ¬ inert (st_heap σ) (WPtr b).
  Proof.
    move=> Hr Hop Eb.
    have := pc_ok_repr prog acc_pc prog_acc SETFIELD σ (M.st_pc s) (rs_pc _ _ _ _ Hr) Hop.
    rw /pc_ok Z.add_simpl_r.
    case: s Hr => pc2 sp accu env extra sto [_ _ Ha _ _ [_ Hsi]] [[E Hf]|[_ //]].
    simpl in E, Ha, Eb. subst pc2.
    dec Hf. case: M.fetch_count => [n|] //=. simpl_exec.
    move: Hsi. case: accu Ha => //= l Ha Hsi _ [t [ns Hb]].
    rw Eb in Ha. inversion Ha; subst.
    match goal with Hl : m !! l = Some b |- _ =>
      case: (Hsi _ _ Hl) => c [wa [ws [_ [Hb' _]]]] end.
    rw Hb in Hb'. case: Hb' => _. clear Hb. by case: ns.
  Qed.


  Lemma live_step m σ σ' s s' :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    step_pi prog acc_pc gdp σ σ' → M.step prog gd s = Some (M.Continue s') →
    fgn_live fw gd (st_heap σ) s → Forall (fgn_inert fw (st_heap σ)) gd →
    fgn_live fw gd (st_heap σ') s' ∧ Forall (fgn_inert fw (st_heap σ')) gd.
  Proof.
    move=> Hr Hgd Hs Hst Hl Hg.
    case: (step_pi_keep _ _ _ _ _ Hs) => op [Hop K].
    have Hsf : op = SETFIELD → ∀ b, st_accu σ = WPtr b → ¬ inert (st_heap σ) (WPtr b).
    { move=> E b Eb. subst op. exact: setfield_cell Hr Hop Eb Hst. }
    case: (rooted_of _ _ _ Hr Hgd) => Hro Hro'.
    case: (K Hsf) => [K'|[Hd K']].
    - case: (transfer _ _ _ _ _ Hro (rs_store _ _ _ _ Hr) K' Hl Hg) => Hfk Hfg.
      have Hfk' := FK.fk_step _ _ _ Hfg _ _ Hfk Hst.
      case: (live_of_fk (st_heap σ') _ _ _ Hfk' Hfg (λ k H, H)) => _ [? ?]. by split.
    - have Hst' := drop_step _ _ _ _ _ Hr Hop Hd Hst.
      case: (transfer _ _ _ _ _ Hro' (rs_store _ _ _ _ Hr) K'
               (fgn_live_with_accu _ _ _ _ Hl) Hg) => Hfk Hfg.
      have Hfk' := FK.fk_step _ _ _ Hfg _ _ Hfk Hst'.
      case: (live_of_fk (st_heap σ') _ _ _ Hfk' Hfg (λ k H, H)) => _ [? ?]. by split.
  Qed.

  Lemma live_gc m σ σ' s :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    gc_step_full gdp σ σ' →
    fgn_live fw gd (st_heap σ) s → Forall (fgn_inert fw (st_heap σ)) gd →
    fgn_live fw gd (st_heap σ') s ∧ Forall (fgn_inert fw (st_heap σ')) gd.
  Proof.
    move=> Hr Hgd Hgc Hl Hg.
    case: (rooted_of _ _ _ Hr Hgd) => Hro _.
    case: (transfer _ _ _ _ _ Hro (rs_store _ _ _ _ Hr) (gc_keep _ _ _ Hgc) Hl Hg)
      => Hfk Hfg.
    case: (live_of_fk (st_heap σ') _ _ _ Hfk Hfg (λ k H, H)) => _ [? ?]. by split.
  Qed.
  Definition live_set (s : M.state) : gset nat :=
    lfix (M.st_store s) (list_to_set (flat_map vlocs (root_vals s ++ gd))).

  Lemma live_set_lreach s l : l ∈ live_set s → lreach gd s l.
  Proof.
    apply: lfix_ind.
    - move=> x /elem_of_list_to_set /list_elem_of_In /in_flat_map [v [Hv Hx]].
      apply: lr_root Hv _. exact/vlocs_spec.
    - move=> l0 x Hl. rw /crefs. case E: (nth_error (M.st_store s) l0) => [c|] // /in_flat_map [y [Hy Hx]].
      apply: lr_cell Hl E Hy _. exact/vlocs_spec.
  Qed.

  Lemma lreach_live_set s l : lreach gd s l → l ∈ live_set s.
  Proof.
    elim=> [v l0 Hv Hl|l0 c y l' _ IH Hc Hy Hl].
    - apply: lfix_S0. apply/elem_of_list_to_set/list_elem_of_In/in_flat_map. exists v.
      split=> //. exact/vlocs_spec.
    - apply: lfix_closed IH _. rw /crefs Hc. apply/in_flat_map. exists y. split=> //. exact/vlocs_spec.
  Qed.

  Lemma repr_restrict (X : gset nat) m h v w :
    repr_val m h v w → (∀ l, In (FK.LRef l) (FK.leaves v) → l ∈ X) →
    repr_val (filter (λ kv, kv.1 ∈ X) m) h v w.
  Proof.
    have Hn b : not_cell m b → not_cell (filter (λ kv, kv.1 ∈ X) m) b.
    { apply: not_cell_sub. exact: map_filter_subseteq. }
    have Hfs : ∀ fs ws, Forall2 (λ v w, (∀ l, In (FK.LRef l) (FK.leaves v) → l ∈ X) →
          repr_val (filter (λ kv, kv.1 ∈ X) m) h v w) fs ws →
        (∀ l, In (FK.LRef l) (flat_map FK.leaves fs) → l ∈ X) →
        Forall2 (repr_val (filter (λ kv, kv.1 ∈ X) m) h) fs ws.
    { move=> fs ws HF. elim: HF => [|v' w' fs' ws' Hv _ IH] HS /=; constructor.
      - apply: Hv => l Hl. apply: HS. apply/in_app_iff. by left.
      - apply: IH => l Hl. apply: HS. apply/in_app_iff. by right. }
    move=> H. elim/repr_val_ind': H => /=.
    - by constructor.
    - by constructor.
    - move=> t fs b ws Hb Htg _ IH Hnc HS. apply: RBlock => //; [exact: Hfs IH HS|exact: Hn].
    - move=> cp info env b c ws Hb Hc _ IH Hnc HS. apply: RClos => //; [exact: Hfs IH HS|exact: Hn].
    - move=> k Hk _. constructor. move: Hk. case: (fw k) => //= b [Hb Hnc]. split=> //. exact: Hn.
    - move=> cp b c Hb Hc Hnc _. apply: RCode => //. exact: Hn.
    - by constructor.
    - move=> cps env i b cs ws Hb Hc _ IH Hi Hl Hnc HS. apply: RInfix => //; [exact: Hfs IH HS|exact: Hn].
    - move=> cps b cs Hb Hc Hnc _. apply: RCodes => //. exact: Hn.
    - move=> l b Hl HS. apply: RRef. apply/map_lookup_filter_Some. split=> //. apply: HS. by left.
    - by constructor.
    - move=> es d b ws wd Hb _ IH _ IHd Hnc HS. apply: RArray => //.
      + apply: Hfs IH _ => l Hl. apply: HS. apply/in_app_iff. by left.
      + apply: IHd => l Hl. apply: HS. apply/in_app_iff. by right.
      + exact: Hn.
    - move=> op b Hb Hnc _. apply: RCamlprim => //. exact: Hn.
  Qed.

  Lemma restrict_vals (X : gset nat) m h fs ws :
    (∀ v, In v fs → ∀ l, In (FK.LRef l) (FK.leaves v) → l ∈ X) →
    Forall2 (repr_val m h) fs ws → Forall2 (repr_val (filter (λ kv, kv.1 ∈ X) m) h) fs ws.
  Proof.
    move=> HS HF. elim: HF HS => [|v w fs' ws' Hv _ IH] HS; constructor.
    - apply: repr_restrict Hv _. apply: HS. by left.
    - apply: IH => v' Hv'. apply: HS. by right.
  Qed.

  (** The location map restricted to the live locations. *)
  Lemma restrict_state m σ s :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    let m' := filter (λ kv, kv.1 ∈ live_set s) m in
    repr_state acc_pc fw m' σ s ∧ repr_gd m' (st_heap σ) ∧ ∀ l, is_Some (m' !! l) → lreach gd s l.
  Proof.
    move=> [Hpc Hst Ha He Hx [Hinj Hsi]] [Hg [N [HN Ht]]] m'.
    have HS : ∀ v, In v (root_vals s ++ gd) → ∀ l, In (FK.LRef l) (FK.leaves v) → l ∈ live_set s.
    { move=> v Hv l Hl. apply: lreach_live_set. exact: lr_root Hv Hl. }
    have HR : ∀ v, In v (root_vals s) → ∀ l, In (FK.LRef l) (FK.leaves v) → l ∈ live_set s.
    { move=> v Hv. apply: HS. apply/in_app_iff. by left. }
    split; [split=> //|split].
    - have Hin : ∀ v, SVal v ∈ M.st_sp s → In v (root_vals s) by move=> v; exact: in_root_vals_sp.
      move: Hin. elim: Hst => [|i w sp' ws' Hi _ IH] Hin; constructor.
      + case: i Hi Hin => [v|cp|n] Hv Hin //=. apply: repr_restrict Hv _. apply: HR. apply: Hin.
        exact: list_elem_of_here.
      + apply: IH => v Hv. apply: Hin. exact: list_elem_of_further.
    - apply: repr_restrict Ha _. apply: HR. by left.
    - apply: repr_restrict He _. apply: HR. by right; left.
    - split.
      + move=> l1 l2 b /map_lookup_filter_Some [H1 _] /map_lookup_filter_Some [H2 _]. exact: Hinj H1 H2.
      + move=> l b /map_lookup_filter_Some [Hl HX].
        case: (Hsi _ _ Hl) => c [wa [ws [Hc [Hb [Hca Hcs]]]]]. exists c, wa, ws. split_and! => //.
        * apply: repr_restrict Hca _ => l' Hl'. apply: lreach_live_set.
          apply: lr_cell (live_set_lreach _ _ HX) Hc _ Hl'. by left.
        * apply: restrict_vals Hcs => y Hy l' Hl'. apply: lreach_live_set.
          apply: lr_cell (live_set_lreach _ _ HX) Hc _ Hl'. by right.
    - split.
      + apply: repr_restrict Hg _ => l /= /in_flat_map [v [Hv Hl]]. apply: HS Hl.
        apply/in_app_iff. by right.
      + exists N. split=> //. apply: repr_restrict Ht _ => l /= /in_flat_map [y [/in_map_iff [n [<- _]] []]].
    - move=> l [b /map_lookup_filter_Some [_ HX]]. exact: live_set_lreach.
  Qed.

  (** The foreign words of a reading are blocks of the heap, if pointers. *)
  Lemma fkeys_some m h v w : repr_val m h v w →
    ∀ j b0, In j (fkeys v) → fw j = WPtr b0 → is_Some (h !! b0).
  Proof using.
    have Hfs : ∀ fs (ws : list word), Forall2 (λ v w, ∀ j b0, In j (fkeys v) → fw j = WPtr b0 → is_Some (h !! b0)) fs ws →
        ∀ j b0, In j (flat_map fkeys fs) → fw j = WPtr b0 → is_Some (h !! b0).
    { move=> fs ws HF j b0 /in_flat_map [y [/list_elem_of_In /list_elem_of_lookup [i Hi] Hj]] E.
      case: (Forall2_lookup_l _ _ _ _ _ HF Hi) => u [_ Hu]. exact: Hu _ _ Hj E. }
    move=> H. elim/repr_val_ind': H
      => [n|t|t fs b ws' Hb _ _ IH Hn|cp info env b c ws' Hb Hc _ IH Hn|k Hk|cp b c Hb Hc Hn|cp c Hc
         |cps env i b cs ws' Hb Hc _ IH Hi Hl Hn|cps b cs Hb Hc Hn|l b Hl|n
         |es d b ws' wd Hb _ IH _ IHd Hn|op b Hb Hn] j b0 //=.
    - exact: (Hfs _ _ IH).
    - exact: (Hfs _ _ IH).
    - move=> [<-|[]] E. move: Hk. rw E => -[[bl [Hbl _]] _]. by exists bl.
    - exact: (Hfs _ _ IH).
    - move=> /in_app_iff [Hj|Hj]; [exact: (Hfs _ _ IH _ _ Hj)|exact: IHd].
  Qed.

  (** A step to a state [σ'] represented in a heap that agrees with [h] on
      the blocks of both. *)
  Lemma live_agree m σ' s' h :
    repr_state acc_pc fw m σ' s' → repr_gd m (st_heap σ') →
    (∀ b, is_Some (h !! b) → is_Some (st_heap σ' !! b) → st_heap σ' !! b = h !! b) →
    (∀ v, In v (root_vals s' ++ gd) → fgn_inert fw h v) →
    (∀ l c, lreach gd s' l → nth_error (M.st_store s') l = Some c → fgn_cell fw h c) →
    fgn_live fw gd (st_heap σ') s' ∧ Forall (fgn_inert fw (st_heap σ')) gd.
  Proof.
    move=> Hr Hgd Hag Hv Hc.
    have Hval : ∀ v w, repr_val m (st_heap σ') v w → fgn_inert fw h v → fgn_inert fw (st_heap σ') v.
    { move=> v w Hvw Hf j Hj. apply: (inert_keep h _ _ (Hf _ Hj)) => b0 Eb. apply: Hag.
      - move: (Hf _ Hj). rw Eb => /inert_some [bl Hbl]. by exists bl.
      - exact: fkeys_some Hvw _ _ Hj Eb. }
    case: (rooted_of _ _ _ Hr Hgd) => Hro _.
    have Hroot : ∀ v, In v (root_vals s' ++ gd) → fgn_inert fw (st_heap σ') v.
    { move=> v Hin. case: (Hro _ Hin) => [E|[w [_ Hvw]]]; last exact: Hval Hvw (Hv _ Hin).
      move=> j /ForeignKeysRepr.leaves_fkeys. by rw E. }
    split; last first.
    { apply/Forall_forall => v /list_elem_of_In Hin. apply: Hroot. apply/in_app_iff. by right. }
    split; first by move=> v Hin; apply: Hroot; apply/in_app_iff; left.
    move=> l c Hl Hcl. case: (Hc _ _ Hl Hcl) => Ha Hs.
    case: (lreach_rooted _ _ _ _ _ Hro (rs_store _ _ _ _ Hr) Hl) => b [_ [_ Hu]].
    split.
    - case: (Hu _ Hcl (cell_atom c) (or_introl erefl)) => u [_ Hyu]. exact: Hval Hyu Ha.
    - move=> y Hy. case: (Hu _ Hcl y (or_intror (proj1 (list_elem_of_In _ _) Hy))) => u [_ Hyu].
      exact: Hval Hyu (Hs _ Hy).
  Qed.

  Lemma live_keep m σ h' s s' :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    keep (st_heap σ) h' (st_roots σ ++ ir_list gdp) → M.step prog gd s = Some (M.Continue s') →
    fgn_live fw gd (st_heap σ) s → Forall (fgn_inert fw (st_heap σ)) gd →
    fgn_live fw gd h' s' ∧ Forall (fgn_inert fw h') gd.
  Proof.
    move=> Hr Hgd K Hst Hl Hg. case: (rooted_of _ _ _ Hr Hgd) => Hro _.
    case: (transfer _ _ _ _ _ Hro (rs_store _ _ _ _ Hr) K Hl Hg) => Hfk Hfg.
    have Hfk' := FK.fk_step _ _ _ Hfg _ _ Hfk Hst.
    case: (live_of_fk h' _ _ _ Hfk' Hfg (λ k H, H)) => _ [? ?]. by split.
  Qed.

  Lemma arr_call_sub op h1 ws w h2 : arr_call_result op h1 ws w h2 → h1 ⊆ h2.
  Proof using.
    rw arr_call_result_unseal /arr_call_result_def.
    case: arr_eval_words => [[v|i|l d]|] //; try (move=> [_ ->]; reflexivity).
    case=> [[_ [_ ->]]|[_ [b [Hb [_ ->]]]]]; [reflexivity|exact: insert_subseteq].
  Qed.

  Lemma ccall_keep k nt σ σ' : ccall_step prog gdp k nt σ σ' →
    keep (st_heap σ) (st_heap σ') (st_roots σ ++ ir_list gdp).
  Proof using.
    case=> [pc stk a e x h w ofs _ _ _|pc stk a e x h σ'' _ Hc]; first (apply: keep_sub; reflexivity).
    inversion Hc as [? ? ? ? ? ? n bg gbl wf op h1 w h2 _ _ _ _ _ _ _ _ _ Hcol Hres]; subst.
    move=> b0 Hr Hi /=. case: (collect_reach _ _ _ _ _ Hcol (λ _ H, H) Hr) => E _.
    case: (inert_some _ _ Hi) => bl Hbl. rw Hbl. rw Hbl in E. exact: lookup_weaken E (arr_call_sub _ _ _ _ _ Hres).
  Qed.

  Lemma mkparray_step pc sp accu env extra sto s' :
    pc ∈ M.clit prog → operand prog pc = Some (Z.of_nat (opcode_number MAKEBLOCK1)) →
    operand prog (pc + 1) = Some 0 →
    M.step prog gd (M.mkState (Cpos pc) sp accu env extra sto) = Some (M.Continue s') →
    ∃ es d p, accu = Vblock 0 [Vblock 0 es; d] ∧ s' = M.mkState p sp (Varray es d) env extra sto.
  Proof using.
    move=> Hlit Hop Ht. rw /M.step; cbn [M.st_pc]. rw (decode_mkparray _ _ Hlit Hop Ht).
    cbn beta iota zeta. rw /M.exec. cbn iota.
    case: accu => // - [|tp|tp] // [|vel [|dv [|? ?]]] //; case: vel => // - [|?|?] // es [<-].
    by eexists _, _, _.
  Qed.

  (** An adoption: the live values of the new state are those of the old
      one, read in a heap that differs from the old one by deletions and a
      fresh block. *)
  Lemma live_adopt m pc stk env x h k war d l b s s' :
    pc + 1 - 1 ∈ M.clit prog → operand prog pc = Some (Z.of_nat (opcode_number MAKEBLOCK1)) →
    operand prog (pc + 1) = Some 0 →
    h !! k = Some (Block 0 [war; d]) → arr_elems h war = Some l →
    adopt_ok (stk ++ env :: ir_list gdp) h k war d → h !! b = None →
    repr_state acc_pc fw m (St pc stk (WPtr k) env x h) s → repr_gd m h →
    M.step prog gd s = Some (M.Continue s') → fgn_live fw gd h s → Forall (fgn_inert fw h) gd →
    fgn_live fw gd (<[b := Block parray_tag (d :: l)]>
      (delete k (match war with WPtr ar => delete ar h | _ => h end))) s' ∧
    Forall (fgn_inert fw (<[b := Block parray_tag (d :: l)]>
      (delete k (match war with WPtr ar => delete ar h | _ => h end)))) gd.
  Proof using prog_acc gd_tailcall.
    move=> Hlit Hop Ht Hk El Hok Hb [/= Hpc' Hst Ha He Hx Hs] Hgd Hstep Hl Hg.
    case: s Hpc' Hst Ha He Hx Hs Hstep Hl => pc2 sp accu envv extra sto /= Hpc' Hst Ha He Hx Hs Hstep Hl.
    case: pc2 Hpc' Hstep Hl => [p|] /= Hpc' Hstep Hl; last first.
    { subst pc. move: Hop. rw prog_acc => -[E]. discriminate E. }
    subst pc.
    have Hlit' : p ∈ M.clit prog by move: Hlit; rw Z.add_simpl_r.
    have [es [dv [p' [Ea Es']]]] := mkparray_step _ _ _ _ _ _ _ Hlit' Hop Ht Hstep. subst accu s'.
    have Ep : p = p + 1 - 1 by lia. rw Ep in Hop Hstep.
    have [s'' [[<-] [Hr' Hgd']]] := adopt_refine prog gd acc_pc fw gdp (na := na)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hlit Hop Ht Hk El Hok Hb Hst Ha He Hx Hgd Hs Hstep.
    apply: (live_agree _ _ _ h Hr' Hgd').
    - move=> b0 [bl0 Hb0] /= [bl1]. have Nb : b ≠ b0 by move=> E; subst; congruence.
      rw lookup_insert_ne // => Hb1. rw Hb1.
      have Hsub : delete k (match war with WPtr ar => delete ar h | _ => h end) ⊆ h.
      { etransitivity; first exact: delete_subseteq. case: (war) => *; try reflexivity. exact: delete_subseteq. }
      by rw (lookup_weaken _ _ _ _ Hb1 Hsub).
    - move=> v /in_app_iff [[<-|Hv]|Hv].
      + move=> j Hj. apply: (proj1 Hl (Vblock 0 [Vblock 0 es; dv])); first by left.
        rw /= app_nil_r. exact: Hj.
      + apply: (proj1 Hl). by right.
      + exact: (proj1 (Forall_forall _ _) Hg _ (proj2 (list_elem_of_In _ _) Hv)).
    - move=> l0 c Hl0 Hc. apply: (proj2 Hl) _ _ _ Hc.
      elim: Hl0 => [v l1 Hv Hl1|l1 c1 y l2 _ IH Hc1 Hy Hl2]; last exact: lr_cell IH Hc1 Hy Hl2.
      move: Hv Hl1 => /in_app_iff [[<-|Hv]|Hv] Hl1.
      + apply: (lr_root _ _ (Vblock 0 [Vblock 0 es; dv])); first by left.
        move: Hl1 => /=. by rw app_nil_r.
      + apply: lr_root _ Hl1. right. apply/in_app_iff. by left.
      + apply: lr_root _ Hl1. apply/in_app_iff. by right.
  Qed.

  (** The same for a step of the machine with arrays: an adoption, whose
      blocks are reached from [accu] only ([adopt_ok]), or a call, whose
      collection roots the whole state. *)
  Lemma live_step_pa m σ σ' s s' :
    repr_state acc_pc fw m σ s → repr_gd m (st_heap σ) →
    step_pa prog (M.clit prog) acc_pc gdp σ σ' → M.step prog gd s = Some (M.Continue s') →
    fgn_live fw gd (st_heap σ) s → Forall (fgn_inert fw (st_heap σ)) gd →
    fgn_live fw gd (st_heap σ') s' ∧ Forall (fgn_inert fw (st_heap σ')) gd.
  Proof using prog_acc gd_tailcall.
    move=> Hr Hgd [op [Hop Hh]] Hst Hl Hg.
    move Ef: (fetched σ) Hh => σf Hh. case: Hh Hop Ef.
    - move=> op1 σ0 σ1 _ Hh Hop E. subst σ0. exact: live_step Hr Hgd (ex_intro _ op1 (conj Hop Hh)) Hst Hl Hg.
    - move=> pc stk env x h k war d l b Hlit Ht Hk El Hok Hb Hop E.
      case: σ Hr Hgd Hl Hg E Hop => pc0 stk0 a0 e0 x0 h0 Hr Hgd Hl Hg /= [E1 E2 E3 E4 E5 E6] Hop. subst.
      exact: live_adopt Hlit Hop Ht Hk El Hok Hb Hr Hgd Hst Hl Hg.
    - move=> op1 kk nt σ0 σ1 _ Hcc _ E. subst σ0. exact: live_keep Hr Hgd (ccall_keep _ _ _ _ Hcc) Hst Hl Hg.
  Qed.

  Lemma fgn_star_aux m σ0 σ1 s0 :
    repr_state acc_pc fw m σ0 s0 → repr_gd m (st_heap σ0) →
    safe prog gd s0 → accu_ok prog gd s0 →
    fgn_live fw gd (st_heap σ0) s0 → Forall (fgn_inert fw (st_heap σ0)) gd →
    rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ1 →
    ∃ s1 m', M.star prog gd s0 s1 ∧ repr_state acc_pc fw m' σ1 s1 ∧ repr_gd m' (st_heap σ1) ∧
      fgn_live fw gd (st_heap σ1) s1 ∧ Forall (fgn_inert fw (st_heap σ1)) gd.
  Proof.
    move=> Hr Hgd Hsafe Hacc Hl Hg Hrtc.
    elim: Hrtc m s0 Hr Hgd Hsafe Hacc Hl Hg => {σ0 σ1} [σ|σ1 σ2 σ3 H12 _ IH]
      m s Hr Hgd Hsafe Hacc Hl Hg.
    - exists s, m. split; first exact: M.star_refl. done.
    - case: H12 => H12.
      + case: (step_pa_refine_rel prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd H12
                 (Hsafe s (M.star_refl _ _ _)) (Hacc s (M.star_refl _ _ _)))
          => s2 [m2 [Hs2 [Hr2 Hgd2]]].
        case: (live_step_pa _ _ _ _ _ Hr Hgd H12 (M.step_sound _ _ _ _ Hs2) Hl Hg)
          => Hl2 Hg2.
        case: (IH m2 s2 Hr2 Hgd2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2) Hl2 Hg2)
          => s3 [m3 [Hs3 H3]].
        exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
      + case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd H12) => m2 [_ [Hr2 Hgd2]].
        case: (live_gc _ _ _ _ Hr Hgd H12 Hl Hg) => Hl2 Hg2.
        exact: IH Hr2 Hgd2 Hsafe Hacc Hl2 Hg2.
  Qed.

  Theorem fgn_star m σ0 σ1 s0 :
    repr_state acc_pc fw m σ0 s0 → repr_gd m (st_heap σ0) →
    safe prog gd s0 → accu_ok prog gd s0 →
    fgn_live fw gd (st_heap σ0) s0 → Forall (fgn_inert fw (st_heap σ0)) gd →
    rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ1 →
    ∃ s1 m', M.star prog gd s0 s1 ∧ repr_state acc_pc fw m' σ1 s1 ∧ repr_gd m' (st_heap σ1) ∧
      (∀ l, is_Some (m' !! l) → lreach gd s1 l) ∧
      fgn_live fw gd (st_heap σ1) s1 ∧ Forall (fgn_inert fw (st_heap σ1)) gd.
  Proof.
    move=> Hr Hgd Hsafe Hacc Hl Hg Hrtc.
    case: (fgn_star_aux _ _ _ _ Hr Hgd Hsafe Hacc Hl Hg Hrtc) => s1 [m1 [Hs [Hr1 [Hgd1 [Hl1 Hg1]]]]].
    case: (restrict_state _ _ _ Hr1 Hgd1) => Hr' [Hgd' Hm'].
    by exists s1, (filter (λ kv, kv.1 ∈ live_set s1) m1).
  Qed.
End run.
