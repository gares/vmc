(** * MAKESWITCHBLOCK: the collections of its allocations (c/src/vm_ext.c)

    The C handler of MAKESWITCHBLOCK (rocq_interp.c:1264-1320, default
    case) allocates up to six blocks, the first (the saved stack) with
    [Rocq_alloc_small] or [caml_alloc_shr], each of which may run a
    collection (the trusted specifications of c/src/vm_state.h). The L3
    handler [hy_makeswitchblock] (Model.v) allocates them atomically, after
    one collection ([gc_step_full]). [makeswitch_step] shows that the C
    sequence is such a run: at each allocation, the roots of the original
    state ([accu], [env], the stack, [rocq_global_data]) are kept, directly
    (pushed on the VM stack, or in a register) or through a new block that
    is itself kept; so the collections amount to one collection of the
    original heap before the handler, and every new block survives the
    later collections unchanged. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice.
Local Open Scope Z_scope.

(** The stack-saving part (rocq_interp.c:1279-1295), from the heap [h]
    before it to the heap [H1] after it, with roots [ws] at the
    allocation: [Atom(0)] for no saved word, otherwise a fresh block after a
    collection. *)
Definition save_res (ws : list word) (h : gmap blk block) (saved : list word) (sv : word)
    (H1 : gmap blk block) : Prop :=
  (sv = WAtom 0 ∧ H1 = h) ∨
  (∃ bs h1, sv = WPtr bs ∧ collect ws h h1 ∧ h1 !! bs = None ∧
            H1 = <[bs := Block Default_tag saved]> h1).

(** ** Auxiliary lemmas *)

(** The roots of a collection, word by word. *)
Definition wIn (R : gset blk) (w : word) : Prop := ∀ b, word_blk w = Some b → b ∈ R.

Lemma roots_in_cons R w ws : roots_in R (w :: ws) ↔ wIn R w ∧ roots_in R ws.
Proof.
  split.
  - move=> H; split=> [b Ew|w' b Hw' Hb]; [apply: (H w) => //; exact: list_elem_of_here|].
    apply: (H w') => //. exact: list_elem_of_further.
  - move=> [Hw Hws] w' b /elem_of_cons [->|Hb] Eb; [exact: Hw | exact: Hws].
Qed.

Lemma roots_in_app R ws1 ws2 : roots_in R (ws1 ++ ws2) ↔ roots_in R ws1 ∧ roots_in R ws2.
Proof.
  split.
  - move=> H; split=> w b Hw Hb; apply: (H w) => //; apply elem_of_app; by [left|right].
  - move=> [H1 H2] w b /elem_of_app [Hw|Hw] Hb; [exact: H1 Hw Hb | exact: H2 Hw Hb].
Qed.

Lemma roots_in_inter R1 R2 ws : roots_in R1 ws → roots_in R2 ws → roots_in (R1 ∩ R2) ws.
Proof. move=> H1 H2 w b Hw Hb. apply elem_of_intersection. split; [exact: H1 Hw Hb | exact: H2 Hw Hb]. Qed.

Lemma roots_in_main R a e stk g :
  wIn R a → wIn R e → roots_in R stk → wIn R (ir_gdata g) → wIn R (ir_atoms g) →
  roots_in R (a :: e :: stk ++ ir_list g).
Proof.
  move=> Ha He Hk Hg Ht. rw /ir_list !roots_in_cons roots_in_app !roots_in_cons.
  do !split=> //. by move=> w b /elem_of_nil.
Qed.

(** Closure of a kept set, for one field. *)
Lemma closed_field H R b bl w :
  heap_closed H R → b ∈ R → H !! b = Some bl → w ∈ bl.(blk_fields) → wIn R w.
Proof. move=> Hc Hb Hl Hw b' Ew. exact: Hc b bl w b' Hb Hl Hw Ew. Qed.

(** A kept block is unchanged. *)
Lemma kept (R : gset blk) (H : gmap blk block) b :
  b ∈ R → filter (λ kv, kv.1 ∈ R) H !! b = H !! b.
Proof.
  move=> Hb. case E: (H !! b) => [bl|].
  - exact: map_lookup_filter_Some_2.
  - apply map_lookup_filter_None_2. by left.
Qed.

Lemma word_tag_kept (R : gset blk) (h : gmap blk block) w :
  wIn R w → word_tag (filter (λ kv, kv.1 ∈ R) h) w = word_tag h w.
Proof. case: w => //= b Hb. by rw kept //; apply: Hb. Qed.

(** A sequence of insertions, the last inserted first. *)
Definition ins (L : list (blk * block)) (m : gmap blk block) : gmap blk block :=
  foldr (λ p m, <[p.1 := p.2]> m) m L.

Lemma ins_nil m : ins [] m = m.
Proof. done. Qed.

Lemma ins_cons n bl L m : ins ((n, bl) :: L) m = <[n := bl]> (ins L m).
Proof. done. Qed.

Lemma ins_lookup_notin L m k : k ∉ L.*1 → ins L m !! k = m !! k.
Proof.
  elim: L => [|[n bl] L IH] //= /not_elem_of_cons [Hne Hk].
  have Hnk : n ≠ k by move=> E; apply: Hne.
  rw lookup_insert_ne //. exact: IH.
Qed.

Lemma ins_lookup_None L m k : ins L m !! k = None → m !! k = None ∧ k ∉ L.*1.
Proof.
  elim: L => [|[n bl] L IH] /=.
  - move=> ->. split=> //. exact: not_elem_of_nil.
  - move=> /lookup_insert_None [/IH [Hm Hk] Hne]. split=> //.
    apply not_elem_of_cons; split; [by move=> E; apply: Hne|done].
Qed.

Lemma ins_filter (R : gset blk) L m :
  Forall (λ b, b ∈ R) L.*1 →
  filter (λ kv, kv.1 ∈ R) (ins L m) = ins L (filter (λ kv, kv.1 ∈ R) m).
Proof.
  elim: L => [|[n bl] L IH] //= /Forall_cons [Hn HL].
  rw map_filter_insert_True //. by rw IH.
Qed.

Lemma filter_inter (S R : gset blk) (H : gmap blk block) :
  filter (λ kv, kv.1 ∈ R) (filter (λ kv, kv.1 ∈ S) H) = filter (λ kv, kv.1 ∈ S ∩ R) H.
Proof.
  rw map_filter_filter. apply map_filter_ext=> i x _ /=. rw elem_of_intersection. tauto.
Qed.

Lemma filter_inter_None (S R : gset blk) (H : gmap blk block) k :
  filter (λ kv, kv.1 ∈ S) H !! k = None → filter (λ kv, kv.1 ∈ S ∩ R) H !! k = None.
Proof.
  move=> /map_lookup_filter_None [Hk|Hk]; apply map_lookup_filter_None; [by left|right].
  move=> x Hx /= /elem_of_intersection [HS _]. exact: Hk x Hx HS.
Qed.

(** The heap [hk] after a run of collections and allocations from [H]:
    one collection of [H] (kept set [S]), then the allocations [L], at
    names fresh in the collected heap and pairwise distinct. *)
Definition Inv (H : gmap blk block) (S : gset blk) (L : list (blk * block))
    (hk : gmap blk block) : Prop :=
  hk = ins L (filter (λ kv, kv.1 ∈ S) H) ∧ heap_closed H S ∧
  Forall (λ n, filter (λ kv, kv.1 ∈ S) H !! n = None) L.*1 ∧ NoDup L.*1.

Lemma Inv_start H R h' :
  heap_closed H R → h' = filter (λ kv, kv.1 ∈ R) H → Inv H R [] h'.
Proof. move=> Hc ->. do !split=> //; constructor. Qed.

Lemma Inv_step H S L hk n bl R h' :
  Inv H S L hk → hk !! n = None →
  heap_closed (<[n:=bl]> hk) R → h' = filter (λ kv, kv.1 ∈ R) (<[n:=bl]> hk) →
  n ∈ R → Forall (λ b, b ∈ R) L.*1 →
  Inv H (S ∩ R) ((n, bl) :: L) h'.
Proof.
  move=> [Ehk [HcS [Hfr Hnd]]] Hn HcR -> HnR HLR.
  have [Hn0 HnL] : filter (λ kv, kv.1 ∈ S) H !! n = None ∧ n ∉ L.*1.
  { apply: ins_lookup_None. by rw -Ehk. }
  split; [|split; [|split]].
  - rw Ehk -ins_cons ins_filter; first by constructor.
    by rw filter_inter.
  - move=> b bl' w b' /elem_of_intersection [HbS HbR] Hb Hw Hb'.
    apply elem_of_intersection. split; first exact: HcS b bl' w b' HbS Hb Hw Hb'.
    apply: (HcR b bl' w b' HbR) Hb'; last exact: Hw.
    have Hf : filter (λ kv, kv.1 ∈ S) H !! b = Some bl' by exact: map_lookup_filter_Some_2.
    have HbL : b ∉ L.*1.
    { move=> HbL. move: (proj1 (Forall_forall _ _) Hfr b HbL). by rw Hf. }
    have Hhk : hk !! b = Some bl' by rw Ehk ins_lookup_notin.
    rw lookup_insert_ne //. move=> E. subst n. by rw Hhk in Hn.
  - rw /= Forall_cons. split; first exact: filter_inter_None.
    apply: (Forall_impl _ _ _ Hfr) => k. exact: filter_inter_None.
  - by constructor.
Qed.

Lemma Inv_collect H S L hk ws :
  Inv H S L hk → roots_in S ws → collect ws H (filter (λ kv, kv.1 ∈ S) H).
Proof. move=> [_ [Hc _]] Hr. by exists S. Qed.

Lemma nodup_final (x1 x2 x3 x4 x5 : blk) :
  NoDup [x1; x2; x3; x4] → x5 ∉ [x1; x2; x3; x4] → NoDup [x4; x3; x2; x1; x5].
Proof.
  rw !NoDup_cons !not_elem_of_cons => - [[H12 [H13 [H14 _]]] [[H23 [H24 _]] [[H34 _] _]]]
    [H51 [H52 [H53 [H54 _]]]].
  do !split; try apply not_elem_of_nil; try constructor; congruence.
Qed.

Lemma nodup_final5 (x1 x2 x3 x4 y x5 : blk) :
  NoDup [x1; x2; x3; x4; y] → x5 ∉ [x1; x2; x3; x4; y] →
  NoDup [x4; x3; x2; x1; x5] ∧ y ∉ [x4; x3; x2; x1; x5].
Proof.
  move=> H1 H2. rw !NoDup_cons !not_elem_of_cons in H1 H2 |- *.
  intuition (try congruence; try apply: not_elem_of_nil; try constructor).
Qed.

Lemma Fcons {X} (P : X → Prop) x l : P x → Forall P l → Forall P (x :: l).
Proof. by constructor. Qed.

Lemma fresh_ins (m : gmap blk block) y bl l :
  Forall (λ b, m !! b = None) l → y ∉ l → Forall (λ b, <[y:=bl]> m !! b = None) l.
Proof.
  move=> /Forall_forall H Hy. apply Forall_forall => b Hb.
  apply lookup_insert_None. split; first exact: H.
  move=> E. subst y. contradiction.
Qed.

Lemma transfer (S : gset blk) h bm tm fm atom :
  heap_closed h S → bm ∈ S → h !! bm = Some (Block tm fm) → fm !! 2%nat = Some atom →
  filter (λ kv, kv.1 ∈ S) h !! bm = Some (Block tm fm) ∧
  word_tag (filter (λ kv, kv.1 ∈ S) h) atom = word_tag h atom.
Proof.
  move=> Hc Hb Hl Ha. split; first by rw kept.
  apply: word_tag_kept. apply: (closed_field _ _ _ _ _ Hc Hb Hl).
  exact: list_elem_of_lookup_2 Ha.
Qed.

Ltac elem := repeat (apply list_elem_of_here || apply list_elem_of_further).

(** The C sequence of MAKESWITCHBLOCK, from the state [St pc stk a e x h]
    (after the opcode fetch) to the final heap: [atom] is [Field(accu, 2)],
    [an] the annotation [Field(rocq_global_data, annot)], [g] is
    [rocq_global_data], [tl], [sl] the code labels [typlbl], [swlbl], [acc]
    the code [accumulate]. The roots at each allocation are the registers
    [accu], [env], the stack (with the words pushed so far) and [g]. *)
Lemma makeswitch_step prog acc g pc stk a e x h tofs sofs annot sz bm tm fm atom t bg gbl an
    saved sv H1 h2 h3 h4 h5 h6 bt bw bz bat bc :
  operand prog pc = Some tofs → operand prog (pc + 1) = Some sofs →
  operand prog (pc + 2) = Some annot → operand prog (pc + 3) = Some sz →
  0 ≤ annot → 0 ≤ sz →
  a = WPtr bm → h !! bm = Some (Block tm fm) → fm !! 2%nat = Some atom →
  word_tag h atom = Some t → t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
  ir_gdata g = WPtr bg → h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat annot = Some an →
  (* the saved stack *)
  (sz = 0 → sv = WAtom 0 ∧ H1 = h) →
  (0 < sz → ∃ ba abl f1, an = WPtr ba ∧ h !! ba = Some abl ∧ abl.(blk_fields) !! 1%nat = Some f1 ∧
     (saved_ofs f1 + Z.to_nat sz ≤ length stk)%nat ∧ saved = take (Z.to_nat sz) (drop (saved_ofs f1) stk) ∧
     ∃ bs h1, sv = WPtr bs ∧ collect (atom :: e :: an :: a :: stk ++ ir_list g) h h1 ∧ h1 !! bs = None ∧
              H1 = <[bs := Block Default_tag saved]> h1) →
  (* the wrapper of typlbl *)
  collect (sv :: e :: sv :: an :: a :: stk ++ ir_list g) H1 h2 → h2 !! bt = None →
  (* the wrapper of swlbl *)
  collect (WPtr bt :: e :: WPtr bt :: sv :: an :: a :: stk ++ ir_list g)
    (<[bt := Block Abstract_tag [WCode (pc + tofs)]]> h2) h3 → h3 !! bw = None →
  (* the zipper *)
  collect (WPtr bw :: e :: WPtr bt :: sv :: an :: a :: stk ++ ir_list g)
    (<[bw := Block Abstract_tag [WCode (pc + 1 + sofs)]]> h3) h4 → h4 !! bz = None →
  (* the atom *)
  collect (WPtr bz :: e :: a :: stk ++ ir_list g)
    (<[bz := Block Default_tag [WPtr bt; WPtr bw; an; sv; e]]> h4) h5 → h5 !! bat = None →
  (* the accumulator *)
  collect (WPtr bat :: e :: stk ++ ir_list g)
    (<[bat := Block Atom_switch_tag [a; WPtr bz]]> h5) h6 → h6 !! bc = None →
  ∃ h0, rtc (gc_step_full g) (St pc stk a e x h) (St pc stk a e x h0) ∧
    handler_y prog acc g MAKESWITCHBLOCK (St pc stk a e x h0)
      (St (pc + 4) stk (WPtr bc) e x
         (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr bat]]> h6)).
Proof.
  move=> Hop0 Hop1 Hop2 Hop3 Hann Hsz Ea Hbm Hatom Htag Hnc Hnce Eg Hbg Han Hsz0 Hszp
    HC2 Hbt HC3 Hbw HC4 Hbz HC5 Hbat HC6 Hbc.
  case: HC2 => R2 [HR2 [Hc2 E2]].
  case: HC3 => R3 [HR3 [Hc3 E3]].
  case: HC4 => R4 [HR4 [Hc4 E4]].
  case: HC5 => R5 [HR5 [Hc5 E5]].
  case: HC6 => R6 [HR6 [Hc6 E6]].
  rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR2.
  rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR3.
  rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR4.
  rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR5.
  rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR6.
  case: HR2 => Ws2 [We2 [_ [_ [Wa2 [Wk2 [Wg2 [Wt2 _]]]]]]].
  case: HR3 => Wbt3 [We3 [_ [Ws3 [_ [Wa3 [Wk3 [Wg3 [Wt3 _]]]]]]]].
  case: HR4 => Wbw4 [We4 [Wbt4 [Ws4 [_ [Wa4 [Wk4 [Wg4 [Wt4 _]]]]]]]].
  case: HR5 => Wbz5 [We5 [Wa5 [Wk5 [Wg5 [Wt5 _]]]]].
  case: HR6 => Wbat6 [We6 [Wk6 [Wg6 [Wt6 _]]]].
  (* the new blocks are kept by the later collections *)
  have bt3 : bt ∈ R3 := Wbt3 bt eq_refl.
  have bw4 : bw ∈ R4 := Wbw4 bw eq_refl.
  have bz5 : bz ∈ R5 := Wbz5 bz eq_refl.
  have bat6 : bat ∈ R6 := Wbat6 bat eq_refl.
  have Hz5 : <[bz := Block Default_tag [WPtr bt; WPtr bw; an; sv; e]]> h4 !! bz =
             Some (Block Default_tag [WPtr bt; WPtr bw; an; sv; e]) by rw lookup_insert_eq.
  have Wbt5 : wIn R5 (WPtr bt) := closed_field _ _ _ _ (WPtr bt) Hc5 bz5 Hz5 ltac:(elem).
  have Wbw5 : wIn R5 (WPtr bw) := closed_field _ _ _ _ (WPtr bw) Hc5 bz5 Hz5 ltac:(elem).
  have Ws5 : wIn R5 sv := closed_field _ _ _ _ sv Hc5 bz5 Hz5 ltac:(elem).
  have Hat6 : <[bat := Block Atom_switch_tag [a; WPtr bz]]> h5 !! bat =
              Some (Block Atom_switch_tag [a; WPtr bz]) by rw lookup_insert_eq.
  have Wbz6 : wIn R6 (WPtr bz) := closed_field _ _ _ _ (WPtr bz) Hc6 bat6 Hat6 ltac:(elem).
  have Wa6 : wIn R6 a := closed_field _ _ _ _ a Hc6 bat6 Hat6 ltac:(elem).
  have bz6 : bz ∈ R6 := Wbz6 bz eq_refl.
  have Hz5' : h5 !! bz = Some (Block Default_tag [WPtr bt; WPtr bw; an; sv; e]).
  { by rw E5 kept. }
  have Hz6 : <[bat := Block Atom_switch_tag [a; WPtr bz]]> h5 !! bz =
             Some (Block Default_tag [WPtr bt; WPtr bw; an; sv; e]).
  { rw lookup_insert_ne //. move=> E. by rw E Hz5' in Hbat. }
  have Wbt6 : wIn R6 (WPtr bt) := closed_field _ _ _ _ (WPtr bt) Hc6 bz6 Hz6 ltac:(elem).
  have Wbw6 : wIn R6 (WPtr bw) := closed_field _ _ _ _ (WPtr bw) Hc6 bz6 Hz6 ltac:(elem).
  have Ws6 : wIn R6 sv := closed_field _ _ _ _ sv Hc6 bz6 Hz6 ltac:(elem).
  (* collections 3 to 6 *)
  have key : ∀ S2 L0, Inv h S2 L0 h2 → Forall (λ b, sv = WPtr b) L0.*1 →
    Inv h (S2 ∩ R3 ∩ R4 ∩ R5 ∩ R6)
      ((bat, Block Atom_switch_tag [a; WPtr bz]) ::
       (bz, Block Default_tag [WPtr bt; WPtr bw; an; sv; e]) ::
       (bw, Block Abstract_tag [WCode (pc + 1 + sofs)]) ::
       (bt, Block Abstract_tag [WCode (pc + tofs)]) :: L0) h6.
  { move=> S2 L0 I2 HL0.
    have F : ∀ R, wIn R sv → Forall (λ b, b ∈ R) L0.*1.
    { move=> R HR. apply: (Forall_impl _ _ _ HL0) => b Hb. apply: HR. by rw Hb. }
    have I3 := Inv_step _ _ _ _ _ _ _ _ I2 Hbt Hc3 E3 bt3 (F _ Ws3).
    have I4 := Inv_step _ _ _ _ _ _ _ _ I3 Hbw Hc4 E4 bw4
      (Fcons (λ b, b ∈ R4) _ _ (Wbt4 _ eq_refl) (F _ Ws4)).
    have I5 := Inv_step _ _ _ _ _ _ _ _ I4 Hbz Hc5 E5 bz5
      (Fcons (λ b, b ∈ R5) _ _ (Wbw5 _ eq_refl) (Fcons (λ b, b ∈ R5) _ _ (Wbt5 _ eq_refl) (F _ Ws5))).
    exact: (Inv_step _ _ _ _ _ _ _ _ I5 Hbat Hc6 E6 bat6
      (Fcons (λ b, b ∈ R6) _ _ bz6 (Fcons (λ b, b ∈ R6) _ _ (Wbw6 _ eq_refl)
        (Fcons (λ b, b ∈ R6) _ _ (Wbt6 _ eq_refl) (F _ Ws6))))). }
  have [Hz|Hz] : sz = 0 ∨ 0 < sz by lia.
  - (* no saved stack *)
    case: (Hsz0 Hz) => Esv EH1. subst sz sv H1.
    have I6 := key R2 [] (Inv_start _ _ _ Hc2 E2) (List.Forall_nil _).
    set RR := ((R2 ∩ R3 ∩ R4 ∩ R5 ∩ R6) : gset blk).
    have HrS : roots_in RR (a :: e :: stk ++ ir_list g).
    { rw /RR. repeat apply roots_in_inter; by apply roots_in_main. }
    have Hcol := Inv_collect _ _ _ _ _ I6 HrS.
    case: I6 => [E6' [HclS [Hfr Hnd]]].
    exists (filter (λ kv, kv.1 ∈ RR) h). split.
    { apply rtc_once. split; [exact: Hcol | done]. }
    have bmS : bm ∈ RR by apply: (HrS (WPtr bm)); [rw -Ea; elem|done].
    have bgS : bg ∈ RR.
    { apply: (HrS (WPtr bg)); [|done].
      rw -Eg /ir_list; do 2 apply list_elem_of_further; apply elem_of_app; right; elem. }
    have [Hbm0 Hat0] := transfer _ _ _ _ _ _ HclS bmS Hbm Hatom.
    have Htag0 : word_tag (filter (λ kv, kv.1 ∈ RR) h) atom = Some t by rw Hat0.
    have Hbg0 : filter (λ kv, kv.1 ∈ RR) h !! bg = Some gbl by rw kept.
    have Hfr' : Forall (λ n, filter (λ kv, kv.1 ∈ RR) h !! n = None) [bat; bz; bw; bt] := Hfr.
    have Hnd' : NoDup [bat; bz; bw; bt] := Hnd.
    have Hbc' := Hbc. rw E6' in Hbc'.
    case: (ins_lookup_None _ _ _ Hbc') => fc nc0.
    have nc : bc ∉ [bat; bz; bw; bt] := nc0.
    rw E6' !ins_cons ins_nil.
    apply: hy_makeswitchblock; try eassumption.
    + exact: ss_atom.
    + exact: nodup_final.
    + move: Hfr'. rw !Forall_cons. tauto.
  - (* the saved stack *)
    case: (Hszp Hz) => ba [abl [f1 [Ean [Hba [Hf1 [Hlen [Esaved [bs [h1 [Esv [HC1 [Hbs EH1]]]]]]]]]]]].
    case: HC1 => R1 [HR1 [Hc1 E1]].
    rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR1.
    case: HR1 => _ [We1 [_ [Wa1 [Wk1 [Wg1 [Wt1 _]]]]]].
    subst H1 saved.
    have bs2 : bs ∈ R2 := Ws2 bs ltac:(by rw Esv).
    have I2 := Inv_step _ _ _ _ _ _ _ _ (Inv_start _ _ _ Hc1 E1) Hbs Hc2 E2 bs2 (List.Forall_nil _).
    have I6 := key _ _ I2 (Fcons (λ b, sv = WPtr b) _ _ Esv (List.Forall_nil _)).
    set RR := ((R1 ∩ R2 ∩ R3 ∩ R4 ∩ R5 ∩ R6) : gset blk).
    have HrS : roots_in RR (a :: e :: stk ++ ir_list g).
    { rw /RR. repeat apply roots_in_inter; by apply roots_in_main. }
    have Hcol := Inv_collect _ _ _ _ _ I6 HrS.
    case: I6 => [E6' [HclS [Hfr Hnd]]].
    exists (filter (λ kv, kv.1 ∈ RR) h). split.
    { apply rtc_once. split; [exact: Hcol | done]. }
    have bmS : bm ∈ RR by apply: (HrS (WPtr bm)); [rw -Ea; elem|done].
    have bgS : bg ∈ RR.
    { apply: (HrS (WPtr bg)); [|done].
      rw -Eg /ir_list; do 2 apply list_elem_of_further; apply elem_of_app; right; elem. }
    have [Hbm0 Hat0] := transfer _ _ _ _ _ _ HclS bmS Hbm Hatom.
    have Htag0 : word_tag (filter (λ kv, kv.1 ∈ RR) h) atom = Some t by rw Hat0.
    have Hbg0 : filter (λ kv, kv.1 ∈ RR) h !! bg = Some gbl by rw kept.
    have baS : ba ∈ RR.
    { exact: (closed_field _ _ _ _ an HclS bgS Hbg (list_elem_of_lookup_2 _ _ _ Han) ba ltac:(by rw Ean)). }
    have Hba0 : filter (λ kv, kv.1 ∈ RR) h !! ba = Some abl by rw kept.
    have Hfr' : Forall (λ n, filter (λ kv, kv.1 ∈ RR) h !! n = None) [bat; bz; bw; bt; bs] := Hfr.
    have Hnd' : NoDup [bat; bz; bw; bt; bs] := Hnd.
    have Hbc' := Hbc. rw E6' in Hbc'.
    case: (ins_lookup_None _ _ _ Hbc') => fc nc0.
    have nc : bc ∉ [bat; bz; bw; bt; bs] := nc0.
    have [Hnd5 Hbs5] := nodup_final5 _ _ _ _ _ _ Hnd' nc.
    move: Hfr'. rw !Forall_cons => - [f1' [f2' [f3' [f4' [f5' _]]]]].
    rw E6' !ins_cons ins_nil. subst sv.
    apply: hy_makeswitchblock; try eassumption.
    + apply: ss_block => //. lia.
    + apply: fresh_ins => //. rw !Forall_cons. by do !split.
Qed.

(** The C sequence of PROJ on an accumulator (rocq_interp.c:1154-1196,
    default case), from the state [St pc stk a e x h] (after the opcode
    fetch): [a] is pushed and [accu] is its atom [Field(a, 2)] at the first
    allocation (the atom [ATOM_PROJ_TAG | Val_int(n) | a], [a] popped into
    it); the second allocation (the accumulator) has the new atom in
    [accu]. The two collections amount to one collection before the
    handler, as for MAKESWITCHBLOCK. *)
Lemma proj_step prog acc g pc stk a e x h n bm fm atom t h1 h2 ba bc :
  operand prog pc = Some n → 0 ≤ n →
  a = WPtr bm → h !! bm = Some (Block Closure_tag fm) → fm !! 2%nat = Some atom →
  word_tag h atom = Some t → t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
  (* the atom *)
  collect (atom :: e :: a :: stk ++ ir_list g) h h1 → h1 !! ba = None →
  (* the accumulator *)
  collect (WPtr ba :: e :: stk ++ ir_list g) (<[ba := Block Atom_proj_tag [WInt n; a]]> h1) h2 →
  h2 !! bc = None →
  ∃ h0, rtc (gc_step_full g) (St pc stk a e x h) (St pc stk a e x h0) ∧
    handler_y prog acc g PROJ (St pc stk a e x h0)
      (St (pc + 1) stk (WPtr bc) e x
         (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]> h2)).
Proof.
  move=> Hop Hn Ea Hbm Hatom Htag Hnc Hnce HC1 Hba HC2 Hbc.
  case: HC1 => R1 [HR1 [Hc1 E1]].
  case: HC2 => R2 [HR2 [Hc2 E2]].
  rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR1.
  rw /ir_list !roots_in_cons roots_in_app !roots_in_cons in HR2.
  case: HR1 => _ [We1 [Wa1 [Wk1 [Wg1 [Wt1 _]]]]].
  case: HR2 => Wba2 [We2 [Wk2 [Wg2 [Wt2 _]]]].
  have ba2 : ba ∈ R2 := Wba2 ba eq_refl.
  have Hat2 : <[ba := Block Atom_proj_tag [WInt n; a]]> h1 !! ba =
              Some (Block Atom_proj_tag [WInt n; a]) by rw lookup_insert_eq.
  have Wa2 : wIn R2 a := closed_field _ _ _ _ a Hc2 ba2 Hat2 ltac:(elem).
  have I2 := Inv_step _ _ _ _ _ _ _ _ (Inv_start _ _ _ Hc1 E1) Hba Hc2 E2 ba2 (List.Forall_nil _).
  set RR := ((R1 ∩ R2) : gset blk).
  have HrS : roots_in RR (a :: e :: stk ++ ir_list g).
  { rw /RR. apply roots_in_inter; by apply roots_in_main. }
  have Hcol := Inv_collect _ _ _ _ _ I2 HrS.
  case: I2 => [E2' [HclS [Hfr _]]].
  exists (filter (λ kv, kv.1 ∈ RR) h). split.
  { apply rtc_once. split; [exact: Hcol | done]. }
  have bmS : bm ∈ RR by apply: (HrS (WPtr bm)); [rw -Ea; elem|done].
  have [Hbm0 Hat0] := transfer _ _ _ _ _ _ HclS bmS Hbm Hatom.
  have Htag0 : word_tag (filter (λ kv, kv.1 ∈ RR) h) atom = Some t by rw Hat0.
  have Hfr' : Forall (λ n, filter (λ kv, kv.1 ∈ RR) h !! n = None) [ba] := Hfr.
  have Hbc' := Hbc. rw E2' in Hbc'.
  case: (ins_lookup_None _ _ _ Hbc') => fc nc0.
  have nc : bc ∉ [ba] := nc0.
  move: Hfr'. rw Forall_cons => - [fa _].
  rw E2' ins_cons ins_nil.
  apply: hy_proj_accu; try eassumption.
  move=> E. subst bc. apply: nc. elem.
Qed.
