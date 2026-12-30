(** * Instruction starts and good entries of a code with literals

    The specification of [ProgCheck.code_bounds]: the instruction starts
    [lit_bounds c] of the sequential decoding form a chain, each followed by
    the end of its instruction ([bound_next]), and two of them that end at
    the same position are equal ([bound_next_inj]). [linv c s]: the [pc] of
    the L2 state [s] is such a start (or past the end of the code), and every
    code pointer of its values is good ([ProgCheck.lit_good]). It holds along
    the runs ([linv_init], [linv_step]), and a step either falls through to
    the end of the instruction or jumps to a good position. [lit_vals_star]:
    from a state whose code pointers are good, those of the values stay
    good along a run. *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import base gmap.
From VMC.Machine Require Import Opcodes Values PrimArray Machine Capacity StackCheck CodeBound.
From VMC.Util Require Import ListsStd.
From VMC.Refine Require Import ProgCheck.
Import ListNotations.
Local Open Scope Z_scope.

Definition nxt (i : instr) (p' : Z) : Z :=
  match i with Iswitch nc nb => p' + nc + nb | Imakeaccu _ => p' + 1 | _ => p' end.

(** The instructions after which the next instruction starts at the end
    [p'] that [decode] returns. *)
Definition falls (i : instr) : bool :=
  match i with Iswitch _ _ | Imakeaccu _ => false | _ => true end.

Lemma nxt_nsw i p' : falls i → nxt i p' = p'.
Proof. by case: i. Qed.

(** [code_bounds c fuel q]: a strictly increasing chain from [q], each start
    followed by the end of its instruction. *)
Lemma code_bounds_spec (c : code) fuel : ∀ q bs, code_bounds c fuel q = Some bs →
  (q < Z.of_nat (length c) → In q bs) ∧
  (∀ x, In x bs → q ≤ x ∧ ∃ i p', decode c (Cpos x) = Some (i, p') ∧ x < nxt i p' ∧
     (In (nxt i p') bs ∨ Z.of_nat (length c) ≤ nxt i p')) ∧
  (∀ x z i p', In x bs → In z bs → x < z → decode c (Cpos x) = Some (i, p') → nxt i p' ≤ z).
Proof.
elim: fuel => [|f IH] q bs; cbn [code_bounds]; case: Z.leb_spec => Hq //;
  [by case=> <-; split=> //; lia|by case=> <-; split=> //; lia|].
case Hd: decode => [[i p']|] //. rw -/(nxt i p'). case: Z.ltb_spec => Hlt //.
case E: code_bounds => [bs'|] // [<-].
have [H1 [H2 H3]] := IH _ _ E.
have Hn : In (nxt i p') bs' ∨ Z.of_nat (length c) ≤ nxt i p'.
{ case: (Z.lt_ge_cases (nxt i p') (Z.of_nat (length c))) => H; [left; exact: H1|by right]. }
split; first by left.
split.
- move=> x [<-|Hx].
  + split; first lia. exists i, p'. do 2 (split=> //). by case: Hn => H; [left; right|right].
  + have [Hx1 [i' [p'' [Hd' [Hl Hn']]]]] := H2 _ Hx.
    split; first lia. exists i', p''. do 2 (split=> //). by case: Hn' => H; [left; right|right].
- move=> x z i' p'' [<-|Hx] [<-|Hz] Hxz Hd'; try lia.
  + move: Hd'. rw Hd => -[<- <-]. exact: proj1 (H2 _ Hz).
  + have := proj1 (H2 _ Hx). lia.
  + exact: H3 Hx Hz Hxz Hd'.
Qed.

Lemma lit_bounds_in (c : code) x :
  x ∈ lit_bounds c ↔ ∃ bs, code_bounds c (length c) 0 = Some bs ∧ In x bs.
Proof.
rw /lit_bounds elem_of_list_to_set list_elem_of_In.
case: code_bounds => [bs|] /=; split; [by exists bs| by move=> [? [[<-] ?]]| done| by move=> [? []]].
Qed.

Lemma lit_good_in (c : code) q : lit_good c (lit_bounds c) q = true → q ∈ lit_bounds c.
Proof. by rw /lit_good => /andP [/bool_decide_eq_true]. Qed.

Lemma code_targets_spec (c : code) fuel : ∀ q ts bs,
  code_targets c fuel q = Some ts → code_bounds c fuel q = Some bs →
  ∀ x i p' t, In x bs → decode c (Cpos x) = Some (i, p') → In t (instr_targets c i p') → In t ts.
Proof.
elim: fuel => [|f IH] q ts bs; cbn [code_targets code_bounds]; case: Z.leb_spec => Hq //;
  [by move=> _ [<-]|by move=> _ [<-]|].
case Hd: decode => [[i p']|] //. case: Z.ltb_spec => Hlt //.
case E: code_targets => [ts'|] // [<-]. case E': code_bounds => [bs'|] // [<-].
move=> x i' p'' t [<-|Hx] Hd' Ht; apply/in_or_app.
- move: Hd'. rw Hd => -[? ?]; subst. by left.
- right. exact: IH E E' _ _ _ _ Hx Hd' Ht.
Qed.

Lemma lit_entries (c : code) gd : lit_check c gd = true → clit c ≠ [] → lit_entries_ok c gd = true.
Proof. rw /lit_check => /andP [_]. by case: (clit c). Qed.

Lemma lit_targets_good (c : code) gd q i p' t :
  lit_check c gd = true → clit c ≠ [] → q ∈ lit_bounds c → decode c (Cpos q) = Some (i, p') →
  In t (instr_targets c i p') → lit_good c (lit_bounds c) t = true.
Proof.
move=> Hl Hn /lit_bounds_in [bs [E Hq]] Hd Ht. move: (lit_entries _ _ Hl Hn).
rw /lit_entries_ok => /andP [/andP [/andP [_]]]. case Et: code_targets => [ts|] // /forallb_forall H _ _.
apply: H. exact: code_targets_spec Et E _ _ _ _ Hq Hd Ht.
Qed.

Lemma lit_gd_good (c : code) gd :
  lit_check c gd = true → clit c ≠ [] → forallb (vb (lit_good c (lit_bounds c))) gd = true.
Proof. by move=> Hl Hn; move: (lit_entries _ _ Hl Hn); rw /lit_entries_ok => /andP [/andP [_ ->]]. Qed.

Lemma vb_sub (B B' : Z → bool) v : (∀ q, B q = true → B' q = true) → vb B v = true → vb B' v = true.
Proof.
move=> HB.
have Hcp cp : cp_ok B cp = true → cp_ok B' cp = true by case: cp => //= ?; exact: HB.
have Hcps cps : forallb (cp_ok B) cps = true → forallb (cp_ok B') cps = true.
{ by elim: cps => //= ? ? IH /andP [/Hcp -> /IH]. }
have Hl fs : list_all value (λ v, vb B v = true → vb B' v = true) fs →
    forallb (vb B) fs = true → forallb (vb B') fs = true.
{ by elim=> {fs} [|w Hw fs _ IH] //= /andP [/Hw -> /IH ->]. }
elim/value_ind: v => //=;
  first [ exact: Hcp | exact: Hcps
        | move=> ? ? IH; exact: Hl IH
        | move=> ? ? ? IH /andP [/Hcp -> H]; exact: Hl IH H
        | move=> ? ? IH ? /andP [/Hcps -> H]; exact: Hl IH H
        | move=> ? IH ? IHd /andP [H1 H2]; by rw (Hl _ IH H1) (IHd H2) ].
Qed.

Lemma binv_sub (B B' : Z → bool) s : (∀ q, B q = true → B' q = true) → binv B s → binv B' s.
Proof.
move=> HB [Hpc Ha He Hs Hst].
have Hv := vb_sub _ _ _ HB.
constructor.
- by case: (st_pc s) Hpc => //= ?; exact: HB.
- exact: Hv.
- exact: Hv.
- by elim: (st_sp s) Hs => //= -[v|[?|]|?] sp IH /andP [/= H1 /IH ->]; rw ?andbT //=; [exact: Hv|exact: HB].
- by elim: (st_store s) Hst => //= cl σ IH /andP [/andP [H1 H2] /IH ->]; rw /cb (Hv _ H1) /=;
    elim: (cell_args cl) H2 => //= w ws IHw /andP [/Hv -> /IHw].
Qed.

(** The return addresses that APPLY1..APPLY4 save and the closure that
    GRABREC builds on an accumulator: the end [p] of the instruction. *)
Definition ret_target (i : instr) (p : Z) : list Z :=
  match i with Iapply_short _ | Igrabrec _ => [p] | _ => [] end.

Section post.
Context (B : Z → bool) (c : code) (gd : list value).
Hypothesis Hgd : forallb (vb B) gd = true.

(** The values of [s] are in [B], its [pc] is in [B] or satisfies [F]. *)
Record post (F : Z → Prop) (s : state) : Prop := {
  po_pc : ∀ q, st_pc s = Cpos q → B q = true ∨ F q;
  po_accu : vb B (st_accu s) = true;
  po_env : vb B (st_env s) = true;
  po_stack : forallb (ib B) (st_sp s) = true;
  po_store : forallb (cb B) (st_store s) = true }.

Lemma binv_post F s : binv B s → post F s.
Proof.
case=> Hpc Ha He Hs Hst. constructor=> // q Eq. left. by move: Hpc; rw Eq.
Qed.

Lemma pc_ok F cp : cp_ok B cp = true → ∀ q, cp = Cpos q → B q = true ∨ F q.
Proof. by move=> H q E; left; move: H; rw E. Qed.

Lemma pc_pos F q' : B q' = true → ∀ q, Cpos q' = Cpos q → B q = true ∨ F q.
Proof. by move=> H q [<-]; left. Qed.

Lemma gd_vb' n v : nth_error gd n = Some v → vb B v = true.
Proof. move=> E. exact: (proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E)). Qed.

Lemma force_binv ra sp accu env extra σ atom f cp args :
  binv B (mkState Caccumulate sp accu env extra σ) → B ra = true →
  sfield σ accu 2 = Some atom → field atom 0 = Some f → code_val f = Some cp →
  accu_args σ accu = Some args →
  binv B (mkState cp (SVal accu :: map SVal args ++ frame (Cpos ra) env extra ++ sp)
            accu f (length args) σ).
Proof.
move=> [/= _ Ha He Hs Hst] Hra E1 Ef Ec Eargs.
have Hf : vb B f := field_vb _ _ _ _ (sfield_vb _ _ _ _ _ Hst Ha E1) Ef.
constructor=> //=; first exact: code_val_vb Hf Ec.
by rw Ha ibs_vals (accu_args_vb _ _ _ _ Hst Ha Eargs) /= Hra He Hs.
Qed.

Lemma fall_post F s p : F p → st_pc s = Cpos p →
  binv B (mkState Caccumulate (st_sp s) (st_accu s) (st_env s) (st_extra s) (st_store s)) → post F s.
Proof. move=> HF Ep [_ Ha He Hs Hst]. constructor=> // q. rw Ep => -[<-]. by right. Qed.

Lemma cofix_post q p sp accu env extra σ nvars start typlbls lbls s' :
  binv B (mkState Caccumulate sp accu env extra σ) →
  forallb B typlbls = true → forallb B lbls = true →
  exec c gd (Iclosurecofix nvars start typlbls lbls) p (mkState (Cpos q) sp accu env extra σ)
    = Some (Continue s') →
  st_pc s' = Cpos p ∧
  binv B (mkState Caccumulate (st_sp s') (st_accu s') (st_env s') (st_extra s') (st_store s')).
Proof.
move=> [/= _ Ha He Hs Hst] Htl Hlbl. case: ifP => // _.
case E: pop_vals => [[fvs sp2]|] // [<-].
have [Esp _] := pop_vals_inv _ _ _ _ E.
have Hs1 : forallb (ib B) (if nvars is O then sp else SVal accu :: sp) by case: (nvars) => //=; rw Ha Hs.
move: Hs1. rw Esp ibs_vals => /andP [Hfvs Hs2].
split=> //. constructor=> //=. rw forallb_app Hst /=.
move: (seq _ _) => ls.
have Henv : forallb (vb B) (map Vref ls ++ fvs ++ [Vcodes (map Cpos typlbls)]).
{ rw !forallb_app Hfvs /= andbT cp_ok_pos Htl andbT. by elim: ls. }
elim: (lbls) Hlbl => //= l lbls' IH /andP [Hl /IH ->]. by rw /cb /= Hl Henv.
Qed.

Lemma setfield_post q p sp accu env extra σ n s' :
  binv B (mkState Caccumulate sp accu env extra σ) →
  exec c gd (Isetfield n) p (mkState (Cpos q) sp accu env extra σ) = Some (Continue s') →
  st_pc s' = Cpos p ∧
  binv B (mkState Caccumulate (st_sp s') (st_accu s') (st_env s') (st_extra s') (st_store s')).
Proof.
move=> [/= _ Ha He Hs Hst].
case: accu Ha => // l _. case: n => [|[|[|n]]] //. case: sp Hs => [|[a|ra|?] sp] //= /andP [Hva Hs].
case E: set_atom => [σ'|] // [<-]. split=> //. constructor=> //=. exact: set_atom_cb Hst Hva E.
Qed.

Local Ltac fall := let q := fresh in move=> q [<-]; right; by split.

(** A variant of [CodeBound.binv_step] where the [pc] need not be in [B]:
    the positions the instruction names are. *)
Lemma post_step q i p sp accu env extra σ s' :
  binv B (mkState Caccumulate sp accu env extra σ) →
  decode c (Cpos q) = Some (i, p) →
  forallb B (instr_targets c i p ++ ret_target i p) = true →
  exec c gd i p (mkState (Cpos q) sp accu env extra σ) = Some (Continue s') →
  post (λ q0, q0 = p ∧ falls i) s'.
Proof.
move=> Hinv Hd Ht Hex. case: (Hinv) => /= _ Ha He Hs Hst. clear Hinv.
case: i Hd Hex Ht => /=.
(* Iacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] _.
  constructor=> //=; first fall. exact: nth_val_vb Hs E.
(* Ipush *)
- move=> Hd [<-] _. constructor=> //=; first fall. by rw Ha Hs.
(* Ipushacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] _.
  have Hs' : forallb (ib B) (SVal accu :: sp) by rw /= Ha Hs.
  constructor=> //=; first fall. exact: nth_val_vb Hs' E.
(* Ipushaccmany *)
- move=> first [|size] Hd //.
  case E1: pushaccmany_fill => [sp'|] //. case E2: nth_val => [v|] // [<-] _.
  have Hs1 : forallb (ib B) (SVal accu :: sp) by rw /= Ha Hs.
  have HP : Forall (λ it, ib B it) (firstn (S first) (SVal accu :: sp)).
  { apply/List.Forall_forall => it Hin. apply: (proj1 (forallb_forall _ _) Hs1).
    rw -(firstn_skipn (S first) (SVal accu :: sp)). apply: in_or_app. by left. }
  case: (fill_inv _ _ _ _ _ E1 HP) => nw [Esp' [_ Hnw]]. subst sp'.
  have Hs' : forallb (ib B) (nw ++ SVal accu :: sp).
  { rw forallb_app Hs1 andbT. by apply/forallb_forall => it /(proj1 (List.Forall_forall _ _) Hnw). }
  constructor=> //=; first fall. exact: nth_val_vb Hs' E2.
(* Ipop *)
- move=> n Hd. case E: drop => [sp1|] // [<-] _.
  case: (drop_inv _ _ _ E) => -> _. constructor=> //=; first fall. exact: ibs_skipn.
(* Ienvacc *)
- move=> n Hd. case E: field => [v|] // [<-] _. constructor=> //=; first fall. exact: field_vb He E.
(* Ipushenvacc *)
- move=> n Hd. case E: field => [v|] // [<-] _.
  constructor=> //=; [fall|exact: field_vb He E|by rw Ha Hs].
(* Ipushenvaccmany *)
- move=> first [|size] Hd //.
  case E1: field => [v|] //. case E2: fields_from => [vs|] // [<-] _.
  constructor=> //=; [fall|exact: field_vb He E1|].
  by rw ibs_vals (fields_from_vb _ _ _ _ _ He E2) /= Ha Hs.
(* Ipush_retaddr *)
- move=> ra Hd [<-] /andP [Hra _]. constructor=> //=; first fall. by rw Hra He Hs.
(* Iapply *)
- move=> [|n] Hd //. case E: code_val => [cp|] // [<-] _.
  constructor=> //=. exact: pc_ok (code_val_vb _ _ _ Ha E).
(* Iapply_short *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E: code_val => [cp|] // [<-] /andP [Hok _].
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hs. rw ibs_vals => /andP [Hargs Hs].
  constructor=> //=; first exact: pc_ok (code_val_vb _ _ _ Ha E).
  by rw ibs_vals Hargs /= Hok He Hs.
(* Iappterm *)
- move=> [|n] slot Hd //. case: (Nat.leb_spec (S n) slot) => // Hn.
  case E1: pop_vals => [[args sp1]|] //. case E2: drop => [sp2|] //. case E: code_val => [cp|] // [<-] _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp. case: (drop_inv _ _ _ E2) => -> _.
  move: Hs. rw ibs_vals => /andP [Hargs Hs].
  constructor=> //=; first exact: pc_ok (code_val_vb _ _ _ Ha E).
  by rw ibs_vals Hargs (ibs_skipn _ _ _ Hs).
(* Ireturn *)
- move=> n Hd. case E1: drop => [sp1|] //. case: (drop_inv _ _ _ E1) => Esp1 _. subst sp1.
  have Hs1 := ibs_skipn _ n _ Hs. case: extra => [|e].
  + case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-] _.
    case: (pop_frame_vb _ _ _ _ _ _ E2 Hs1) => Hra [Hve Hs2]. constructor=> //=. exact: pc_ok Hra.
  + case E: code_val => [cp|] // [<-] _. constructor=> //=. exact: pc_ok (code_val_vb _ _ _ Ha E).
(* Irestart *)
- move=> Hd. case: env He => //= cp info [|e args] He //= [<-] _.
  move: He => /andP [_ /andP [He Hargs]].
  constructor=> //=; first fall. by rw ibs_vals Hs andbT.
(* Igrab *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case=> <- _. constructor=> //=. fall.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> /andP [Hok3 _].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hs. rw ibs_vals => /andP [Hargs Hs].
    case: (pop_frame_vb _ _ _ _ _ _ E2 Hs) => Hra [Hve Hs2].
    constructor=> //=; first exact: pc_ok Hra. by rw Hok3 He Hargs.
(* Igrabneg *)
- move=> n Hd [<-] _. constructor=> //=. fall.
(* Iclosure *)
- move=> nv lbl Hd. case E: pop_vals => [[fvs sp2]|] // [<-] /andP [Hlbl _].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb (ib B) (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  move: Hs1. rw Esp ibs_vals => /andP [Hfvs Hs2].
  constructor=> //=; first fall. by rw Hlbl Hfvs.
(* Imakeblock *)
- move=> [|k] tag Hd; case: andb => //.
  + case=> <- _. constructor=> //=. fall.
  + case E: pop_vals => [[fs sp1]|] // [<-] _.
    case: (pop_vals_inv _ _ _ _ E) => Esp _. subst sp.
    move: Hs. rw ibs_vals => /andP [Hfs Hs].
    constructor=> //=; first fall. by rw Ha Hfs.
(* Iswitch *)
- move=> nc nb Hd Hx Ht.
  have [Hnc Hnb] := decode_switch_nonneg _ _ _ _ _ Hd.
  case: (exec_switch c gd nc nb p (mkState (Cpos q) sp accu env extra σ) s' Hnc Hnb Hx)
    => idx [ofs [Hi [Eo ->]]].
  constructor=> //=. move=> q0 [<-]. left. move: Ht => /forallb_forall. apply.
  apply/in_or_app. left. apply/in_map_iff. exists (Z.to_nat idx).
  rw Z2Nat.id; last lia. rw Eo. split=> //. apply/in_seq. lia.
(* Ipushfields *)
- move=> n Hd. case E: fields_from => [vs|] // [<-] _.
  constructor=> //=; first fall. by rw ibs_vals (fields_from_vb _ _ _ _ _ Ha E) Hs.
(* Igetfield *)
- move=> n Hd. case E: sfield => [v|] // [<-] _.
  constructor=> //=; first fall. exact: sfield_vb Hst Ha E.
(* Iensurestackcapacity *)
- move=> sz Hd [<-] _. constructor=> //=. fall.
(* Iconst *)
- move=> n Hd [<-] _. constructor=> //=. fall.
(* Ipushconst *)
- move=> n Hd [<-] _. constructor=> //=; first fall. by rw Ha Hs.
(* Igetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] _.
  constructor=> //=; first fall. exact: gd_vb' E.
(* Ipushgetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] _.
  constructor=> //=; [fall|exact: gd_vb' E|by rw Ha Hs].
(* Iaccumulate *)
- move=> Hd Hx _.
  have Hinv0 : binv B (mkState Caccumulate sp accu env extra σ) by split.
  apply: binv_post. exact: binv_accumulate Hinv0 Hx.
(* Imakeswitchblock *)
- move=> typlbl swlbl annot sz Hd. case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
  have Hinv0 : binv B (mkState Caccumulate sp accu env extra σ) by split.
  case: ifP => _.
  { case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
    move=> [<-] /andP [_ /andP [Hsl _]]. apply: binv_post. exact: force_binv Hinv0 Hsl E1 Ef Ec Eargs. }
  case: ifP => _.
  { case Ef: field => [res|] // [<-] /andP [_ /andP [Hsl _]].
    constructor=> //=; first exact: pc_pos Hsl.
    exact: field_vb (sfield_vb _ _ _ _ _ Hst Ha E1) Ef. }
  case E3: nth_error => [a|] //. case E4: saved_stack => [sv|] // [<-] /andP [Htl /andP [Hsl _]].
  constructor=> //=; first fall. by rw Ha Htl Hsl (gd_vb' _ _ E3) He (saved_stack_vb _ _ _ _ _ Hs E4).
(* Ibranch *)
- move=> lbl Hd [<-] /andP [Hl _]. constructor=> //=. exact: pc_pos Hl.
(* Imakeaccu *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-] _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hs. rw ibs_vals => /andP [Hargs Hs].
  case: (pop_frame_vb _ _ _ _ _ _ E2 Hs) => Hra [Hve Hs2].
  constructor=> //=; [exact: pc_ok Hra|..]; by rw Hargs.
(* Iproj *)
- move=> n Hd. have Hinv0 : binv B (mkState Caccumulate sp accu env extra σ) by split.
  case: ifP => _.
  + case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
    case: ifP => _.
    { case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
      move=> [<-] /andP [Hq _]. apply: binv_post. exact: force_binv Hinv0 Hq E1 Ef Ec Eargs. }
    case: ifP => _.
    { case Ef: field => [res|] // [<-] /andP [Hq _]. constructor=> //=; first exact: pc_pos Hq.
      exact: field_vb (sfield_vb _ _ _ _ _ Hst Ha E1) Ef. }
    move=> -[<-] _. constructor=> //=; first fall. by rw Ha.
  + case E: field => [v|] // [<-] _. constructor=> //=; first fall. exact: field_vb Ha E.
(* Iclosurerec *)
- move=> nv start tl lbls Hd. case: ifP => // _.
  case E: pop_vals => [[fvs sp2]|] // [<-]. rw ?app_nil_r forallb_app => /andP [Htl Hlbl].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb (ib B) (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  move: Hs1. rw Esp ibs_vals => /andP [Hfvs Hs2].
  constructor=> //=; first fall.
  apply/andP; split; first by elim: (lbls) Hlbl => //= l ls IH /andP [-> /IH].
  by rw forallb_app Hfvs /= cp_ok_pos Htl.
(* Igrabrec *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case E1: nth_val => [v|] //. have Hv : vb B v := nth_val_vb _ _ _ _ Hs E1. case: is_accu.
    * case E2: pop_vals => [[args sp1]|] //. case E3: pop_vals => [[w sp2]|] //.
      case E4: pop_vals => [[rest sp3]|] //. case E5: pop_frame => [[[[ra e] x] sp4]|] // [<-].
      move=> /andP [_ /andP [_ /andP [Hok _]]].
      case: (pop_vals_inv _ _ _ _ E2) => Esp _. case: (pop_vals_inv _ _ _ _ E3) => Esp1 _.
      case: (pop_vals_inv _ _ _ _ E4) => Esp2 _. subst sp sp1 sp2.
      move: Hs. rw !ibs_vals => /andP [Hargs /andP [_ /andP [Hrest Hs]]].
      case: (pop_frame_vb _ _ _ _ _ _ E5 Hs) => Hra [Hve Hs2].
      constructor=> //=; first exact: pc_ok Hra. by rw Hv Hok He Hargs Hrest.
    * case E2: field => [info|] //. case: info E2 => // ofs E2. case E3: offset_closure => [env'|] // [<-].
      move=> /andP [Hok _].
      constructor=> //=; first exact: pc_pos Hok. exact: offset_closure_vb He E3.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> /andP [_ /andP [Hok _]].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hs. rw ibs_vals => /andP [Hargs Hs].
    case: (pop_frame_vb _ _ _ _ _ _ E2 Hs) => Hra [Hve Hs2].
    constructor=> //=; first exact: pc_ok Hra. by rw Hok He Hargs.
(* Ioffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] _.
  constructor=> //=; first fall. exact: offset_closure_vb He E.
(* Ipushoffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] _.
  constructor=> //=; [fall|exact: offset_closure_vb He E|by rw Ha Hs].
(* Iclosurecofix *)
- move=> nv start tl lbls Hd Hx. rw ?app_nil_r forallb_app => /andP [Htl Hlbl].
  have Hinv0 : binv B (mkState Caccumulate sp accu env extra σ) by split.
  case: (cofix_post q p sp accu env extra σ nv start tl lbls s' Hinv0 Htl Hlbl Hx) => Ep H.
  apply: fall_post Ep H. by split.
(* Isetfield *)
- move=> n Hd Hx _.
  have Hinv0 : binv B (mkState Caccumulate sp accu env extra σ) by split.
  case: (setfield_post q p sp accu env extra σ n s' Hinv0 Hx) => Ep H.
  apply: fall_post Ep H. by split.
(* Icheckint63 *)
- move=> op n Hd. case: sp Hs => [|[y|ra|?] sp] //= Hs.
  move: Hs => /andP [Hy Hs].
  have Hcall : ∀ g cp, nth_error gd n = Some g → code_val g = Some cp → B p = true →
      binv B (mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp) g g 1 σ).
  { move=> g cp Eg Ec Hok. have Hg := gd_vb' _ _ Eg.
    constructor=> //=; first exact: code_val_vb Hg Ec.
    by rw Ha Hy Hok He Hs. }
  have Hfall : (match nth_error gd n with
                 | Some g => match code_val g with
                             | Some cp => Some (Continue (mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp) g g 1 σ))
                             | None => None end
                 | None => None end) = Some (Continue s') → B p = true → binv B s'.
  { case Eg: nth_error => [g|] //; case Ec: code_val => [cp|] // [<-] Hok; exact: Hcall Eg Ec Hok. }
  by destruct accu; destruct y; try done;
    first [move=> Hx /andP [Hp _]; apply: binv_post; exact: Hfall Hx Hp
          |case=> <- _; constructor=> //=; fall].
(* Icheckint63g *)
- move=> op n Hd. case Ep: pop_vals => [[ys sp1]|] // Hx /andP [Hok _].
  case: (pop_vals_inv _ _ _ _ Ep) => Esp _. subst sp. clear Ep.
  move: Hs. rw ibs_vals => /andP [Hys Hs].
  case: imm_ints Hx => [xs|].
  + case: (VMC.Spec.PrimOps.prim_op_eval _ _) => [r0|] // [<-]. constructor=> //=; first fall.
    by case: (r0) => //= [[]|[]].
  + case: ifP => // _. case Eg: nth_error => [g|] //. case Ec: code_val => [cp|] // [<-].
    have Hg := gd_vb' _ _ Eg.
    constructor=> //=; first exact: pc_ok (code_val_vb _ _ _ Hg Ec).
    by rw Ha ibs_vals Hys /= Hok He Hs.
(* Isubstinstance *)
- move=> n Hd. case Eg: nth_error => [g|] //. case Ei: inst_levels => [li|] //.
  case Eu: inst_levels => [lu|] //. case Er: subst_inst_levels => [lr|] // [<-] _.
  constructor=> //=; first fall. have Hg := gd_vb' _ _ Eg.
  move: Ha Hg; rw (inst_levels_inv _ _ Ei) (inst_levels_inv _ _ Eu) /= !andbT => Hli Hlu.
  apply/forallb_forall => x /(subst_inst_levels_in _ _ _ _ Er) [] Hx.
  + exact: (proj1 (forallb_forall _ _) Hli _ Hx).
  + exact: (proj1 (forallb_forall _ _) Hlu _ Hx).
(* Icamlcall *)
- move=> k lbl n Hd. case Ep: pop_vals => [[ys sp1]|] //.
  case: (pop_vals_inv _ _ _ _ Ep) => Esp _. subst sp. clear Ep.
  case: ifP => _.
  + case=> <- /andP [Hl _]. constructor=> //=; [exact: pc_pos Hl|..]; by rw Ha.
  + case Eg: nth_error => [g|] //; case: g Eg => // op Eg. case: Nat.eqb => //.
    case Er: arr_exec => [r0|] // [<-] _.
    move: Hs. rw ibs_vals => /andP [Hys Hs].
    constructor=> //=; first fall. apply: arr_exec_vb Er. by rw /= Ha Hys.
(* Imkparray *)
- move=> Hd Hx _.
  case: accu Ha Hx => // - [] // [|v [|d [|]]] //=; case: v => // - [] // es.
  rw !andbT => /andP [Hes Hd'] [<-]. constructor=> //=; first fall.
  by move: Hes => /= ->; rw Hd'.
(* Istop *)
- done.
Qed.
End post.

Lemma ret_good (c : code) gd q i p :
  lit_check c gd = true → clit c ≠ [] → q ∈ lit_bounds c → decode c (Cpos q) = Some (i, p) →
  forallb (lit_good c (lit_bounds c)) (ret_target i p) = true.
Proof.
move=> Hl Hn Hq Hd. apply/forallb_forall => t Ht. apply: (lit_targets_good _ _ _ _ _ _ Hl Hn Hq Hd).
case: i Hd Ht => //= n _ [<-|[]]; rw /=; tauto.
Qed.

Section lit_bound.
Context (c : code).

Lemma bound_next q i p' :
  q ∈ lit_bounds c → decode c (Cpos q) = Some (i, p') → falls i →
  p' ∈ lit_bounds c ∨ Z.of_nat (length c) ≤ p'.
Proof.
move=> /lit_bounds_in [bs [E Hq]] Hd /nxt_nsw Hn.
have [_ [H2 _]] := code_bounds_spec _ _ _ _ E.
have [_ [i0 [p0 [Hd0 [_ H]]]]] := H2 _ Hq. move: Hd0 H. rw Hd => -[<- <-]. rw Hn.
case=> H; [left; apply/lit_bounds_in; by exists bs|by right].
Qed.

Lemma bound_next_inj q1 q2 i1 i2 p' :
  q1 ∈ lit_bounds c → q2 ∈ lit_bounds c →
  decode c (Cpos q1) = Some (i1, p') → decode c (Cpos q2) = Some (i2, p') →
  falls i1 → falls i2 → q1 = q2.
Proof.
move=> /lit_bounds_in [bs [E H1]] /lit_bounds_in [bs' [E' H2]] Hd1 Hd2 /nxt_nsw Hn1 /nxt_nsw Hn2.
move: E'. rw E => -[?]; subst bs'.
have [_ [H _]] := code_bounds_spec _ _ _ _ E.
have [_ [i1' [p1 [Hd1' [Hl1 _]]]]] := H _ H1. have [_ [i2' [p2 [Hd2' [Hl2 _]]]]] := H _ H2.
move: Hd1' Hd2' Hl1 Hl2. rw Hd1 Hd2 => -[<- <-] [<- <-]. rw Hn1 Hn2 => Hl1 Hl2.
have [_ [_ H3]] := code_bounds_spec _ _ _ _ E.
case: (Z.lt_total q1 q2) => [Hlt|[//|Hlt]].
- have := H3 _ _ _ _ H1 H2 Hlt Hd1. rw Hn1. lia.
- have := H3 _ _ _ _ H2 H1 Hlt Hd2. rw Hn2. lia.
Qed.

(** [pc] is an instruction start or past the end; the code pointers of the
    values are good. *)
Record linv (s : state) : Prop := {
  li_pc : ∀ q, st_pc s = Cpos q → q ∈ lit_bounds c ∨ Z.of_nat (length c) ≤ q;
  li_vals : binv (lit_good c (lit_bounds c))
              (mkState Caccumulate (st_sp s) (st_accu s) (st_env s) (st_extra s) (st_store s)) }.

Lemma linv_init gd (B : Z → bool) s :
  lit_check c gd = true → clit c ≠ [] → (∀ q, B q = true → lit_goodB c q = true) →
  binv B s → linv s.
Proof.
move=> _ Hn HB Hs.
have HB' q : B q = true → lit_good c (lit_bounds c) q = true.
{ move=> /HB. rw /lit_goodB. by case: (clit c) Hn. }
have [Hpc Ha He Hsp Hst] := binv_sub _ _ _ HB' Hs.
constructor.
- move=> q Eq. move: Hpc. rw Eq /= => /lit_good_in. by left.
- by constructor.
Qed.

Lemma linv_step gd s s' :
  lit_check c gd = true → clit c ≠ [] → linv s → step c gd s = Some (Continue s') →
  linv s' ∧
  ∀ q', st_pc s' = Cpos q' → lit_good c (lit_bounds c) q' = true ∨
    ∃ q i, st_pc s = Cpos q ∧ q ∈ lit_bounds c ∧ decode c (Cpos q) = Some (i, q') ∧ falls i.
Proof.
move=> Hl Hn [Hpc Hv].
have Hgd := lit_gd_good _ _ Hl Hn.
case: s Hpc Hv => pc sp accu env extra σ /= Hpc Hv. rw /step. cbn [st_pc].
case Hd: decode => [[i p]|] // Hex.
case: pc Hpc Hd Hex => [q|] Hpc Hd Hex.
- have [Hq|Hq] := Hpc q erefl; last by have := decode_range _ _ _ Hd; lia.
  have Ht : forallb (lit_good c (lit_bounds c)) (instr_targets c i p ++ ret_target i p) = true.
  { rw forallb_app (ret_good _ _ _ _ _ Hl Hn Hq Hd) andbT.
    apply/forallb_forall => t Ht. exact: lit_targets_good Hl Hn Hq Hd Ht. }
  have [Hpc' Ha' He' Hs' Hst'] := post_step _ _ _ Hgd _ _ _ _ _ _ _ _ _ Hv Hd Ht Hex.
  split.
  + constructor; last by constructor.
    move=> q' /Hpc' [/lit_good_in|[-> Hns]]; first by left. exact: bound_next Hq Hd Hns.
  + move=> q' /Hpc' [->|[-> Hns]]; first by left. right. by exists q, i.
- move: Hd => /= -[? ?]; subst i p.
  have [Hpc' Ha' He' Hs' Hst'] := binv_accumulate _ _ _ _ _ _ _ _ _ _ _ Hv Hex.
  have Hg q' : st_pc s' = Cpos q' → lit_good c (lit_bounds c) q' = true by move=> E; move: Hpc'; rw E.
  split; last by move=> q' /Hg; left.
  constructor; last by constructor.
  move=> q' /Hg /lit_good_in. by left.
Qed.
End lit_bound.

Lemma vb_and (B B' : Z → bool) v :
  vb B v = true → vb B' v = true → vb (λ q, B q && B' q) v = true.
Proof.
have Hcp cp : cp_ok B cp = true → cp_ok B' cp = true → cp_ok (λ q, B q && B' q) cp = true.
{ by case: cp => //= ? -> ->. }
have Hcps cps : forallb (cp_ok B) cps = true → forallb (cp_ok B') cps = true →
    forallb (cp_ok (λ q, B q && B' q)) cps = true.
{ by elim: cps => //= ? ? IH /andP [H1 /IH {}IH] /andP [H2 /IH ->]; rw (Hcp _ H1 H2). }
have Hl fs : list_all value (λ v, vb B v = true → vb B' v = true → vb (λ q, B q && B' q) v = true) fs →
    forallb (vb B) fs = true → forallb (vb B') fs = true → forallb (vb (λ q, B q && B' q)) fs = true.
{ by elim=> {fs} [|w Hw fs _ IH] //= /andP [H1 /IH {}IH] /andP [H2 /IH ->]; rw (Hw H1 H2). }
elim/value_ind: v => //=;
  first [ exact: Hcp | exact: Hcps
        | move=> ? ? IH; exact: Hl IH
        | move=> ? ? ? IH /andP [H1 H2] /andP [H1' H2']; by rw (Hcp _ H1 H1') (Hl _ IH H2 H2')
        | move=> ? ? IH ? /andP [H1 H2] /andP [H1' H2']; by rw (Hcps _ H1 H1') (Hl _ IH H2 H2')
        | move=> ? IH ? IHd /andP [H1 H2] /andP [H1' H2']; by rw (Hl _ IH H1 H1') (IHd H2 H2') ].
Qed.

Lemma binv_and (B B' : Z → bool) s : binv B s → binv B' s → binv (λ q, B q && B' q) s.
Proof.
move=> [Hpc Ha He Hs Hst] [Hpc' Ha' He' Hs' Hst'].
constructor; try exact: vb_and.
- by case: (st_pc s) Hpc Hpc' => //= ? -> ->.
- elim: (st_sp s) Hs Hs' => //= -[v|[?|]|?] sp IH /andP [H1 /IH {}IH] /andP [H1' /IH ->] //=;
    rw ?andbT //=; [exact: vb_and|by move: H1 H1' => /= -> ->].
- elim: (st_store s) Hst Hst' => //= cl σ IH /andP [/andP [H1 H2] /IH {}IH] /andP [/andP [H1' H2'] /IH ->].
  rw /cb (vb_and _ _ _ H1 H1') /= andbT.
  by elim: (cell_args cl) H2 H2' => //= w ws IHw /andP [Hw /IHw {}IHw] /andP [Hw' /IHw ->]; rw (vb_and _ _ _ Hw Hw').
Qed.

(** The values of the state [s] with its [pc] at [accumulate]. *)
Definition vals_of (s : state) : state :=
  mkState Caccumulate (st_sp s) (st_accu s) (st_env s) (st_extra s) (st_store s).

(** From a state whose code pointers are good, the code pointers of the
    values stay good along a run. *)
Lemma lit_vals_star (B : Z → bool) (c : code) gd s0 s :
  lit_check c gd = true → binv (lit_goodB c) s0 → star c gd s0 s → binv B (vals_of s) →
  binv (λ q, B q && lit_goodB c q) (vals_of s).
Proof.
move=> Hl Hb0 Hst Hb. case E: (clit c) => [|p ps].
{ apply: binv_sub Hb => q ->. by rw /lit_goodB E. }
have Hn : clit c ≠ [] by rw E.
have Hg q : lit_goodB c q = lit_good c (lit_bounds c) q by rw /lit_goodB E.
apply: binv_and => //.
apply: (binv_sub (lit_good c (lit_bounds c))); first by move=> q; rw Hg.
have Hli0 : linv c s0 := linv_init c gd (lit_goodB c) s0 Hl Hn (λ q H, H) Hb0.
suff : linv c s by case.
clear Hb; elim: Hst Hli0 => [//|s1 s2 s3 Hs _ IH] Hli; apply: IH.
exact: (proj1 (linv_step _ _ _ _ Hl Hn Hli (step_sound _ _ _ _ Hs))).
Qed.

Lemma gd_and (B : Z → bool) (c : code) gd : lit_check c gd = true → forallb (vb B) gd = true →
  forallb (vb (λ q, B q && lit_goodB c q)) gd = true.
Proof.
move=> Hl Hb. case E: (clit c) => [|p ps].
{ elim: gd Hb {Hl} => //= v gd IH /andP [Hv /IH ->]; rw andbT.
  by apply: vb_sub Hv => q ->; rw /lit_goodB E. }
have Hn : clit c ≠ [] by rw E.
have Hg := lit_gd_good c gd Hl Hn.
have -> : (λ q, B q && lit_goodB c q) = (λ q, B q && lit_good c (lit_bounds c) q) by rw /lit_goodB E.
elim: gd Hb Hg {Hl} => //= v gd IH /andP [Hv /IH {}IH] /andP [Hv' /IH ->]; by rw (vb_and _ _ _ Hv Hv').
Qed.

Lemma target_goodB (c : code) gd q i p' t : lit_check c gd = true → lit_goodB c q = true →
  decode c (Cpos q) = Some (i, p') → In t (instr_targets c i p') → lit_goodB c t = true.
Proof.
rw /lit_goodB. case E: (clit c) => [|? ?] // Hl Hq Hd Ht.
apply: (lit_targets_good c gd q i p') => //; [by rw E|exact: lit_good_in].
Qed.

Lemma lit_goodB_0 (c : code) gd : lit_check c gd = true → lit_goodB c 0 = true.
Proof.
rw /lit_goodB. case E: (clit c) => [|? ?] // Hl. have He := lit_entries c gd Hl ltac:(by rw E).
by move: He; rw /lit_entries_ok => /andP [/andP [/andP [H _] _] _].
Qed.
