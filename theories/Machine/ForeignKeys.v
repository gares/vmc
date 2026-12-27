(** * The L2 machine creates no foreign value

    [Vforeign k] only appears in patterns of Machine.v: every foreign value
    of a reachable state comes from the initial state or from the global
    data. For a predicate [P] on keys, [fv P v] says that every [Vforeign k]
    occurring in [v] has [P k] ([vkeys v] lists these keys); [fk P s] lifts
    it to [accu], [env], the stack and the store. [fk_star]: if the global
    data and the initial state satisfy it, every reachable state does. *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From VMC.Machine Require Import Opcodes Values Machine StackCheck CodeBound Dyn.
From VMC.Util Require Import ListsStd.
Import ListNotations.

Open Scope Z_scope.

Fixpoint vkeys (v : value) : list nat :=
  match v with
  | Vforeign k => [k]
  | Vblock _ fs | Vclos _ _ fs | Vinfix _ fs _ => flat_map vkeys fs
  | _ => []
  end.

Section keys.
Context (P : nat -> Prop).

Definition fv (v : value) : Prop := Forall P (vkeys v).

Definition fvs (l : list value) : Prop := Forall fv l.

Definition fi (it : stack_item) : Prop := if it is SVal v then fv v else True.

Definition fc (cl : cell) : Prop := fv (cell_atom cl) /\ fvs (cell_args cl).

Record fk (s : state) : Prop := {
  fk_accu : fv (st_accu s);
  fk_env : fv (st_env s);
  fk_stack : Forall fi (st_sp s);
  fk_store : Forall fc (st_store s) }.

Definition fk_gd (gd : list value) : Prop := fvs gd.

(** ** Values *)

Lemma fv_flat fs : Forall P (flat_map vkeys fs) <-> fvs fs.
Proof. exact: Forall_flat_map. Qed.

Lemma fv_block t fs : fv (Vblock t fs) <-> fvs fs.
Proof. exact: fv_flat. Qed.

Lemma fv_clos cp i fs : fv (Vclos cp i fs) <-> fvs fs.
Proof. exact: fv_flat. Qed.

Lemma fv_infix cps fs i : fv (Vinfix cps fs i) <-> fvs fs.
Proof. exact: fv_flat. Qed.

Lemma fv_int i : fv (Vint i).
Proof. exact: Forall_nil. Qed.

Lemma fvs_nth l n v : fvs l -> nth_error l n = Some v -> fv v.
Proof. move=> /Forall_forall H E. exact: H _ (nth_error_In _ _ E). Qed.

Lemma fi_push v sp : fv v -> Forall fi sp -> Forall fi (SVal v :: sp).
Proof. by constructor. Qed.

Lemma fis_vals vs sp : Forall fi (map SVal vs ++ sp) <-> fvs vs /\ Forall fi sp.
Proof. by rw Forall_app Forall_map. Qed.

Lemma fis_frame ra e x sp : Forall fi (frame ra e x ++ sp) <-> fv e /\ Forall fi sp.
Proof. rw /frame /= !Forall_cons_iff /=. tauto. Qed.

Lemma fis_ret ra e x sp : fv e -> Forall fi sp -> Forall fi (SRetAddr ra :: SVal e :: SExtra x :: sp).
Proof. by do !constructor. Qed.

Lemma fis_skipn n sp : Forall fi sp -> Forall fi (skipn n sp).
Proof. elim: n sp => [|n IH] [|it sp] //= /Forall_cons_iff [_ H]. exact: IH. Qed.

Lemma nth_val_fv sp n v : Forall fi sp -> nth_val sp n = Some v -> fv v.
Proof.
rw /nth_val => /Forall_forall H. case E: nth_error => [[w| |]|] // [<-].
exact: (H _ (nth_error_In _ _ E)).
Qed.

Lemma field_fv v n w : fv v -> field v n = Some w -> fv w.
Proof.
case: v => //= [t fs|cp info fs|cps fs j].
- move=> /fv_block H. exact: fvs_nth.
- move=> /fv_clos H. case: n => [|[|n]] //= => [[<-]|]; [exact: fv_int|exact: fvs_nth].
- move=> /fv_infix H. rw /rec_field. case: ifP => _; last exact: fvs_nth.
  case: ifP => // _ [<-]. exact: fv_int.
Qed.

Lemma offset_closure_fv v ofs w : fv v -> offset_closure v ofs = Some w -> fv w.
Proof.
rw /offset_closure. case: ifP => _; first by case: v => //= > H [<-].
case: v => //= cps fs i /fv_infix H. case: ifP => // _ [<-]. exact/fv_infix.
Qed.

Lemma fields_from_fv v k n vs : fv v -> fields_from v k n = Some vs -> fvs vs.
Proof.
move=> Hv. elim: n k vs => [|n IH] k vs /=; first by case=> <-.
case E: field => [w|] //. case E': fields_from => [ws|] // [<-] /=.
constructor; [exact: field_fv Hv E|exact: IH E'].
Qed.

Lemma slice_fv sp k n ws : Forall fi sp -> slice sp k n = Some ws -> fvs (map item_value ws).
Proof.
rw /slice => /(fis_skipn k) H. case: Nat.eqb => // [[<-]].
move: (skipn k sp) H => l. elim: n l => [|n IH] [|it l] //=; try by move=> *; exact: Forall_nil.
move=> /Forall_cons_iff [Hi Hl]. constructor; last exact: IH. case: it Hi => //= *; exact: Forall_nil.
Qed.

Lemma saved_stack_fv a sp sz v : Forall fi sp -> saved_stack a sp sz = Some v -> fv v.
Proof.
move=> Hs. case: sz => [|sz] /=; first by case=> <-; exact/fv_block.
case: is_tailrec_switch => [b|] //. case E: slice => [ws|] // [<-]. apply/fv_block. exact: slice_fv E.
Qed.

Lemma pop_frame_fv sp ra e x sp' :
  pop_frame sp = Some (ra, e, x, sp') -> Forall fi sp -> fv e /\ Forall fi sp'.
Proof.
by move=> /pop_frame_inv -> /Forall_cons_iff [_ /Forall_cons_iff [He /Forall_cons_iff [_ H]]].
Qed.

Lemma sfield_fv σ v n w : Forall fc σ -> fv v -> sfield σ v n = Some w -> fv w.
Proof.
move=> /Forall_forall Hσ.
case: v => [k|t fs|cp info fs|cp|cp|k|cps fs j|cps|l|xn] Hv; try exact: field_fv Hv.
move=> /=. case E: nth_error => [cl|] //.
move: (Hσ _ (nth_error_In _ _ E)) => [Hat Hargs].
case: n => [|[|n]] // => [[<-]|E']; first exact: fv_int.
have H : fvs (cell_atom cl :: cell_args cl) by constructor.
exact: fvs_nth H E'.
Qed.

Lemma accu_args_fv σ v args : Forall fc σ -> fv v -> accu_args σ v = Some args -> fvs args.
Proof.
move=> /Forall_forall Hσ. case: v => //= [cp info [|a fs] // /fv_clos /Forall_cons_iff [_ H] [<-] //|l _].
case E: nth_error => [cl|] //= [<-]. by case: (Hσ _ (nth_error_In _ _ E)).
Qed.

Lemma closure_words_fv σ v cp info fs :
  Forall fc σ -> fv v -> closure_words σ v = Some (cp, info, fs) -> fvs fs.
Proof.
move=> /Forall_forall Hσ. case: v => //=.
- move=> cp' info' fs' /fv_clos H [_ _ <-]. done.
- move=> l _. case E: nth_error => [cl|] //= [_ _ <-].
  case: (Hσ _ (nth_error_In _ _ E)) => H1 H2. by constructor.
Qed.

Lemma alloc_accu_fv σ cp info fs v σ' :
  Forall fc σ -> fvs fs -> alloc_accu σ cp info fs = (v, σ') -> fv v /\ Forall fc σ'.
Proof.
move=> Hσ Hfs. rw /alloc_accu. case: fs Hfs => [|a args] /=; first by move=> H [<- <-]; split=> //; exact/fv_clos.
move=> Hfs. case: is_cofix_atom => -[<- <-].
- split; first exact: Forall_nil. apply/Forall_app. split=> //. constructor=> //.
  by move: Hfs => /Forall_cons_iff.
- split=> //. exact/fv_clos.
Qed.

Lemma set_atom_fc σ l a σ' : Forall fc σ -> fv a -> set_atom σ l a = Some σ' -> Forall fc σ'.
Proof.
move=> Hσ Ha. rw /set_atom. case E: nth_error => [cl|] // [<-].
move: Hσ. rw -{1}(firstn_skipn l σ) (skipn_nth_error_cons _ _ _ E).
rw !Forall_app !Forall_cons_iff => -[H1 [[_ H2] H3]]. by do !split.
Qed.

Lemma fv_accu_of a args : fv (accu_of a args) <-> fv a /\ fvs args.
Proof. rw /accu_of fv_clos. exact: Forall_cons_iff. Qed.

Lemma fv_inst ls : fv (inst_block ls) <-> fvs ls.
Proof.
rw /inst_block fv_block /fvs !Forall_cons_iff -/(fvs ls) fv_block fv_block.
split; [by case=> _ [] | move=> H; split; [exact: Forall_nil|split=> //; exact: Forall_nil]].
Qed.

Lemma fv_switch_accu accu tl sl a saved env :
  fv accu -> fv a -> fv saved -> fv env -> fv (switch_accu accu tl sl a saved env).
Proof.
move=> Ha Hat Hs He. apply/fv_accu_of. split; last exact: Forall_nil.
apply/fv_block. constructor=> //. constructor; last exact: Forall_nil.
apply/fv_block. by do !constructor.
Qed.

Lemma fv_prim r : fv (prim_value r).
Proof. by case: r => [i|b|cmp|[i|i]|[i j]]; do !constructor. Qed.

Lemma fv_rel_atom n : fv (rel_atom n).
Proof. by do !constructor. Qed.

(** ** One step *)

Section step.
Context (c : code) (gd : list value).
Hypothesis Hgd : fk_gd gd.

Lemma gd_fv n v : nth_error gd n = Some v -> fv v.
Proof. exact: fvs_nth Hgd. Qed.

Lemma fk_step s s' : fk s -> step c gd s = Some (Continue s') -> fk s'.
Proof.
case: s => pc sp accu env extra σ Hinv. rw /step. cbn [st_pc].
case Hd: decode => [[i p]|] // Hex.
case: (Hinv) => /= Ha He Hs Hst. clear Hinv.
case: i Hd Hex => /=.
(* Iacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-]. constructor=> //=. exact: nth_val_fv Hs E.
(* Ipush *)
- move=> Hd [<-]. constructor=> //=. exact: fi_push.
(* Ipushacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-]. have Hs' := fi_push _ _ Ha Hs.
  constructor=> //=. exact: nth_val_fv Hs' E.
(* Ipushaccmany *)
- move=> first [|size] Hd //.
  case E1: pushaccmany_fill => [sp'|] //. case E2: nth_val => [v|] // [<-].
  have Hs1 := fi_push _ _ Ha Hs.
  have HP : Forall fi (firstn (S first) (SVal accu :: sp)).
  { apply/Forall_forall => it Hin. apply: (proj1 (Forall_forall _ _) Hs1).
    rw -(firstn_skipn (S first) (SVal accu :: sp)). apply: in_or_app. by left. }
  case: (fill_inv _ _ _ _ _ E1 HP) => nw [Esp' [_ Hnw]]. subst sp'.
  have Hs' : Forall fi (nw ++ SVal accu :: sp) by apply/Forall_app.
  constructor=> //=. exact: nth_val_fv Hs' E2.
(* Ipop *)
- move=> n Hd. case E: drop => [sp1|] // [<-].
  case: (drop_inv _ _ _ E) => -> _. constructor=> //=. exact: fis_skipn.
(* Ienvacc *)
- move=> n Hd. case E: field => [v|] // [<-]. constructor=> //=. exact: field_fv He E.
(* Ipushenvacc *)
- move=> n Hd. case E: field => [v|] // [<-].
  constructor=> //=; [exact: field_fv He E|exact: fi_push].
(* Ipushenvaccmany *)
- move=> first [|size] Hd //.
  case E1: field => [v|] //. case E2: fields_from => [vs|] // [<-].
  constructor=> //=; first exact: field_fv He E1.
  apply/fis_vals. split; [exact: fields_from_fv He E2|exact: fi_push].
(* Ipush_retaddr *)
- move=> ra Hd [<-]. constructor=> //=. exact: fis_ret.
(* Iapply *)
- move=> [|n] Hd //. case: code_val => [cp|] // [<-]. by constructor.
(* Iapply_short *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case: code_val => [cp|] // [<-].
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hs => /fis_vals [Hargs Hs]. constructor=> //=.
  apply/fis_vals. split=> //. exact: fis_ret.
(* Iappterm *)
- move=> [|n] slot Hd //. case: (Nat.leb_spec (S n) slot) => // Hn.
  case E1: pop_vals => [[args sp1]|] //. case E2: drop => [sp2|] //. case: code_val => [cp|] // [<-].
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp. case: (drop_inv _ _ _ E2) => -> _.
  move: Hs => /fis_vals [Hargs Hs]. constructor=> //=.
  apply/fis_vals. split=> //. exact: fis_skipn.
(* Ireturn *)
- move=> n Hd. case E1: drop => [sp1|] //. case: (drop_inv _ _ _ E1) => Esp1 _. subst sp1.
  have Hs1 := fis_skipn n _ Hs. case: extra => [|e].
  + case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    case: (pop_frame_fv _ _ _ _ _ E2 Hs1) => Hve Hs2. by constructor.
  + case: code_val => [cp|] // [<-]. by constructor.
(* Irestart *)
- move=> Hd. case: env He => // cp info [|e args] // /fv_clos /Forall_cons_iff [He Hargs] [<-].
  constructor=> //=. exact/fis_vals.
(* Igrab *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case=> <-. by constructor.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hs => /fis_vals [Hargs Hs].
    case: (pop_frame_fv _ _ _ _ _ E2 Hs) => Hve Hs2.
    constructor=> //=. apply/fv_clos. by constructor.
(* Igrabneg *)
- move=> n Hd [<-]. by constructor.
(* Iclosure *)
- move=> nv lbl Hd. case E: pop_vals => [[fl sp2]|] // [<-].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : Forall fi (if nv is O then sp else SVal accu :: sp) by case: (nv) => [|?] //; exact: fi_push.
  move: Hs1. rw Esp => /fis_vals [Hfvs Hs2].
  constructor=> //=. exact/fv_clos.
(* Imakeblock *)
- move=> [|k] tag Hd; case: andb => //.
  + case=> <-. by constructor.
  + case E: pop_vals => [[fs sp1]|] // [<-].
    case: (pop_vals_inv _ _ _ _ E) => Esp _. subst sp.
    move: Hs => /fis_vals [Hfs Hs].
    constructor=> //=. apply/fv_block. by constructor.
(* Iswitch *)
- move=> nc nb Hd Hx. case: pc Hd Hx => [q|] Hd Hx; last by move: Hd => /= [].
  have [Hnc Hnb] := decode_switch_nonneg _ _ _ _ _ Hd.
  case: (exec_switch c gd nc nb p (mkState (Cpos q) sp accu env extra σ) s' Hnc Hnb Hx) => idx [ofs [_ [_ ->]]].
  by constructor.
(* Ipushfields *)
- move=> n Hd. case E: fields_from => [vs|] // [<-].
  constructor=> //=. apply/fis_vals. split=> //. exact: fields_from_fv Ha E.
(* Igetfield *)
- move=> n Hd. case E: sfield => [v|] // [<-]. constructor=> //=. exact: sfield_fv Hst Ha E.
(* Iensurestackcapacity *)
- move=> sz Hd [<-]. by constructor.
(* Iconst *)
- move=> n Hd [<-]. by constructor.
(* Ipushconst *)
- move=> n Hd [<-]. by constructor=> //=; exact: fi_push.
(* Igetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-]. constructor=> //=. exact: gd_fv E.
(* Ipushgetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-].
  constructor=> //=; [exact: gd_fv E|exact: fi_push].
(* Iaccumulate *)
- move=> Hd. case E0: closure_words => [[[cp info] fs]|] //.
  case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] //.
  case E3: alloc_accu => [v σ'] [<-].
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hs => /fis_vals [Hargs Hs].
  case: (pop_frame_fv _ _ _ _ _ E2 Hs) => Hve Hs2.
  have Hfs := closure_words_fv _ _ _ _ _ Hst He E0.
  have Hall : fvs (fs ++ args) by apply/Forall_app.
  have [Hv Hσ'] := alloc_accu_fv _ _ _ _ _ _ Hst Hall E3.
  by constructor.
(* Imakeswitchblock *)
- move=> typlbl swlbl annot sz Hd. case E1: sfield => [atom|] //. case: tag_of => [t|] //.
  have Hat := sfield_fv _ _ _ _ Hst Ha E1.
  case: ifP => _.
  { case Ef: field => [f|] //. case: code_val => [cp|] //. case Eargs: accu_args => [args|] // [<-].
    constructor=> //=; first exact: field_fv Hat Ef.
    apply: fi_push => //. apply/fis_vals. split; [exact: accu_args_fv Hst Ha Eargs|exact: fis_ret]. }
  case: ifP => _.
  { case Ef: field => [res|] // [<-]. constructor=> //=. exact: field_fv Hat Ef. }
  case E3: nth_error => [a|] //. case E4: saved_stack => [sv|] // [<-].
  have Hg := gd_fv _ _ E3. have Hsv := saved_stack_fv _ _ _ _ Hs E4.
  constructor=> //=. exact: fv_switch_accu.
(* Ibranch *)
- move=> lbl Hd [<-]. by constructor.
(* Imakeaccu *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hs => /fis_vals [Hargs Hs].
  case: (pop_frame_fv _ _ _ _ _ E2 Hs) => Hve Hs2.
  have Hr := fv_rel_atom n. constructor=> //=. exact/fv_accu_of.
(* Iproj *)
- move=> n Hd. case: ifP => _.
  + case E1: sfield => [atom|] //. case: tag_of => [t|] //.
    have Hat := sfield_fv _ _ _ _ Hst Ha E1.
    case: ifP => _.
    { case Ef: field => [f|] //. case: code_val => [cp|] //. case Eargs: accu_args => [args|] // [<-].
      constructor=> //=; first exact: field_fv Hat Ef.
      apply: fi_push => //. apply/fis_vals. split; [exact: accu_args_fv Hst Ha Eargs|exact: fis_ret]. }
    case: ifP => _.
    { case Ef: field => [res|] // [<-]. constructor=> //=. exact: field_fv Hat Ef. }
    move=> -[<-]. constructor=> //=. apply/fv_accu_of. split; last exact: Forall_nil.
    apply/fv_block. constructor; first exact: fv_int. by constructor.
  + case E: field => [v|] // [<-]. constructor=> //=. exact: field_fv Ha E.
(* Iclosurerec *)
- move=> nv start tl lbls Hd. case: ifP => // _.
  case E: pop_vals => [[fl sp2]|] // [<-].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : Forall fi (if nv is O then sp else SVal accu :: sp) by case: (nv) => [|?] //; exact: fi_push.
  move: Hs1. rw Esp => /fis_vals [Hfvs Hs2].
  constructor=> //=. apply/fv_infix. apply/Forall_app. split=> //. by constructor=> //; exact: Forall_nil.
(* Igrabrec *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case E1: nth_val => [v|] //. have Hv := nth_val_fv _ _ _ Hs E1. case: is_accu.
    * case E2: pop_vals => [[args sp1]|] //. case E3: pop_vals => [[w sp2]|] //.
      case E4: pop_vals => [[rest sp3]|] //. case E5: pop_frame => [[[[ra e] x] sp4]|] // [<-].
      case: (pop_vals_inv _ _ _ _ E2) => Esp _. case: (pop_vals_inv _ _ _ _ E3) => Esp1 _.
      case: (pop_vals_inv _ _ _ _ E4) => Esp2 _. subst sp sp1 sp2.
      move: Hs => /fis_vals [Hargs /fis_vals [_ /fis_vals [Hrest Hs]]].
      case: (pop_frame_fv _ _ _ _ _ E5 Hs) => Hve Hs2.
      have Hf : fv (Vblock atom_fix_tag [v; Vclos (Cpos p) closure_info (env :: args)]).
      { apply/fv_block. constructor; first done. constructor; last exact: Forall_nil.
        apply/fv_clos. by constructor. }
      constructor=> //=. exact/fv_accu_of.
    * case E2: field => [info|] //. case: info E2 => // ofs E2. case E3: offset_closure => [env'|] // [<-].
      constructor=> //=. exact: offset_closure_fv He E3.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hs => /fis_vals [Hargs Hs].
    case: (pop_frame_fv _ _ _ _ _ E2 Hs) => Hve Hs2.
    constructor=> //=. apply/fv_clos. by constructor.
(* Ioffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-].
  constructor=> //=. exact: offset_closure_fv He E.
(* Ipushoffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-].
  constructor=> //=; [exact: offset_closure_fv He E|exact: fi_push].
(* Iclosurecofix *)
- move=> nv start tl lbls Hd. case: ifP => // _.
  case E: pop_vals => [[fl sp2]|] // [<-].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : Forall fi (if nv is O then sp else SVal accu :: sp) by case: (nv) => [|?] //; exact: fi_push.
  move: Hs1. rw Esp => /fis_vals [Hfvs Hs2].
  constructor=> //=; try exact: Forall_nil. apply/Forall_app. split=> //.
  have Henv : fvs (map Vref (seq (length σ) (length lbls)) ++ fl ++ [Vcodes (map Cpos tl)]).
  { apply/Forall_app. split; last (apply/Forall_app; split=> //; constructor=> //; exact: Forall_nil).
    elim: (seq _ _) => [|l ls IH]; constructor=> //; exact: Forall_nil. }
  apply/Forall_map. apply/Forall_forall => lbl _. split; last by [].
  apply/fv_block. constructor; last exact: Forall_nil. exact/fv_clos.
(* Isetfield *)
- move=> n Hd. case: accu Ha => // l _. case: n Hd => [|[|[|n]]] Hd //.
  case: sp Hs => [|[a|ra|?] sp] // /Forall_cons_iff [Hva Hs].
  case E: set_atom => [σ'|] // [<-]. constructor=> //=; try exact: Forall_nil. exact: set_atom_fc Hst Hva E.
(* Icheckint63 *)
- move=> op n Hd. case: sp Hs => [|[y|ra|?] sp] // /Forall_cons_iff [Hy Hs].
  have Hcall : forall g cp, nth_error gd n = Some g ->
      fk (mkState cp (SVal accu :: SVal y :: SRetAddr (Cpos p) :: SVal env :: SExtra extra :: sp) g g 1 σ).
  { move=> g cp Eg. have Hg := gd_fv _ _ Eg.
    constructor=> //=. apply: fi_push => //. apply: fi_push => //. exact: fis_ret. }
  have Hfall : (match nth_error gd n with
                 | Some g => match code_val g with
                             | Some cp => Some (Continue (mkState cp (SVal accu :: SVal y :: SRetAddr (Cpos p) :: SVal env :: SExtra extra :: sp) g g 1 σ))
                             | None => None end
                 | None => None end) = Some (Continue s') -> fk s'.
  { case Eg: nth_error => [g|] //; case: code_val => [cp|] // [<-]; exact: Hcall Eg. }
  by destruct accu; destruct y; try exact: Hfall; try done; case=> <-; constructor=> //; exact: fv_int.
(* Icheckint63g *)
- move=> op n Hd. case Ep: pop_vals => [[ys sp1]|] // Hx.
  case: (pop_vals_inv _ _ _ _ Ep) => Esp _. subst sp. clear Ep.
  move: Hs => /fis_vals [Hys Hs].
  case: imm_ints Hx => [xs|].
  + case: (VMC.Spec.PrimOps.prim_op_eval _ _) => [r0|] // [<-]. constructor=> //=.
    exact: fv_prim.
  + case: ifP => // _. case Eg: nth_error => [g|] //. case: code_val => [cp|] // [<-].
    have Hg := gd_fv _ _ Eg.
    constructor=> //=. apply: fi_push => //. apply/fis_vals. split=> //. exact: fis_ret.
(* Isubstinstance *)
- move=> n Hd. case Eg: nth_error => [g|] //. case Ei: inst_levels => [li|] //.
  case Eu: inst_levels => [lu|] //. case Er: subst_inst_levels => [lr|] // [<-].
  constructor=> //=. have Hg := gd_fv _ _ Eg.
  move: Ha Hg; rw (inst_levels_inv _ _ Ei) (inst_levels_inv _ _ Eu) !fv_inst => Hli Hlu.
  apply/Forall_forall => x Hx0. case: (subst_inst_levels_in _ _ _ _ Er Hx0) => Hx.
  + exact: (proj1 (Forall_forall _ _) Hli _ Hx).
  + exact: (proj1 (Forall_forall _ _) Hlu _ Hx).
(* Istop *)
- done.
Qed.

Lemma fk_step_rel s s' : fk s -> step_rel c gd s (Continue s') -> fk s'.
Proof. move=> Hs H. apply: fk_step Hs _. exact: step_sound. Qed.

Lemma fk_star s s' : fk s -> star c gd s s' -> fk s'.
Proof.
move=> Hs H. elim: H Hs => [s0|s0 s1 s2 Hst _ IH] Hs //.
apply: IH. exact: fk_step_rel Hs Hst.
Qed.

Lemma fk_gstar off s s' : fk s -> gstar (off:=off) c gd s s' -> fk s'.
Proof. move=> Hs /gstar_star. exact: fk_star. Qed.
End step.
End keys.
