(** * The L2 machine creates no foreign value

    [Vforeign k] only appears in patterns of Machine.v: every foreign value
    of a reachable state comes from the initial state or from the global
    data. For a predicate [Q] on the leaves of values (foreign keys and
    locations of cells, [leaves]), [fk Q s] says that the leaves of [accu],
    [env], the stack and the cells at the locations [Q] contains satisfy
    [Q], and that [Q] contains the locations not yet allocated ([fresh]).
    [fk_step], [fk_star], [fk_gstar]: if the leaves of the global data
    satisfy [Q], [fk Q] holds along runs. With [Q := lq P L], this says
    that a set [L] of locations closed in the initial state stays closed,
    extended by the cells allocated, and that the foreign keys reachable
    from it satisfy [P]; [fk_restrict] passes to a closed subset. *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From VMC.Machine Require Import Opcodes Values PrimArray Machine StackCheck CodeBound Dyn.
From VMC.Util Require Import ListsStd.
Import ListNotations.

Open Scope Z_scope.

(** The leaves of a value that the invariant constrains: its foreign
    values and its pointers to cells of the store. *)
Inductive leaf : Type :=
| LForeign (k : nat)
| LRef (l : nat).

Fixpoint leaves (v : value) : list leaf :=
  match v with
  | Vforeign k => [LForeign k]
  | Vref l => [LRef l]
  | Vblock _ fs | Vclos _ _ fs | Vinfix _ fs _ => flat_map leaves fs
  | Varray es d => flat_map leaves es ++ leaves d
  | _ => []
  end.

Section keys.
Context (Q : leaf -> Prop).

Definition fv (v : value) : Prop := Forall Q (leaves v).

Definition fvs (l : list value) : Prop := Forall fv l.

Definition fi (it : stack_item) : Prop := if it is SVal v then fv v else True.

Definition fc (cl : cell) : Prop := fv (cell_atom cl) /\ fvs (cell_args cl).

(** The cells whose locations [Q] contains satisfy [fc]. *)
Definition stok (σ : store) : Prop :=
  forall l cl, Q (LRef l) -> nth_error σ l = Some cl -> fc cl.

(** [Q] contains the locations of the cells still to be allocated. *)
Definition fresh (σ : store) : Prop := forall l, (length σ <= l)%nat -> Q (LRef l).

Record fk (s : state) : Prop := {
  fk_accu : fv (st_accu s);
  fk_env : fv (st_env s);
  fk_stack : Forall fi (st_sp s);
  fk_store : stok (st_store s);
  fk_fresh : fresh (st_store s) }.

(** ** Values *)

Lemma fv_flat fs : Forall Q (flat_map leaves fs) <-> fvs fs.
Proof. exact: Forall_flat_map. Qed.

Lemma fv_block t fs : fv (Vblock t fs) <-> fvs fs.
Proof. exact: fv_flat. Qed.

Lemma fv_clos cp i fs : fv (Vclos cp i fs) <-> fvs fs.
Proof. exact: fv_flat. Qed.

Lemma fv_infix cps fs i : fv (Vinfix cps fs i) <-> fvs fs.
Proof. exact: fv_flat. Qed.

Lemma fv_ref l : fv (Vref l) <-> Q (LRef l).
Proof. split; [by move=> /Forall_cons_iff []|by constructor]. Qed.

Lemma fv_int i : fv (Vint i).
Proof. exact: Forall_nil. Qed.

Lemma fv_array es d : fv (Varray es d) <-> fvs es /\ fv d.
Proof. rw /fv /= Forall_app. by rw -/(fv d) fv_flat. Qed.

Lemma arr_exec_fv op args r : fvs args -> arr_exec op args = Some r -> fv r.
Proof.
apply: arr_exec_pres.
- by move=> es d H1 H2; apply/fv_array.
- by move=> es d /fv_array.
- exact: fv_int.
- by move=> fs /fv_block.
Qed.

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

Lemma sfield_fv σ v n w : stok σ -> fv v -> sfield σ v n = Some w -> fv w.
Proof.
move=> Hσ.
case: v => [k|t fs|cp info fs|cp|cp|k|cps fs j|cps|l|xn|? ?|?] Hv; try exact: field_fv Hv.
move=> /=. case E: nth_error => [cl|] //.
move: (Hσ _ _ (proj1 (fv_ref l) Hv) E) => [Hat Hargs].
case: n => [|[|n]] // => [[<-]|E']; first exact: fv_int.
have H : fvs (cell_atom cl :: cell_args cl) by constructor.
exact: fvs_nth H E'.
Qed.

Lemma accu_args_fv σ v args : stok σ -> fv v -> accu_args σ v = Some args -> fvs args.
Proof.
move=> Hσ. case: v => //= [cp info [|a fs] // /fv_clos /Forall_cons_iff [_ H] [<-] //|l Hl].
case E: nth_error => [cl|] //= [<-]. by case: (Hσ _ _ (proj1 (fv_ref l) Hl) E).
Qed.

Lemma closure_words_fv σ v cp info fs :
  stok σ -> fv v -> closure_words σ v = Some (cp, info, fs) -> fvs fs.
Proof.
move=> Hσ. case: v => //=.
- move=> cp' info' fs' /fv_clos H [_ _ <-]. done.
- move=> l Hl. case E: nth_error => [cl|] //= [_ _ <-].
  case: (Hσ _ _ (proj1 (fv_ref l) Hl) E) => H1 H2. by constructor.
Qed.

Lemma alloc_accu_fv σ cp info fs v σ' :
  stok σ -> fresh σ -> fvs fs -> alloc_accu σ cp info fs = (v, σ') -> fv v /\ stok σ' /\ fresh σ'.
Proof.
move=> Hσ Hf Hfs. rw /alloc_accu. case: fs Hfs => [|a args] /=.
{ move=> H [<- <-]. by split=> //; exact/fv_clos. }
move=> Hfs. case: is_cofix_atom => -[<- <-]; last by split=> //; exact/fv_clos.
split; first exact/fv_ref/Hf. split.
- move=> l cl Hl. case: (Nat.lt_ge_cases l (length σ)) => H.
  + rw nth_error_app1 //. exact: Hσ.
  + rw nth_error_app2 //. case: (l - length σ)%nat => [|[|?]] //= [<-]. exact/Forall_cons_iff.
- move=> l. rw length_app /= => H. apply: Hf. lia.
Qed.

Lemma set_atom_ok σ l a σ' :
  stok σ -> Q (LRef l) -> fv a -> set_atom σ l a = Some σ' -> stok σ' /\ length σ' = length σ.
Proof.
move=> Hσ Hl Ha. rw /set_atom. case E: nth_error => [cl|] // [<-].
have Hlt : (l < length σ)%nat by apply/nth_error_Some; rw E.
have Hfl : length (firstn l σ) = l by rw length_firstn; lia.
change (match σ with [] => [] | _ :: l0 => skipn l l0 end) with (skipn (S l) σ).
split; last by rw length_app length_firstn; cbn [length]; rw length_skipn; lia.
have Eσ : σ = firstn l σ ++ cl :: skipn (S l) σ by rw -(skipn_nth_error_cons _ _ _ E) firstn_skipn.
move=> l' cl' Hl'. case: (Nat.eq_dec l' l) => [->|Hne].
- rw nth_error_app2; first by rw Hfl. rw Hfl Nat.sub_diag /= => -[<-].
  case: (Hσ _ _ Hl E) => _ H2. by split.
- move=> E'. apply: (Hσ l') => //. rw Eσ. move: E'.
  case: (Nat.lt_ge_cases l' l) => H; first by rw !nth_error_app1 ?Hfl.
  rw !nth_error_app2 ?Hfl //. by have -> : (l' - l = S (l' - l - 1))%nat by lia.
Qed.

Lemma cofix_cells_ok σ fl tl lbls :
  stok σ -> fresh σ -> fvs fl ->
  stok (σ ++ map (fun lbl => mkCell (Vblock atom_cofix_tag
           [Vclos (Cpos lbl) closure_info
              (map Vref (seq (length σ) (length lbls)) ++ fl ++ [Vcodes (map Cpos tl)])]) []) lbls) /\
  fresh (σ ++ map (fun lbl => mkCell (Vblock atom_cofix_tag
           [Vclos (Cpos lbl) closure_info
              (map Vref (seq (length σ) (length lbls)) ++ fl ++ [Vcodes (map Cpos tl)])]) []) lbls).
Proof.
move=> Hσ Hf Hfl.
have Henv : fvs (map Vref (seq (length σ) (length lbls)) ++ fl ++ [Vcodes (map Cpos tl)]).
{ apply/Forall_app. split; last by apply/Forall_app; split=> //; constructor=> //; exact: Forall_nil.
  apply/Forall_map/Forall_forall => l /in_seq [H _]. exact/fv_ref/Hf. }
split.
- move=> l cl Hl. case: (Nat.lt_ge_cases l (length σ)) => H.
  + rw nth_error_app1 //. exact: Hσ.
  + rw nth_error_app2 // nth_error_map. case: nth_error => //= lbl [<-].
    split; last exact: Forall_nil. apply/fv_block. constructor; last exact: Forall_nil. exact/fv_clos.
- move=> l. rw length_app => H. apply: Hf. lia.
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
Hypothesis Hgd : fvs gd.

Lemma gd_fv n v : nth_error gd n = Some v -> fv v.
Proof. exact: fvs_nth Hgd. Qed.

Lemma fk_step s s' : fk s -> step c gd s = Some (Continue s') -> fk s'.
Proof.
case: s => pc sp accu env extra σ Hinv. rw /step. cbn [st_pc].
case Hd: decode => [[i p]|] // Hex.
case: (Hinv) => /= Ha He Hs Hst Hfr. clear Hinv.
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
  have [Hv [Hσ' Hf']] := alloc_accu_fv _ _ _ _ _ _ Hst Hfr Hall E3.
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
- move=> nv start tl lbls Hd. case: ifP => // /Nat.ltb_lt Hlt.
  case E: pop_vals => [[fl sp2]|] // [<-].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : Forall fi (if nv is O then sp else SVal accu :: sp) by case: (nv) => [|?] //; exact: fi_push.
  move: Hs1. rw Esp => /fis_vals [Hfvs Hs2].
  have [H1 H2] := cofix_cells_ok _ fl tl lbls Hst Hfr Hfvs.
  constructor=> //=. apply/fv_ref/Hfr. lia.
(* Isetfield *)
- move=> n Hd. case: accu Ha => // l Hl. case: n Hd => [|[|[|n]]] Hd //.
  case: sp Hs => [|[a|ra|?] sp] // /Forall_cons_iff [Hva Hs].
  case E: set_atom => [σ'|] // [<-].
  have [H1 H2] := set_atom_ok _ _ _ _ Hst (proj1 (fv_ref l) Hl) Hva E.
  constructor=> //= l'. rw H2. exact: Hfr.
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
(* Icamlcall *)
- move=> k lbl n Hd. case Ep: pop_vals => [[ys sp1]|] //.
  case: (pop_vals_inv _ _ _ _ Ep) => Esp _. subst sp. clear Ep.
  case: ifP => _; first by case=> <-; constructor.
  case Eg: nth_error => [g|] //; case: g Eg => // op Eg. case: Nat.eqb => //.
  case Er: arr_exec => [r0|] // [<-].
  move: Hs => /fis_vals [Hys Hs].
  constructor=> //=. apply: arr_exec_fv Er. by constructor.
(* Imkparray *)
- move=> Hd. case: accu Ha => // - [] // [|v [|d [|]]] //; case: v => // - [] // es.
  move=> /fv_block /Forall_cons_iff [/fv_block Hes /Forall_cons_iff [Hd' _]] [<-].
  constructor=> //=. exact/fv_array.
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

(** ** Changing the predicate *)

Lemma fk_iff (Q Q' : leaf -> Prop) s : (forall x, Q x <-> Q' x) -> fk Q s -> fk Q' s.
Proof.
move=> H. have Hv v : fv Q v -> fv Q' v by apply: Forall_impl => x /H.
have Hl l : fvs Q l -> fvs Q' l by apply: Forall_impl.
case=> Ha He Hs Hst Hf. constructor.
- exact: Hv.
- exact: Hv.
- apply: Forall_impl Hs. by case=> //= v /Hv.
- move=> l cl /H Hq E. case: (Hst _ _ Hq E) => H1 H2. split; [exact: Hv|exact: Hl].
- move=> l Hn. exact/H/Hf.
Qed.

Lemma fk_conj (Q1 Q2 : leaf -> Prop) s :
  fk Q1 s -> fk Q2 s -> fk (fun x => Q1 x /\ Q2 x) s.
Proof.
have Hv v : fv Q1 v -> fv Q2 v -> fv (fun x => Q1 x /\ Q2 x) v.
{ move=> /Forall_forall H1 /Forall_forall H2. apply/Forall_forall => x Hx. split; [exact: H1|exact: H2]. }
have Hl l : fvs Q1 l -> fvs Q2 l -> fvs (fun x => Q1 x /\ Q2 x) l.
{ move=> /Forall_forall H1 /Forall_forall H2. apply/Forall_forall => x Hx. apply: Hv; [exact: H1|exact: H2]. }
case=> Ha1 He1 Hs1 Hst1 Hf1 [Ha2 He2 Hs2 Hst2 Hf2]. constructor.
- exact: Hv.
- exact: Hv.
- move: Hs1 Hs2 => /Forall_forall Hs1 /Forall_forall Hs2. apply/Forall_forall => it Hit.
  move: (Hs1 _ Hit) (Hs2 _ Hit). by case: it {Hit} => //= v; exact: Hv.
- move=> l cl [Hq1 Hq2] E. case: (Hst1 _ _ Hq1 E) (Hst2 _ _ Hq2 E) => [H1 H1'] [H2 H2'].
  split; [exact: Hv|exact: Hl].
- move=> l Hn. split; [exact: Hf1|exact: Hf2].
Qed.

(** ** Foreign keys and closed sets of locations

    [lq P L]: the foreign keys satisfy [P], the locations are in [L]. For
    [Q := lq P L], [fk Q s] says that [L] is closed in [s] (it holds the
    locations occurring in [accu], [env], the stack and the cells of [L]),
    holds the locations not yet allocated, and that the foreign keys
    occurring there satisfy [P]. *)
Definition lq (P L : nat -> Prop) (x : leaf) : Prop :=
  match x with LForeign k => P k | LRef l => L l end.

Lemma fv_lq P L v :
  fv (lq P L) v <->
  (forall k, In (LForeign k) (leaves v) -> P k) /\ (forall l, In (LRef l) (leaves v) -> L l).
Proof.
rw /fv Forall_forall. split.
- move=> H. split=> [k|l] /H //.
- move=> [H1 H2] [k|l] /=; [exact: H1|exact: H2].
Qed.

(** A closed subset [L'] of [L] that holds the locations not yet
    allocated. *)
Lemma fk_restrict P L L' s :
  (forall l, L' l -> L l) -> fk (lq P L) s -> fk (lq (fun _ => True) L') s -> fk (lq P L') s.
Proof.
move=> HL H1 H2. apply: fk_iff (fk_conj _ _ _ H1 H2). case=> [k|l] /=; [tauto|].
split; [by case|move=> H; split; [exact: HL|exact: H]].
Qed.

(** The whole store. *)
Lemma fresh_all P σ : fresh (lq P (fun _ => True)) σ.
Proof. done. Qed.
