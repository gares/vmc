(** * Instruction boundaries of L2 runs

    The conditions of the C handlers on the code they run (Refine/Progress.v,
    [l2_instr]) hold at the instructions of compiled code, not at arbitrary
    code positions: a reachable [pc] must be the start of an instruction the
    compiler emitted. This file gives the generic argument, for a set [B] of
    code positions ("boundaries", in Compile/Static.v the starts of the
    emitted instructions):

    - [lcheck B na gd c q]: the instruction decoded at [q] sends control only to
      positions of [B] (its successor, its labels, the entries of the closures
      it builds: GRAB's and GRABREC's RESTART, 3 words back), and its operands
      have the signs the C code needs (PUSHACC and PUSHFIELDS at least 1,
      constants and ENSURESTACKCAPACITY non-negative, the SWITCH [sizes] word
      non-negative; GRAB and GRABREC not at position 0; the operand of
      MAKEACCU is below the length [na] of the atom table, which it reads);
    - [binv B s]: [pc], every return address of the stack and the code
      pointer of every closure (in [accu], [env], the stack, and their fields,
      recursively; for a block of mutually recursive closures, every one of
      its functions), and every label saved by MAKESWITCHBLOCK ([Vcode]) or
      CLOSUREREC and CLOSURECOFIX ([Vcodes], the type vector) is in [B] or
      the static [accumulate] code: the conversion test runs the code at
      these labels when it re-enters the machine;
    - [binv_star]: if every position of [B] passes [lcheck], the global data
      satisfies the value part of [binv], and the initial state satisfies
      [binv], every reachable state does.

    The code pointers of [Vretaddr] (return addresses saved by
    MAKESWITCHBLOCK) are not constrained: no L2 instruction jumps to them.
    The values in the cells of the store (the
    cofixpoint accumulators) are constrained as the others ([bi_store]):
    forcing a cofixpoint jumps to the code of the closure in its atom. *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From VMC.Machine Require Import Opcodes Values PrimArray Machine Capacity StackCheck.
From VMC.Util Require Import ListsStd.
Import ListNotations.

Open Scope Z_scope.

Section bound.
Context (B : Z -> bool).
(** The length of the atom table, which MAKEACCU reads. *)
Context (na : nat).

Definition cp_ok (cp : codeptr) : bool :=
  match cp with Cpos q => B q | Caccumulate => true end.

Fixpoint vb (v : value) : bool :=
  match v with
  | Vblock _ fs => forallb vb fs
  | Vclos cp _ fs => cp_ok cp && forallb vb fs
  | Vinfix cps fs _ => forallb cp_ok cps && forallb vb fs
  | Vcode cp => cp_ok cp
  | Vcodes cps => forallb cp_ok cps
  | Varray es d => forallb vb es && vb d
  | _ => true
  end.

Definition ib (it : stack_item) : bool :=
  match it with SVal v => vb v | SRetAddr cp => cp_ok cp | SExtra _ => true end.

Definition cb (cl : cell) : bool := vb (cell_atom cl) && forallb vb (cell_args cl).

Record binv (s : state) : Prop := {
  bi_pc : cp_ok (st_pc s);
  bi_accu : vb (st_accu s);
  bi_env : vb (st_env s);
  bi_stack : forallb ib (st_sp s);
  bi_store : forallb cb (st_store s) }.

Lemma cp_ok_pos l : forallb cp_ok (map Cpos l) = forallb B l.
Proof. by elim: l => //= q l ->. Qed.

(** The global datum MAKESWITCHBLOCK reads as a switch annotation is not a
    pointer into a block of mutually recursive closures (other global
    data, the values of the constants, may be). *)
Definition annot_ok (gd : list value) (an : nat) : Prop :=
  forall a, nth_error gd an = Some a -> forall cps env j, a <> Vinfix cps env j.

(** The local check of the instruction at [q]. *)
Definition lcheck (gd : list value) (c : code) (q : Z) : Prop :=
  match decode c (Cpos q) with
  | None => True
  | Some (i, p') =>
    match i with
    | Iapply _ | Iappterm _ _ | Ireturn _ | Iaccumulate | Istop => True
    | Imakeaccu n => (n < na)%nat
    | Ipushacc n | Ipushfields n => (1 <= n)%nat /\ B p'
    | Iclosure _ lbl => B p' /\ B lbl
    | Ipush_retaddr ra => B p' /\ B ra
    | Igrab _ => 1 <= q /\ B p' /\ B (p' - 3)
    | Igrabneg _ => 1 <= q /\ B p'
    | Iswitch nc nb =>
        0 <= nc /\ 0 <= nb /\ (forall w, fetch c (q + 1) = Some w -> 0 <= w) /\
        forall j ofs, 0 <= j < nc + nb -> fetch c (p' + j) = Some ofs -> B (p' + ofs)
    | Ibranch lbl => B lbl
    | Icamlcall _ lbl _ => B p' /\ B lbl
    | Iclosurerec _ _ tl lbls | Iclosurecofix _ _ tl lbls => B p' /\ forallb B tl /\ forallb B lbls
    | Imakeswitchblock tl sl an _ => B p' /\ B tl /\ B sl /\ annot_ok gd an
    | Igrabrec n => 1 <= q /\ B p' /\ B (p' + 1) /\ (n <> 0%nat -> B (p' - 3))
    | Iconst n | Ipushconst n | Iensurestackcapacity n => 0 <= n /\ B p'
    | _ => B p'
    end
  end.

(** ** Values *)

Lemma ibs_vals vs sp : forallb ib (map SVal vs ++ sp) = forallb vb vs && forallb ib sp.
Proof. elim: vs => //= v vs ->. by rw andbA. Qed.

Lemma ibs_skipn n sp : forallb ib sp -> forallb ib (skipn n sp).
Proof. elim: n sp => [|n IH] [|it sp] //= /andP [_ H]. exact: IH. Qed.

Lemma nth_val_vb sp n v : forallb ib sp -> nth_val sp n = Some v -> vb v.
Proof.
rw /nth_val => /forallb_forall H. case E: nth_error => [[w| |]|] // [<-].
exact: (H _ (nth_error_In _ _ E)).
Qed.

Lemma field_vb v n w : vb v -> field v n = Some w -> vb w.
Proof.
case: v => //= [t fs|cp info fs|cps fs j] H.
- move=> E. exact: (proj1 (forallb_forall _ _) H _ (nth_error_In _ _ E)).
- case: n => [|[|n]] //= => [[<-]//|E]. move: H => /andP [_ /forallb_forall H].
  exact: (H _ (nth_error_In _ _ E)).
- rw /rec_field. case: ifP => _; first by case: ifP => // _ [<-].
  move: H => /andP [_ /forallb_forall H] E. exact: (H _ (nth_error_In _ _ E)).
Qed.

Lemma offset_closure_vb v ofs w : vb v -> offset_closure v ofs = Some w -> vb w.
Proof.
rw /offset_closure. case: ifP => _; first by case: v => //= > H [<-].
case: v => //= cps fs i H. case: ifP => // _ [<-]. done.
Qed.

Lemma fields_from_vb v k n vs : vb v -> fields_from v k n = Some vs -> forallb vb vs.
Proof.
move=> Hv. elim: n k vs => [|n IH] k vs /=; first by case=> <-.
case E: field => [w|] //. case E': fields_from => [ws|] // [<-] /=.
rw (field_vb _ _ _ Hv E). exact: IH E'.
Qed.

Lemma code_val_vb v cp : vb v -> code_val v = Some cp -> cp_ok cp.
Proof.
case: v => //= [cp' info fs /andP [H _] [<-] //|cps fs i /andP [/forallb_forall H _] E|l _ [<-] //].
exact: (H _ (nth_error_In _ _ E)).
Qed.

Lemma slice_vb sp k n ws : forallb ib sp -> slice sp k n = Some ws -> forallb vb (map item_value ws).
Proof.
rw /slice => /(ibs_skipn k) H. case: Nat.eqb => // [[<-]].
move: (skipn k sp) H => l. elim: n l => [|n IH] [|it l] //= /andP [Hi Hl].
rw (IH _ Hl) andbT. by case: it Hi.
Qed.

Lemma saved_stack_vb a sp sz v : forallb ib sp -> saved_stack a sp sz = Some v -> vb v.
Proof.
move=> Hs. case: sz => [|sz] /=; first by case=> <-.
case: is_tailrec_switch => [b|] //. case E: slice => [ws|] // [<-] /=. exact: slice_vb E.
Qed.

Lemma pop_frame_vb sp ra e x sp' :
  pop_frame sp = Some (ra, e, x, sp') -> forallb ib sp ->
  cp_ok ra /\ vb e /\ forallb ib sp'.
Proof. move=> /pop_frame_inv -> /= /andP [Hra /andP [He Hs]]. done. Qed.

Lemma sfield_vb σ v n w : forallb cb σ -> vb v -> sfield σ v n = Some w -> vb w.
Proof.
move=> /forallb_forall Hσ.
case: v => [k|t fs|cp info fs|cp|cp|k|cps fs j|cps|l|xn|? ?|?] Hv; try exact: field_vb Hv.
move=> /=. case E: nth_error => [cl|] //.
move: (Hσ _ (nth_error_In _ _ E)) => /andP [Hat Hargs].
case: n => [|[|n]] // => [[<-]//|E'].
have /forallb_forall H : forallb vb (cell_atom cl :: cell_args cl) by rw /= Hat Hargs.
exact: (H _ (nth_error_In _ _ E')).
Qed.

Lemma accu_args_vb σ v args : forallb cb σ -> vb v -> accu_args σ v = Some args -> forallb vb args.
Proof.
move=> /forallb_forall Hσ. case: v => //= [cp info [|a fs] // /andP [_ /andP [_ H]] [<-] //|l _].
case E: nth_error => [cl|] //= [<-]. by move: (Hσ _ (nth_error_In _ _ E)) => /andP [].
Qed.

Lemma closure_words_vb σ v cp info fs :
  forallb cb σ -> vb v -> closure_words σ v = Some (cp, info, fs) -> cp_ok cp /\ forallb vb fs.
Proof.
move=> /forallb_forall Hσ. case: v => //=.
- move=> cp' info' fs' H [E1 _ E2]. subst cp' fs'. by move: H => /andP [].
- move=> l _. case E: nth_error => [cl|] //= [E1 _ E2]. subst cp fs.
  move: (Hσ _ (nth_error_In _ _ E)) => /andP [H1 H2]. by rw /= H1 H2.
Qed.

Lemma alloc_accu_vb σ cp info fs v σ' :
  forallb cb σ -> cp_ok cp -> forallb vb fs -> alloc_accu σ cp info fs = (v, σ') ->
  vb v /\ forallb cb σ'.
Proof.
move=> Hσ Hcp Hfs. rw /alloc_accu. case: fs Hfs => [|a args] /=; first by move=> _ [<- <-]; rw /= Hcp.
move=> /andP [Ha Hargs]. case: is_cofix_atom => -[<- <-] /=; last by rw Hcp Ha Hargs.
by rw forallb_app Hσ /= /cb /= Ha Hargs.
Qed.

Lemma set_atom_cb σ l a σ' : forallb cb σ -> vb a -> set_atom σ l a = Some σ' -> forallb cb σ'.
Proof.
move=> Hσ Ha. rw /set_atom. case E: nth_error => [cl|] // [<-].
move: Hσ. rw -{1}(firstn_skipn l σ) (skipn_nth_error_cons _ _ _ E).
rw !forallb_app /= /cb /= => /andP [-> /andP [/andP [_ ->] ->]]. by rw Ha.
Qed.

(** The two counts of a decoded SWITCH are non-negative. *)
Lemma decode_switch_nonneg c q nc nb p :
  decode c (Cpos q) = Some (Iswitch nc nb, p) -> 0 <= nc /\ 0 <= nb.
Proof.
rw /decode. case: fetch => [w|] //=. case: opcode_of_word => [o|] //=.
destruct o; cbn iota beta zeta;
  repeat match goal with
         | |- context [fetch_count ?c ?q] => destruct (fetch_count c q); cbn iota beta zeta
         | |- context [fetch_labels ?c ?o ?k ?n] => destruct (fetch_labels c o k n); cbn iota beta zeta
         | |- context [fetch ?c ?q] => destruct (fetch c q); cbn iota beta zeta
         | |- context [grab_instr ?w] => rw /grab_instr; destruct (Z.ltb w 0)
         | |- context [if ?b then _ else _] => destruct b
         end;
  move=> H; try discriminate H; case: H => <- <- _.
have Hm : 0 <= z mod 2 ^ 32 by apply: (proj1 (Z.mod_pos_bound _ _ _)); lia.
split; [exact/Z.shiftr_nonneg | apply/Z.land_nonneg; by left].
Qed.

(** The result of an OCaml call on arrays has no code pointer that its
    arguments do not have. *)
Lemma arr_exec_vb op args r : forallb vb args -> arr_exec op args = Some r -> vb r.
Proof.
move=> /forallb_forall H. apply: (arr_exec_pres (fun v => vb v)).
- by move=> es d /Forall_forall Hes Hd /=; rw Hd andbT; apply/forallb_forall.
- by move=> es d /= /andP [/forallb_forall Hes Hd]; split => //; apply/Forall_forall.
- by [].
- by move=> fs /= /forallb_forall Hfs; apply/Forall_forall.
- exact/Forall_forall.
Qed.

(** ** One step *)

Section step.
Context (c : code) (gd : list value).
Hypothesis Hc : forall q, B q -> lcheck gd c q.
Hypothesis Hgd : forallb vb gd.

Lemma binv_accumulate pc p0 sp accu env extra σ s' :
  binv (mkState pc sp accu env extra σ) ->
  exec c gd Iaccumulate p0 (mkState pc sp accu env extra σ) = Some (Continue s') -> binv s'.
Proof.
move=> [/= Hpc Ha He Hs Hst].
case E0: closure_words => [[[cp info] fs]|] //.
case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] //.
case E3: alloc_accu => [v σ'] [<-].
case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
move: Hs. rw ibs_vals => /andP [Hargs Hs].
case: (pop_frame_vb _ _ _ _ _ E2 Hs) => Hra [Hve Hs2].
have [Hcp Hfs] := closure_words_vb _ _ _ _ _ Hst He E0.
have Hall : forallb vb (fs ++ args) by rw forallb_app Hfs Hargs.
have [Hv Hσ'] := alloc_accu_vb _ _ _ _ _ _ Hst Hcp Hall E3.
by constructor.
Qed.

(** MAKESWITCHBLOCK and PROJ forcing a cofixpoint. *)
Lemma binv_force q ra sp accu env extra σ atom f cp args :
  binv (mkState (Cpos q) sp accu env extra σ) -> B ra ->
  sfield σ accu 2 = Some atom -> field atom 0 = Some f -> code_val f = Some cp ->
  accu_args σ accu = Some args ->
  binv (mkState cp (SVal accu :: map SVal args ++ frame (Cpos ra) env extra ++ sp)
          accu f (length args) σ).
Proof.
move=> [/= _ Ha He Hs Hst] Hra E1 Ef Ec Eargs.
have Hf : vb f := field_vb _ _ _ (sfield_vb _ _ _ _ Hst Ha E1) Ef.
constructor=> //=; first exact: code_val_vb Hf Ec.
by rw Ha ibs_vals (accu_args_vb _ _ _ Hst Ha Eargs) /= Hra He Hs.
Qed.

Lemma binv_closurecofix q p sp accu env extra σ nvars start typlbls lbls s' :
  binv (mkState (Cpos q) sp accu env extra σ) ->
  B p /\ forallb B typlbls /\ forallb B lbls ->
  exec c gd (Iclosurecofix nvars start typlbls lbls) p (mkState (Cpos q) sp accu env extra σ)
    = Some (Continue s') ->
  binv s'.
Proof.
move=> [/= _ Ha He Hs Hst] [Hok [Htl Hlbl]]. case: ifP => // _.
case E: pop_vals => [[fvs sp2]|] // [<-].
have [Esp _] := pop_vals_inv _ _ _ _ E.
have Hs1 : forallb ib (if nvars is O then sp else SVal accu :: sp) by case: (nvars) => //=; rw Ha Hs.
move: Hs1. rw Esp ibs_vals => /andP [Hfvs Hs2].
constructor=> //=. rw forallb_app Hst /=.
move: (seq _ _) => ls.
have Henv : forallb vb (map Vref ls ++ fvs ++ [Vcodes (map Cpos typlbls)]).
{ rw !forallb_app Hfvs /= andbT cp_ok_pos Htl andbT. by elim: ls. }
elim: (lbls) Hlbl => //= l lbls' IH /andP [Hl /IH ->]. by rw /cb /= Hl Henv.
Qed.

Lemma binv_setfield q p sp accu env extra σ n s' :
  binv (mkState (Cpos q) sp accu env extra σ) -> B p ->
  exec c gd (Isetfield n) p (mkState (Cpos q) sp accu env extra σ) = Some (Continue s') ->
  binv s'.
Proof.
move=> [/= _ Ha He Hs Hst] Hp.
case: accu Ha => // l _. case: n => [|[|[|n]]] //. case: sp Hs => [|[a|ra|?] sp] //= /andP [Hva Hs].
case E: set_atom => [σ'|] // [<-]. constructor=> //=. exact: set_atom_cb Hst Hva E.
Qed.

Lemma gd_vb n v : nth_error gd n = Some v -> vb v.
Proof. move=> E. exact: (proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E)). Qed.

Lemma binv_step s s' : binv s -> step c gd s = Some (Continue s') -> binv s'.
Proof.
case: s => pc sp accu env extra σ Hinv. rw /step. cbn [st_pc].
case Hd: decode => [[i p]|] // Hex.
case: (Hinv) => /= Hpc Ha He Hs Hst.
case: pc Hinv Hd Hex Hpc => [q|] Hinv Hd Hex Hpc; last first.
{ move: Hd => /= [Ei Ep]; subst i p. exact: binv_accumulate Hinv Hex. }
have := Hc _ Hpc. rw /lcheck Hd => Hok.
clear Hinv.
case: i Hd Hex Hok => /=.
(* Iacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] Hok.
  constructor=> //=. exact: nth_val_vb Hs E.
(* Ipush *)
- move=> Hd [<-] Hok. constructor=> //=. by rw Ha Hs.
(* Ipushacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] [_ Hok].
  have Hs' : forallb ib (SVal accu :: sp) by rw /= Ha Hs.
  constructor=> //=. exact: nth_val_vb Hs' E.
(* Ipushaccmany *)
- move=> first [|size] Hd //.
  case E1: pushaccmany_fill => [sp'|] //. case E2: nth_val => [v|] // [<-] Hok.
  have Hs1 : forallb ib (SVal accu :: sp) by rw /= Ha Hs.
  have HP : Forall (fun it => ib it) (firstn (S first) (SVal accu :: sp)).
  { apply/Forall_forall => it Hin. apply: (proj1 (forallb_forall _ _) Hs1).
    rw -(firstn_skipn (S first) (SVal accu :: sp)). apply: in_or_app. by left. }
  case: (fill_inv _ _ _ _ _ E1 HP) => nw [Esp' [_ Hnw]]. subst sp'.
  have Hs' : forallb ib (nw ++ SVal accu :: sp).
  { rw forallb_app Hs1 andbT. by apply/forallb_forall => it /(proj1 (Forall_forall _ _) Hnw). }
  constructor=> //=. exact: nth_val_vb Hs' E2.
(* Ipop *)
- move=> n Hd. case E: drop => [sp1|] // [<-] Hok.
  case: (drop_inv _ _ _ E) => -> _. constructor=> //=. exact: ibs_skipn.
(* Ienvacc *)
- move=> n Hd. case E: field => [v|] // [<-] Hok. constructor=> //=. exact: field_vb He E.
(* Ipushenvacc *)
- move=> n Hd. case E: field => [v|] // [<-] Hok.
  constructor=> //=; [exact: field_vb He E|by rw Ha Hs].
(* Ipushenvaccmany *)
- move=> first [|size] Hd //.
  case E1: field => [v|] //. case E2: fields_from => [vs|] // [<-] Hok.
  constructor=> //=; first exact: field_vb He E1.
  by rw ibs_vals (fields_from_vb _ _ _ _ He E2) /= Ha Hs.
(* Ipush_retaddr *)
- move=> ra Hd [<-] [Hok1 Hok2]. constructor=> //=. by rw Hok2 He Hs.
(* Iapply *)
- move=> [|n] Hd //. case E: code_val => [cp|] // [<-] _.
  constructor=> //=. exact: code_val_vb Ha E.
(* Iapply_short *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E: code_val => [cp|] // [<-] Hok.
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hs. rw ibs_vals => /andP [Hargs Hs].
  constructor=> //=; first exact: code_val_vb Ha E.
  by rw ibs_vals Hargs /= Hok He Hs.
(* Iappterm *)
- move=> [|n] slot Hd //. case: (Nat.leb_spec (S n) slot) => // Hn.
  case E1: pop_vals => [[args sp1]|] //. case E2: drop => [sp2|] //. case E: code_val => [cp|] // [<-] _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp. case: (drop_inv _ _ _ E2) => -> _.
  move: Hs. rw ibs_vals => /andP [Hargs Hs].
  constructor=> //=; first exact: code_val_vb Ha E.
  by rw ibs_vals Hargs (ibs_skipn _ _ Hs).
(* Ireturn *)
- move=> n Hd. case E1: drop => [sp1|] //. case: (drop_inv _ _ _ E1) => Esp1 _. subst sp1.
  have Hs1 := ibs_skipn n _ Hs. case: extra => [|e].
  + case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-] _.
    case: (pop_frame_vb _ _ _ _ _ E2 Hs1) => Hra [Hve Hs2]. by constructor.
  + case E: code_val => [cp|] // [<-] _. constructor=> //=. exact: code_val_vb Ha E.
(* Irestart *)
- move=> Hd. case: env He => //= cp info [|e args] He //= [<-] Hok.
  move: He => /andP [_ /andP [He Hargs]].
  constructor=> //=. by rw ibs_vals Hs andbT.
(* Igrab *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case=> <- [_ [Hok _]]. by constructor.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> [_ [_ Hok3]].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hs. rw ibs_vals => /andP [Hargs Hs].
    case: (pop_frame_vb _ _ _ _ _ E2 Hs) => Hra [Hve Hs2].
    constructor=> //=. by rw Hok3 He Hargs.
(* Igrabneg *)
- move=> n Hd [<-] [_ Hok]. by constructor.
(* Iclosure *)
- move=> nv lbl Hd. case E: pop_vals => [[fvs sp2]|] // [<-] [Hok Hlbl].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb ib (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  move: Hs1. rw Esp ibs_vals => /andP [Hfvs Hs2].
  constructor=> //=. by rw Hlbl Hfvs.
(* Imakeblock *)
- move=> [|k] tag Hd; case: andb => //.
  + case=> <- Hok. by constructor.
  + case E: pop_vals => [[fs sp1]|] // [<-] Hok.
    case: (pop_vals_inv _ _ _ _ E) => Esp _. subst sp.
    move: Hs. rw ibs_vals => /andP [Hfs Hs].
    constructor=> //=. by rw Ha Hfs.
(* Iswitch *)
- move=> nc nb Hd Hx [Hnc [Hnb [_ Hok]]].
  case: (exec_switch c gd nc nb p (mkState (Cpos q) sp accu env extra σ) s' Hnc Hnb Hx) => idx [ofs [Hi [Eo ->]]].
  constructor=> //=. exact: Hok Hi Eo.
(* Ipushfields *)
- move=> n Hd. case E: fields_from => [vs|] // [<-] [_ Hok].
  constructor=> //=. by rw ibs_vals (fields_from_vb _ _ _ _ Ha E) Hs.
(* Igetfield *)
- move=> n Hd. case E: sfield => [v|] // [<-] Hok. constructor=> //=. exact: sfield_vb Hst Ha E.
(* Iensurestackcapacity *)
- move=> sz Hd [<-] [_ Hok]. by constructor.
(* Iconst *)
- move=> n Hd [<-] [_ Hok]. by constructor.
(* Ipushconst *)
- move=> n Hd [<-] [_ Hok]. constructor=> //=. by rw Ha Hs.
(* Igetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] Hok. constructor=> //=. exact: gd_vb E.
(* Ipushgetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] Hok.
  constructor=> //=; [exact: gd_vb E|by rw Ha Hs].
(* Iaccumulate *)
- move=> Hd Hx _.
  have Hinv0 : binv (mkState (Cpos q) sp accu env extra σ) by split.
  exact: binv_accumulate Hinv0 Hx.
(* Imakeswitchblock *)
- move=> typlbl swlbl annot sz Hd. case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
  have Hinv0 : binv (mkState (Cpos q) sp accu env extra σ) by split.
  case: ifP => _.
  { case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
    move=> [<-] [_ [_ [Hsl _]]]. exact: binv_force Hinv0 Hsl E1 Ef Ec Eargs. }
  case: ifP => _.
  { case Ef: field => [res|] // [<-] [_ [_ [Hsl _]]]. constructor=> //=.
    exact: field_vb (sfield_vb _ _ _ _ Hst Ha E1) Ef. }
  case E3: nth_error => [a|] //. case E4: saved_stack => [sv|] // [<-] [Hok [Htl [Hsl _]]].
  constructor=> //=. by rw Ha Htl Hsl (gd_vb _ _ E3) He (saved_stack_vb _ _ _ _ Hs E4).
(* Ibranch *)
- move=> lbl Hd [<-] Hok. by constructor.
(* Imakeaccu *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-] _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hs. rw ibs_vals => /andP [Hargs Hs].
  case: (pop_frame_vb _ _ _ _ _ E2 Hs) => Hra [Hve Hs2].
  constructor=> //=; by rw Hargs.
(* Iproj *)
- move=> n Hd. have Eq := decode_proj _ _ _ _ Hd. case: ifP => _.
  have Hinv0 : binv (mkState (Cpos q) sp accu env extra σ) by split.
  + case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
    case: ifP => _.
    { case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
      move=> [<-] _. rw Eq. exact: binv_force Hinv0 Hpc E1 Ef Ec Eargs. }
    case: ifP => _.
    { case Ef: field => [res|] // [<-] _. constructor=> //=; first by rw Eq.
      exact: field_vb (sfield_vb _ _ _ _ Hst Ha E1) Ef. }
    move=> -[<-] Hok. constructor=> //=. by rw Ha.
  + case E: field => [v|] // [<-] Hok. constructor=> //=. exact: field_vb Ha E.
(* Iclosurerec *)
- move=> nv start tl lbls Hd. case: ifP => // _.
  case E: pop_vals => [[fvs sp2]|] // [<-] [Hok [Htl Hlbl]].
  have [Esp _] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb ib (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  move: Hs1. rw Esp ibs_vals => /andP [Hfvs Hs2].
  constructor=> //=. apply/andP; split; first by elim: (lbls) Hlbl => //= l ls IH /andP [-> /IH].
  by rw forallb_app Hfvs /= cp_ok_pos Htl.
(* Igrabrec *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case E1: nth_val => [v|] //. have Hv : vb v := nth_val_vb _ _ _ Hs E1. case: is_accu.
    * case E2: pop_vals => [[args sp1]|] //. case E3: pop_vals => [[w sp2]|] //.
      case E4: pop_vals => [[rest sp3]|] //. case E5: pop_frame => [[[[ra e] x] sp4]|] // [<-].
      move=> [_ [Hok _]].
      case: (pop_vals_inv _ _ _ _ E2) => Esp _. case: (pop_vals_inv _ _ _ _ E3) => Esp1 _.
      case: (pop_vals_inv _ _ _ _ E4) => Esp2 _. subst sp sp1 sp2.
      move: Hs. rw !ibs_vals => /andP [Hargs /andP [_ /andP [Hrest Hs]]].
      case: (pop_frame_vb _ _ _ _ _ E5 Hs) => Hra [Hve Hs2].
      constructor=> //=. by rw Hv Hok He Hargs Hrest.
    * case E2: field => [info|] //. case: info E2 => // ofs E2. case E3: offset_closure => [env'|] // [<-].
      move=> [_ [_ [Hok _]]].
      constructor=> //=. exact: offset_closure_vb He E3.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> [_ [_ [_ Hok]]].
    have {}Hok : B (p - 3) by apply: Hok; lia.
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hs. rw ibs_vals => /andP [Hargs Hs].
    case: (pop_frame_vb _ _ _ _ _ E2 Hs) => Hra [Hve Hs2].
    constructor=> //=. by rw Hok He Hargs.
(* Ioffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] Hok.
  constructor=> //=. exact: offset_closure_vb He E.
(* Ipushoffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] Hok.
  constructor=> //=; [exact: offset_closure_vb He E|by rw Ha Hs].
(* Iclosurecofix *)
- move=> nv start tl lbls Hd Hx Hok.
  have Hinv0 : binv (mkState (Cpos q) sp accu env extra σ) by split.
  exact: binv_closurecofix Hinv0 Hok Hx.
(* Isetfield *)
- move=> n Hd Hx Hok.
  have Hinv0 : binv (mkState (Cpos q) sp accu env extra σ) by split.
  exact: binv_setfield Hinv0 Hok Hx.
(* Icheckint63 *)
- move=> op n Hd. case: sp Hs => [|[y|ra|?] sp] //= Hs.
  move: Hs => /andP [Hy Hs].
  have Hcall : forall g cp, nth_error gd n = Some g -> code_val g = Some cp -> B p ->
      binv (mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp) g g 1 σ).
  { move=> g cp Eg Ec Hok. have Hg := gd_vb _ _ Eg.
    constructor=> //=; first exact: code_val_vb Hg Ec.
    by rw Ha Hy Hok He Hs. }
  have Hfall : (match nth_error gd n with
                 | Some g => match code_val g with
                             | Some cp => Some (Continue (mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp) g g 1 σ))
                             | None => None end
                 | None => None end) = Some (Continue s') -> B p -> binv s'.
  { case Eg: nth_error => [g|] //; case Ec: code_val => [cp|] // [<-] Hok; exact: Hcall Eg Ec Hok. }
  (* a foreign argument: stuck *)
  by destruct accu; destruct y; try exact: Hfall; try done; case=> <- Hok; constructor.
(* Icheckint63g: the result (an immediate or a block of immediates) has
   no code pointer; the call of the constant pushes a frame for [p] *)
- move=> op n Hd. case Ep: pop_vals => [[ys sp1]|] // Hx Hok.
  case: (pop_vals_inv _ _ _ _ Ep) => Esp _. subst sp. clear Ep.
  move: Hs. rw ibs_vals => /andP [Hys Hs].
  case: imm_ints Hx => [xs|].
  + case: (VMC.Spec.PrimOps.prim_op_eval _ _) => [r0|] // [<-]. constructor=> //=.
    by case: (r0) => //= [[]|[]].
  + case: ifP => // _. case Eg: nth_error => [g|] //. case Ec: code_val => [cp|] // [<-].
    have Hg := gd_vb _ _ Eg.
    constructor=> //=; first exact: code_val_vb Hg Ec.
    by rw Ha ibs_vals Hys /= Hok He Hs.
(* Isubstinstance: the new instance holds levels of [accu] and of the
   global data *)
- move=> n Hd. case Eg: nth_error => [g|] //. case Ei: inst_levels => [li|] //.
  case Eu: inst_levels => [lu|] //. case Er: subst_inst_levels => [lr|] // [<-] Hok.
  constructor=> //=. have Hg := gd_vb _ _ Eg.
  move: Ha Hg; rw (inst_levels_inv _ _ Ei) (inst_levels_inv _ _ Eu) /= !andbT => Hli Hlu.
  apply/forallb_forall => x /(subst_inst_levels_in _ _ _ _ Er) [] Hx.
  + exact: (proj1 (forallb_forall _ _) Hli _ Hx).
  + exact: (proj1 (forallb_forall _ _) Hlu _ Hx).
(* Icamlcall: the jump keeps the state; the result of the call is made of
   the arguments and of integers *)
- move=> k lbl n Hd. case Ep: pop_vals => [[ys sp1]|] //.
  case: (pop_vals_inv _ _ _ _ Ep) => Esp _. subst sp. clear Ep.
  case: ifP => _.
  + by case=> <- [_ Hl]; constructor=> //=; rw Ha.
  + case Eg: nth_error => [g|] //; case: g Eg => // op Eg. case: Nat.eqb => //.
    case Er: arr_exec => [r0|] // [<-] [Hok _].
    move: Hs. rw ibs_vals => /andP [Hys Hs].
    constructor=> //=. apply: arr_exec_vb Er. by rw /= Ha Hys.
(* Imkparray *)
- move=> Hd Hx Hok.
  case: accu Ha Hx => // - [] // [|v [|d [|]]] //=; case: v => // - [] // es.
  rw !andbT => /andP [Hes Hd'] [<-]. constructor=> //=.
  by move: Hes => /= ->; rw Hd'.
(* Istop *)
- done.
Qed.

Lemma binv_star s s' : binv s -> star c gd s s' -> binv s'.
Proof.
move=> Hs H. elim: H Hs => [s0|s0 s1 s2 Hst _ IH] Hs //.
apply: IH. apply: binv_step Hs _. exact: step_sound.
Qed.
End step.
End bound.

(** ** Initial states

    A state whose values hold no code pointer but [accumulate] (no
    closure into the code, no return address into the code), started at
    a position of [B], satisfies [binv B]. *)
Definition nocode (s : state) : Prop :=
  vb (fun _ => false) (st_accu s) /\ vb (fun _ => false) (st_env s) /\
  forallb (ib (fun _ => false)) (st_sp s) /\
  forallb (cb (fun _ => false)) (st_store s).

Lemma vbs_mono (B : Z -> bool) fs :
  list_all value (fun v => vb (fun _ => false) v -> vb B v) fs ->
  forallb (vb (fun _ => false)) fs -> forallb (vb B) fs.
Proof.
elim: fs => [|v fs IHf] Hall Hf //=. inversion Hall as [|? Hv ? Hr]; subst.
move: Hf => /= /andP [H1 H2]. by rw (Hv H1) (IHf Hr H2).
Qed.

Lemma vb_mono (B : Z -> bool) v : vb (fun _ => false) v -> vb B v.
Proof.
have Hcps cps : forallb (cp_ok (fun _ => false)) cps -> forallb (cp_ok B) cps.
  by elim: cps => [|[q|] cps IHc] //= /IHc ->.
elim/value_ind: v => //=.
- move=> t fs IH. exact: vbs_mono.
- move=> [q|] info fs IH //= H. exact: vbs_mono.
- by case.
- move=> cps fs IH i /andP [Hc H]. apply/andP. split; last exact: vbs_mono.
  exact: Hcps.
- move=> es IH d IHd /andP [H1 H2]. by rw (vbs_mono _ _ IH H1) (IHd H2).
Qed.

(** A value with no pointer into the code passes the stack check. *)
Lemma v_ok_nocode T v : vb (fun _ => false) v -> v_ok T v.
Proof.
have Hl fs : list_all value (fun v => vb (fun _ => false) v -> v_ok T v) fs ->
    forallb (vb (fun _ => false)) fs -> forallb (v_ok T) fs.
{ by elim=> {fs} [|w Hw fs _ IH] //= /andP [/Hw -> /IH ->]. }
elim/value_ind: v => //=.
- by move=> [q|] info fs IH //=; exact: Hl _ IH.
- move=> cps fs IH i /andP [Hc H]; apply/andP; split; last exact: Hl _ IH H.
  by elim: cps Hc => [|[q|] cps IHc] //=.
- by move=> es IH d IHd /andP [H1 H2]; rw (Hl _ IH H1) (IHd H2).
Qed.

Lemma cb_mono (B : Z -> bool) cl : cb (fun _ => false) cl -> cb B cl.
Proof.
rw /cb => /andP [/(vb_mono B) -> /=].
by elim: (cell_args cl) => //= v vs IHv /andP [/(vb_mono B) -> /IHv ->].
Qed.

Lemma binv_nocode (B : Z -> bool) s q : nocode s -> st_pc s = Cpos q -> B q -> binv B s.
Proof.
case: s => pc sp accu env extra σ [/= Ha [He [Hs Hst]]] -> Hq. constructor=> //=.
- exact: vb_mono.
- exact: vb_mono.
- elim: sp Hs => [|[v|[q'|]|?] sp IH] /=; [by move=> *| |by []|by move=> /IH ->|by move=> /IH ->].
  move=> /andP [H1 /IH ->]. by rw (vb_mono B v H1).
- elim: σ Hst => [|cl σ IH] //= /andP [/(cb_mono B) -> /IH ->] //.
Qed.

(** ** Re-entries

    The conversion test re-enters the machine at a code pointer it read in
    a value, with a stack of values and return addresses: if every
    position of [B] is an entry of the stack table, a state whose code
    pointers are in [B] and with [stack_threshold] free words above its
    stack satisfies the invariant of the stack check. *)
Section entries.
Context (B : Z -> bool) (T : table).
Hypothesis HB : forall q, B q -> entry_ok T q.

Lemma code_ok_of_cp cp : cp_ok B cp -> code_ok T cp.
Proof. case: cp => //=. Qed.

Lemma v_ok_of_vb v : vb B v -> v_ok T v.
Proof.
have Hl fs : list_all value (fun v => vb B v -> v_ok T v) fs -> forallb (vb B) fs -> forallb (v_ok T) fs.
{ by elim=> {fs} [|w Hw fs _ IH] //= /andP [/Hw -> /IH ->]. }
have Hc cps : forallb (cp_ok B) cps -> forallb (code_ok T) cps.
{ by elim: cps => //= cp cps IH /andP [/code_ok_of_cp -> /IH]. }
elim/value_ind: v => //=.
- move=> cp info fs IH /andP [/code_ok_of_cp -> H]. exact: Hl _ IH H.
- move=> cps fs IH i /andP [/Hc -> H]. exact: Hl _ IH H.
- by move=> es IH d IHd /andP [H1 H2]; rw (Hl _ IH H1) (IHd H2).
Qed.

Lemma item_ok_of_ib it : ib B it -> item_ok T it.
Proof. case: it => //= v. exact: v_ok_of_vb. Qed.

Lemma cell_ok_of_cb cl : cb B cl -> cell_ok T cl.
Proof. by rw /cb /cell_ok => /andP [/v_ok_of_vb -> /=]; elim: (cell_args cl) => //= v vs IH /andP [/v_ok_of_vb -> /IH]. Qed.

Lemma frames_ok_entries sp c :
  forallb (ib B) sp -> (length sp + stack_threshold <= c)%nat -> frames_ok T sp c.
Proof.
elim: sp => [|it sp IH] //= /andP [H1 H2] Hc.
case: it H1 => [v|ra|x] /= H1.
- apply: IH => //; lia.
- split; last by apply: IH => //; lia.
  apply: (code_ok_ret T); first exact: code_ok_of_cp. lia.
- apply: IH => //; lia.
Qed.

Lemma inv_entries s c :
  binv B s -> (length (st_sp s) + stack_threshold <= c)%nat -> inv T s c.
Proof.
move=> [Hpc Ha He Hs Hst] Hc. constructor.
- apply: (code_ok_ret T); first exact: code_ok_of_cp. exact: Hc.
- exact: frames_ok_entries.
- exact: v_ok_of_vb.
- exact: v_ok_of_vb.
- by elim: (st_sp s) Hs => //= it sp IH /andP [/item_ok_of_ib -> /IH].
- by elim: (st_store s) Hst => //= cl σ IH /andP [/cell_ok_of_cb -> /IH].
Qed.
End entries.

(** The local check is monotone in the boundaries and in the length of
    the atom table. *)
Lemma lcheck_mono (B B' : Z -> bool) na na' gd c q :
  (forall x, B x -> B' x) -> (na <= na')%nat -> lcheck B na gd c q -> lcheck B' na' gd c q.
Proof.
move=> HB Hn. rw /lcheck. case: decode => [[i p']|] //.
have Hf l : forallb B l -> forallb B' l by elim: l => //= x l IH /andP [/HB -> /IH].
case: i => /=; try by move=> *; lia.
all: try by move=> *; repeat match goal with H : _ /\ _ |- _ => case: H => ? ? end; repeat split; auto.
move=> nc nb [H1 [H2 [H3 H4]]]. do 3 (split=> //). move=> j ofs Hj Hf'. apply: HB. exact: H4 Hj Hf'.
Qed.

(** ** The MAKEACCU fragments

    The conversion test builds closures whose code is a fragment
    [MAKEACCU n] ([mk_fix_body]): with the positions [F] of these
    fragments, the boundaries pass the local check when each of them
    decodes as a MAKEACCU that reads an entry of the atom table. *)
Definition with_frags (B : Z -> bool) (F : list Z) (q : Z) : bool := B q || existsb (Z.eqb q) F.

(** Every position of [F] holds a MAKEACCU that reads an entry below [na]. *)
Definition makeaccu_ok (c : code) (F : list Z) (na : nat) : bool :=
  forallb (fun q => if decode c (Cpos q) is Some (Imakeaccu n, _) then Nat.ltb n na else false) F.

Lemma decode_range c q d : decode c (Cpos q) = Some d -> 0 <= q < Z.of_nat (length c).
Proof.
rw /decode /fetch. case: Z.ltb_spec => Hq //. case E: nth_error => [w|] // _.
have := nth_error_Some c (Z.to_nat q). rw E => -[H _]. have := H ltac:(done). lia.
Qed.

Lemma makeaccu_ok_in c F na q : makeaccu_ok c F na -> In q F ->
  exists n p, decode c (Cpos q) = Some (Imakeaccu n, p) /\ (n < na)%nat.
Proof.
move=> /forallb_forall H /H. case: decode => [[[] p]|] //= n /Nat.ltb_lt. by exists p, n.
Qed.

Lemma with_frags_range (B : Z -> bool) c F na : makeaccu_ok c F na ->
  (forall q, B q -> 0 <= q <= Z.of_nat (length c)) ->
  forall q, with_frags B F q -> 0 <= q <= Z.of_nat (length c).
Proof.
move=> Hm HB q /orP [/HB //|/existsb_exists [x [Hx /Z.eqb_eq Ex]]]; subst x.
have [n [p [E _]]] := makeaccu_ok_in _ _ _ _ Hm Hx. have := decode_range _ _ _ E. lia.
Qed.

Lemma lcheck_with_frags (B : Z -> bool) F na gd (c : code) :
  makeaccu_ok c F na -> (forall q, B q -> lcheck B 0 gd c q) ->
  forall q, with_frags B F q -> lcheck (with_frags B F) na gd c q.
Proof.
move=> Hm Hc q /orP [Hq|/existsb_exists [x [Hx /Z.eqb_eq Ex]]].
{ apply: (lcheck_mono B _ 0); last exact: Hc.
  - by move=> x Hx; rw /with_frags Hx.
  - lia. }
subst x. have [n [p [E Hn]]] := makeaccu_ok_in _ _ _ _ Hm Hx. by rw /lcheck E.
Qed.
