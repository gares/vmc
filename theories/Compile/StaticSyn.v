(** * Static shape of the symbolic code of compiled programs

    The instruction-boundary analysis of compiled code (Compile/Static.v)
    needs a few facts about the symbolic instructions [compile] emits,
    beyond the ones the simulation uses:

    - [kok]: the operand conditions of the emitter ([Kshort_apply] with
      1 to 4 arguments, [Kappterm] with at least one, switch tables that
      fit their encoding, CLOSUREREC with as many type labels as body
      labels), PUSHFIELDS with at least one field, and none of the
      function-header instructions [Krestart], [Kgrab], [Kgrabrec];
    - [hdr_ok]: these header instructions only occur at the head of a
      function code, in the layouts of [add_grab] and [add_grabrec]:
      RESTART; label; GRAB, label; GRABREC 0; RESTART, or
      RESTART; label; GRABREC; RESTART; GRAB.

    [compile_segments_ok]: the main code of a program is made of [kok]
    instructions, and each function code is a header followed by [kok]
    instructions.

    PUSHFIELDS [n] is emitted for the non-constant branches of a match,
    with [n] their number of binders. [wf_lam] does not require it to be
    positive; [wf_branches] does (a non-constant constructor has at least
    one argument: [Translate.lambda_of_branches] puts the constructors of
    arity 0 in the constant branches). *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

(** Non-constant branches bind at least one variable. *)
Fixpoint wf_branches (t : lambda) : bool :=
  match t with
  | Lrel _ | Lint _ | Lsort _ | Lind _ _ | Lval _ | Lconst _ _ => true
  | Llam _ b => wf_branches b
  | Lapp f args => wf_branches f && forallb wf_branches args
  | Lmakeblock _ args => forallb wf_branches args
  | Lcase _ pt sc brs =>
      wf_branches pt && wf_branches sc &&
      forallb wf_branches (constant_branches brs) &&
      forallb (fun '(ids, b) => (0 <? #|ids|) && wf_branches b) (nonconstant_branches brs)
  | Lprod d c => wf_branches d && wf_branches c
  | Llet _ d b => wf_branches d && wf_branches b
  | Lfix _ defs => forallb (fun d => wf_branches (lf_type d) && wf_branches (lf_body d)) defs
  | Lproj _ c => wf_branches c
  | Lcofix _ defs => forallb (fun '(ty, bd) => wf_branches ty && wf_branches bd) defs
  | Luint _ => true
  | Lprim _ _ args => forallb wf_branches args
  | Lparray args def => forallb wf_branches args && wf_branches def
  | Lcamlprim _ _ _ args => forallb wf_branches args
  end.

(** The instructions of compiled code outside function headers. *)
Definition kok (i : instruction) : bool :=
  match i with
  | Krestart | Kgrab _ | Kgrabrec _ => false
  | Kshort_apply n => (1 <=? n) && (n <=? 4)
  | Kappterm n _ => 1 <=? n
  | Kpushfields n => 1 <=? n
  | Kswitch tc tb => (#|tb| <? 256) && (Z.of_nat #|tc| <? 2 ^ 24)%Z
  | Kclosurerec _ _ lt lb => #|lt| =? #|lb|
  | Kclosurecofix _ _ lt lb => #|lt| =? #|lb|
  | _ => true
  end.

(** The headers of function codes ([add_grab], [add_grabrec]; [add_grab]
    with arity 1 has the empty header, its label being part of the body). *)
Definition hdr_ok (h : bytecodes) : Prop :=
  h = [] \/
  (exists l n, h = [Krestart; Klabel l; Kgrab n]) \/
  (exists l, h = [Klabel l; Kgrabrec 0; Krestart]) \/
  (exists l r n, h = [Krestart; Klabel l; Kgrabrec r; Krestart; Kgrab n]).

Definition seg_ok (seg : bytecodes) : Prop :=
  exists h b, seg = h ++ b /\ hdr_ok h /\ Forall (fun i => kok i) b.

(** ** Proof of [compile_segments_ok] *)

Local Abbreviation KO l := (Forall (fun i => kok i) l).
Local Abbreviation FS st := (Forall seg_ok (cs_funs st)).

(** [m] keeps the function codes [seg_ok] and its result satisfies [R]. *)
Definition hk {A} (m : M A) (R : A -> Prop) : Prop :=
  forall st a st', m st = (a, st') -> FS st -> FS st' /\ R a.

(** [m] does not change the function codes. *)
Definition kf {A} (m : M A) : Prop :=
  forall st a st', m st = (a, st') -> cs_funs st' = cs_funs st.

Arguments hk {A} m R : simpl never.
Arguments kf {A} m : simpl never.

Lemma hk_bind {A B} (m : M A) (f : A -> M B) R1 R2 :
  hk m R1 -> (forall a, R1 a -> hk (f a) R2) -> hk (bind m f) R2.
Proof.
move=> Hm Hf st b st' /(bind_inv m f) [a [st1 [E1 E2]]] H.
have [H1 Ra] := Hm _ _ _ E1 H; exact: Hf _ Ra _ _ _ E2 H1.
Qed.

Lemma hk_ret {A} (a : A) (R : A -> Prop) : R a -> hk (ret a) R.
Proof. by move=> Ha st a' st' [<- <-]. Qed.

Lemma hk_bind_ret {A B} (a : A) (f : A -> M B) R : hk (f a) R -> hk (bind (ret a) f) R.
Proof. done. Qed.

Lemma hk_kfR {A} (m : M A) (R : A -> Prop) :
  kf m -> (forall st a st', m st = (a, st') -> R a) -> hk m R.
Proof. by move=> Hk HR st a st' E H; split; [rw (Hk _ _ _ E)|exact: HR E]. Qed.

Lemma hk_kf {A} (m : M A) : kf m -> hk m (fun _ => True).
Proof. by move=> Hk; apply: hk_kfR. Qed.

Lemma kf_bind {A B} (m : M A) (f : A -> M B) :
  kf m -> (forall a, kf (f a)) -> kf (bind m f).
Proof.
move=> Hm Hf st b st' /(bind_inv m f) [a [st1 [E1 E2]]].
by rw (Hf _ _ _ _ E2) (Hm _ _ _ E1).
Qed.

Lemma kf_ret {A} (a : A) : kf (ret a). Proof. by move=> st a' st' [_ <-]. Qed.
Lemma kf_set_max_stack_size n : kf (set_max_stack_size n).
Proof. by move=> st [] st' /set_max_stack_size_st [_ []]. Qed.
Lemma kf_get_max : kf get_max. Proof. by move=> st a st' [_ <-]. Qed.
Lemma kf_set_max n : kf (set_max n). Proof. by move=> st a st' [_ <-]. Qed.
Lemma kf_get_fv : kf get_fv. Proof. by move=> st a st' [_ <-]. Qed.
Lemma kf_set_fv e : kf (set_fv e). Proof. by move=> st a st' [_ <-]. Qed.
Lemma kf_new_label : kf new_label. Proof. by move=> st a st' [_ <-]. Qed.

Local Ltac kf_tac :=
  repeat first
    [ progress cbv beta iota zeta
    | apply: kf_bind; [|move=> ?]
    | match goal with |- kf (match ?x with _ => _ end) => destruct x end
    | exact: kf_ret | exact: kf_set_max_stack_size | exact: kf_get_max | exact: kf_get_fv
    | exact: kf_set_fv | exact: kf_set_max | exact: kf_new_label ].

Lemma kf_label_code c : kf (label_code c).
Proof. by rw /label_code; case: c => [|i c]; [|case: i => *]; kf_tac. Qed.

Lemma kf_make_branch_2 lbl n cont c : kf (make_branch_2 lbl n cont c).
Proof. by elim: c lbl n => [|i c IH] lbl n /=; [|case: i => *]; kf_tac. Qed.

Lemma kf_make_branch cont : kf (make_branch cont).
Proof.
rw /make_branch; case: cont => [|i c]; [|case: i => *]; try exact: kf_make_branch_2.
exact: kf_ret.
Qed.

Lemma kf_pos_rel i r sz : kf (pos_rel i r sz).
Proof. by rw /pos_rel; kf_tac. Qed.

(** Instruction lists made of [kok] instructions. *)
Lemma KO_dd c : KO c -> KO (dd c).
Proof. by have [Y E] := dd_suffix c; rw {1}E => /Forall_app []. Qed.

Lemma KO_add_pop n c : KO c -> KO (add_pop n c).
Proof.
elim: c n => [|i c IH] n /=; first by case: (n =? 0) => // _; constructor.
move=> H; have /Forall_cons_iff [Hi Hc] := H.
case: i Hi H => * /=; first [exact: IH | by constructor | by case: (n =? 0) => //; constructor].
Qed.

Lemma KO_esc mx c : KO c -> KO (ensure_stack_capacity mx c).
Proof. by rw /ensure_stack_capacity; case: Nat.ltb => // H; constructor. Qed.

Lemma seg_ok_KO c : KO c -> seg_ok c.
Proof. by move=> H; exists [], c; split => //; split => //; left. Qed.

Lemma seg_ok_add_grab ar lbl body : KO body -> seg_ok (add_grab ar lbl body).
Proof.
rw /add_grab; case: (ar =? 1) => H.
  by apply: seg_ok_KO; constructor.
exists [Krestart; Klabel lbl; Kgrab (Z.of_nat ar - 1)], body; split => //; split => //.
by right; left; do 2 eexists.
Qed.

Lemma seg_ok_add_grabrec r ar lbl body : KO body -> seg_ok (add_grabrec r ar lbl body).
Proof.
rw /add_grabrec; case: (_ && _) => H.
  exists [Klabel lbl; Kgrabrec 0; Krestart], body; split => //; split => //.
  by right; right; left; eexists.
exists [Krestart; Klabel lbl; Kgrabrec r; Krestart; Kgrab (Z.of_nat ar - 1)], body.
by split => //; split => //; right; right; right; do 3 eexists.
Qed.

(** The elementary computations. *)
Lemma hk_push_fun c : seg_ok c -> hk (push_fun c) (fun _ => True).
Proof. by move=> Hc st a st' [_ <-] H; split => //=; constructor. Qed.

Lemma hk_label_code c : KO c -> hk (label_code c) (fun p => KO p.2).
Proof.
move=> Hc; apply: hk_kfR; first exact: kf_label_code.
by move=> st [l code] st' /label_code_sfx [->|[-> _]] //=; constructor.
Qed.

Lemma hk_make_branch cont : KO cont -> hk (make_branch cont) (fun p => KO p.2).
Proof.
move=> Hc; apply: hk_kfR; first exact: kf_make_branch.
move=> st [br c1] st' /make_branch_spec [[k [_ [-> _]]]|[l [c' [_ [-> [E|->]]]]]] //=.
  by rw E.
by constructor.
Qed.

Lemma hk_alloc_labels n : hk (alloc_labels n) (fun l => #|l| = n).
Proof.
elim: n => [|n IH] /=; first exact: hk_ret.
eapply hk_bind; first exact: hk_kf kf_new_label. move=> l _.
eapply hk_bind; first exact: IH. move=> ls Hls.
by apply: hk_ret; rw /= Hls.
Qed.

Lemma hk_pos_rel i r sz : KO (pos_rec r) -> hk (pos_rel i r sz) (fun k => kok k).
Proof.
move=> Hr; apply: hk_kfR; first exact: kf_pos_rel.
move=> st k st'; rw /pos_rel; case: Nat.leb; first by move=> [<- _].
case: Nat.leb.
  move=> [<- _].
  case: (nth_in_or_default (i - nb_stack r - 1) (pos_rec r) Kstop) => [Hin|->] //.
  by move/Forall_forall: Hr; apply.
by rw /bind /get_fv /=; case: find_at => [p|] [<- _].
Qed.

Lemma kf_pos_instance r sz : kf (pos_instance r sz).
Proof. by rw /pos_instance; kf_tac. Qed.

Lemma hk_pos_instance r sz : hk (pos_instance r sz) (fun k => kok k).
Proof.
apply: hk_kfR; first exact: kf_pos_instance.
move=> st k st'; rw /pos_instance; case: toplevel_univs; first by move=> [<- _].
by rw /bind /get_fv /=; case: find_at => [p|] [<- _].
Qed.

Lemma hk_compile_fv r l sz cont :
  KO (pos_rec r) -> KO cont -> hk (compile_fv r l sz cont) (fun c => KO c).
Proof.
move=> Hr; elim: l sz cont => [|[i|] [|fv l] IH] sz cont Hc /=.
- exact: hk_ret.
- eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  rw /compile_fv_elem; eapply hk_bind; first exact: hk_pos_rel. move=> k Hk.
  by apply: hk_ret; constructor.
- eapply hk_bind; first exact: IH. move=> c Hc'.
  rw /compile_fv_elem; eapply hk_bind; first exact: hk_pos_rel. move=> k Hk.
  by apply: hk_ret; constructor => //; constructor.
- eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  rw /compile_fv_elem; eapply hk_bind; first exact: hk_pos_instance. move=> k Hk.
  by apply: hk_ret; constructor.
- eapply hk_bind; first exact: IH. move=> c Hc'.
  rw /compile_fv_elem; eapply hk_bind; first exact: hk_pos_instance. move=> k Hk.
  by apply: hk_ret; constructor => //; constructor.
Qed.

Lemma hk_args_loop {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i args c :
  (forall a d c, In a args -> KO c -> hk (comp a d c) (fun c => KO c)) ->
  KO c -> hk (args_loop comp base i args c) (fun c => KO c).
Proof.
elim: args i c => [|a args IH] i c H Hc /=; first exact: hk_ret.
eapply hk_bind.
  by apply: H; [left|case: (i =? 0) => //; constructor].
by move=> c' Hc'; apply: IH => // a' d c'' Ha; apply: H; right.
Qed.

Lemma hk_comp_args {A} (comp : A -> nat -> bytecodes -> M bytecodes) args sz c :
  (forall a d c, In a args -> KO c -> hk (comp a d c) (fun c => KO c)) ->
  KO c -> hk (comp_args comp args sz c) (fun c => KO c).
Proof. by move=> H Hc st x st'; rw comp_args_loop; apply: hk_args_loop. Qed.

Lemma hk_comp_app {A B} (cf : A -> nat -> bytecodes -> M bytecodes)
    (ca : B -> nat -> bytecodes -> M bytecodes) f args sz cont :
  (forall sz c, KO c -> hk (cf f sz c) (fun c => KO c)) ->
  (forall a d c, In a args -> KO c -> hk (ca a d c) (fun c => KO c)) ->
  KO cont -> hk (comp_app cf ca f args sz cont) (fun c => KO c).
Proof.
move=> Hf Ha Hc; rw /comp_app; cbv beta zeta; case: (Nat.eqb_spec #|args| 0) => Hn.
  exact: Hf.
case: is_tailcall => [k|].
  eapply hk_bind.
    apply: Hf; constructor; [apply/Nat.leb_le; lia|exact: KO_dd].
  by move=> c Hc'; apply: hk_comp_args => //; constructor.
case: (Nat.leb_spec #|args| 4) => H4.
  eapply hk_bind.
    by apply: Hf; constructor => //; apply/andP; split; apply/Nat.leb_le; lia.
  by move=> c Hc'; apply: hk_comp_args => //; constructor.
eapply hk_bind; first exact: hk_label_code. move=> [lbl c1] Hc1; simpl in Hc1; cbv beta iota.
eapply hk_bind; first by apply: Hf; constructor.
move=> c Hc'.
eapply hk_bind; first by apply: hk_comp_args => //; constructor.
by move=> c2 Hc2; apply: hk_ret; constructor.
Qed.

Lemma hk_code_makeblock a b t c : KO c -> hk (code_makeblock a b t c) (fun c => KO c).
Proof.
move=> Hc; rw /code_makeblock; case: Nat.ltb; first by apply: hk_ret; constructor.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
by apply: hk_ret; rw /nest_block; repeat constructor.
Qed.

Lemma hk_in_new_function {A} (m : M A) R :
  hk m R -> hk (in_new_function m) (fun p => R p.1.1).
Proof.
move=> Hm st x st'; rw /in_new_function /bind /get_fv /get_max /set_fv /set_max /=.
case Em: (m _) => [a st2] [<- <-] H.
exact: Hm _ _ _ Em H.
Qed.

Lemma KO_cons i l : kok i -> KO l -> KO (i :: l).
Proof. by move=> H1 H2; constructor. Qed.

Lemma KO1 i : kok i -> KO [i].
Proof. by move=> H; constructor. Qed.

Lemma KO_fix ndef ar : KO (pos_rec (comp_env_fix ndef ar)).
Proof. by apply/Forall_map/Forall_forall. Qed.

Lemma KO_cofix ndef ar : KO (pos_rec (comp_env_cofix ndef ar)).
Proof. by apply/Forall_map/Forall_forall. Qed.

Lemma KO_cont_cofix ar : KO (cont_cofix ar).
Proof. by rw /cont_cofix; repeat constructor. Qed.

Lemma wf_branches_decompose t : wf_branches t -> wf_branches (snd (decompose_Llam t)).
Proof. by case: t. Qed.

Section Kok.
Variable env : glob_env.

Lemma hk_structured_constant sc sz c : KO c -> hk (compile_structured_constant sc sz c) (fun c => KO c).
Proof.
move=> Hc; rw /compile_structured_constant.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
by apply: hk_ret; constructor.
Qed.

Lemma hk_compile_instance r u sz c : KO c -> hk (compile_instance env r u sz c) (fun c => KO c).
Proof.
move=> Hc; rw /compile_instance.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
case: is_toplevel_inst.
  eapply hk_bind; first exact: hk_pos_instance. move=> k Hk.
  by apply: hk_ret; constructor.
case: is_closed_inst; first exact: hk_structured_constant.
eapply hk_bind; first exact: hk_pos_instance. move=> k Hk.
by apply: hk_ret; constructor => //; constructor.
Qed.

Lemma hk_compile_sort_instance r a sz c : KO c -> hk (compile_sort_instance r a sz c) (fun c => KO c).
Proof.
move=> Hc; rw /compile_sort_instance.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
eapply hk_bind; first exact: hk_pos_instance. move=> k Hk.
by apply: hk_ret; constructor.
Qed.

Lemma hk_compile_constant r kn u args sz c :
  (forall a d c, In a args -> KO c -> hk (a d c) (fun c => KO c)) ->
  KO c -> hk (compile_constant env r kn u args sz c) (fun c => KO c).
Proof.
move=> Ha Hc; rw /compile_constant.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
apply: hk_comp_app => //.
- by move=> sz' c' Hc'; apply: hk_ret; constructor.
- move=> a d c' /= [<-|Hin] Hc'; first exact: hk_compile_instance.
  exact: Ha.
Qed.

Lemma hk_const_loop r sz_b branch c bs :
  (forall b, In b bs -> forall cont, KO cont -> hk (compile_lam env r b sz_b cont) (fun c => KO c)) ->
  kok branch -> KO c ->
  hk (const_loop env r sz_b branch c bs) (fun p => #|p.1| = #|bs| /\ KO p.2).
Proof.
move=> H Hbr Hc; elim: bs H => [|b bs IH] H /=; first exact: hk_ret.
eapply hk_bind; first by apply: IH => b' Hb'; apply: H; right.
move=> [lbls c'] /= [Hl Hc'].
eapply hk_bind; first by apply: H; [left|constructor].
move=> aux Haux.
eapply hk_bind; first exact: hk_label_code.
by move=> [lb cb] /= Hcb; apply: hk_ret; rw /= Hl.
Qed.

Lemma hk_block_loop r sz_b branch le lb c i bs :
  (forall ids b, In (ids, b) bs -> 0 < #|ids| /\ forall cont, KO cont ->
     hk (compile_lam env (push_param #|ids| sz_b r) b (sz_b + #|ids|) cont) (fun c => KO c)) ->
  kok branch -> KO c ->
  hk (block_loop env r sz_b branch le lb c i bs) (fun p => #|p.1| = #|lb| /\ KO p.2).
Proof.
move=> H Hbr Hc; elim: bs i H => [|[ids b] bs IH] i H /=; first exact: hk_ret.
have [Hids Hb] := H ids b (or_introl erefl).
eapply hk_bind; first by apply: IH => ids' b' Hb'; apply: H; right.
move=> [lbls c'] [Hl Hc']; simpl in Hl, Hc'; cbv beta iota.
eapply hk_bind; first exact: (Hb _ (KO_add_pop #|ids| (branch :: c') (KO_cons _ _ Hbr Hc'))).
move=> cb Hcb.
eapply hk_bind with (R1 := fun c => KO c).
  case: Nat.ltb; (eapply hk_bind; [exact: hk_kf (kf_set_max_stack_size _)|move=> _ _]).
    by apply: hk_ret; constructor => //; apply/Nat.leb_le; lia.
  by apply: hk_ret; repeat constructor => //; apply/Nat.leb_le; lia.
move=> cb' Hcb'.
eapply hk_bind with (R1 := fun p => KO p.2).
  case: Nat.ltb; first exact: hk_label_code.
  by apply: hk_ret; constructor.
move=> [lb' cb''] /= Hcb''.
by apply: hk_ret; split => //=; case: Nat.ltb => //; rw length_set_nth.
Qed.

Lemma hk_fix_type_loop defs :
  (forall d, In d defs -> hk (compile_lam env comp_env_fix_type (lf_type d) 0 [Kstop]) (fun c => KO c)) ->
  hk (fix_type_loop env defs) (fun l => #|l| = #|defs|).
Proof.
elim: defs => [|[rk ty bd] defs IH] H /=; first exact: hk_ret.
eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
eapply hk_bind; first exact: (H (mk_lfixdef rk ty bd) (or_introl erefl)). move=> fc Hfc.
eapply hk_bind; first exact: hk_kf kf_get_max. move=> mx _.
eapply hk_bind; first by apply: hk_label_code; apply: KO_esc. move=> [lbl fc'] /= Hfc'.
eapply hk_bind; first by apply: hk_push_fun; apply: seg_ok_KO. move=> _ _.
eapply hk_bind; first by apply: IH => d Hd; apply: H; right. move=> lbls Hl.
by apply: hk_ret; rw /= Hl.
Qed.

Lemma hk_fix_body_loop ndef defs :
  (forall d, In d defs -> forall ar,
     hk (compile_lam env (comp_env_fix ndef ar) (snd (decompose_Llam (lf_body d))) ar [Kreturn ar])
        (fun c => KO c)) ->
  hk (fix_body_loop env ndef defs) (fun l => #|l| = #|defs|).
Proof.
elim: defs => [|[rk ty bd] defs IH] H /=; first exact: hk_ret.
rw fix_body_match.
eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
eapply hk_bind; first exact: (H (mk_lfixdef rk ty bd) (or_introl erefl)). move=> c1 Hc1.
eapply hk_bind; first exact: hk_kf kf_get_max. move=> mx _.
eapply hk_bind; first exact: hk_kf kf_new_label. move=> lbl _.
eapply hk_bind; first by apply: hk_push_fun; apply: seg_ok_add_grabrec; apply: KO_esc. move=> _ _.
eapply hk_bind; first by apply: IH => d Hd; apply: H; right. move=> lbls Hl.
by apply: hk_ret; rw /= Hl.
Qed.

Lemma hk_cofix_type_loop ndef defs :
  (forall d, In d defs ->
     hk (compile_lam env (comp_env_cofix_type ndef) d.1 0 [Kstop]) (fun c => KO c)) ->
  hk (cofix_type_loop env ndef defs) (fun l => #|l| = #|defs|).
Proof.
elim: defs => [|[ty bd] defs IH] H /=; first exact: hk_ret.
eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
eapply hk_bind; first exact: (H (ty, bd) (or_introl erefl)). move=> fc Hfc.
eapply hk_bind; first exact: hk_kf kf_get_max. move=> mx _.
eapply hk_bind; first by apply: hk_label_code; apply: KO_esc. move=> [lbl fc'] /= Hfc'.
eapply hk_bind; first by apply: hk_push_fun; apply: seg_ok_KO. move=> _ _.
eapply hk_bind; first by apply: IH => d Hd; apply: H; right. move=> lbls Hl.
by apply: hk_ret; rw /= Hl.
Qed.

Lemma hk_cofix_body_loop ndef defs :
  (forall d, In d defs -> forall ar,
     hk (compile_lam env (comp_env_cofix ndef ar) (snd (decompose_Llam d.2)) (ar + 1)
           (cont_cofix ar))
        (fun c => KO c)) ->
  hk (cofix_body_loop env ndef defs) (fun l => #|l| = #|defs|).
Proof.
elim: defs => [|[ty bd] defs IH] H /=; first exact: hk_ret.
rw cofix_body_match.
eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
eapply hk_bind; first exact: hk_kf kf_new_label. move=> lbl _.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
eapply hk_bind; first exact: (H (ty, bd) (or_introl erefl)). move=> c1 Hc1.
eapply hk_bind; first exact: hk_kf kf_get_max. move=> mx _.
eapply hk_bind; first by apply: hk_push_fun; apply: seg_ok_add_grab; apply: KO_esc. move=> _ _.
eapply hk_bind; first by apply: IH => d Hd; apply: H; right. move=> lbls Hl.
by apply: hk_ret; rw /= Hl.
Qed.

(** The array cases of [compile_lam_kok]. *)
(* lot D *)
Lemma compile_lam_kok_parray {md} :
  forall args def,
  Forall (fun t => forall r sz cont n, KO (pos_rec r) -> wf_lamM md n t -> wf_branches t -> KO cont -> hk (compile_lam env r t sz cont) (fun c => KO c)) args ->
  (forall r sz cont n, KO (pos_rec r) -> wf_lamM md n def -> wf_branches def -> KO cont -> hk (compile_lam env r def sz cont) (fun c => KO c)) ->
  forall r sz cont n, KO (pos_rec r) -> wf_lamM md n (Lparray args def) -> wf_branches (Lparray args def) -> KO cont -> hk (compile_lam env r (Lparray args def) sz cont) (fun c => KO c).
Proof.
move=> args def /Forall_forall IHargs IHdef r sz cont n Hr /=.
move=> /andP [/forallb_forall Hargs Hdef] /andP [/forallb_forall Bargs Bdef] Hc.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
case: as_value => [vs|].
- eapply hk_bind; first exact: hk_kf kf_new_label. move=> lbl _.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first by apply: hk_structured_constant; repeat constructor.
  move=> c Hc'.
  by apply: (IHdef r sz _ n Hr Hdef Bdef); constructor.
- eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  apply: (hk_bind _ _ (fun c => KO c)).
    case: Nat.eqb; first by apply: hk_ret; repeat constructor.
    apply: hk_comp_args; last by repeat constructor.
    move=> a d c Ha Hc'.
    exact: (IHargs a Ha r d c n Hr (Hargs _ Ha) (Bargs _ Ha) Hc').
  move=> c Hc'.
  by apply: (IHdef r sz _ n Hr Hdef Bdef); constructor.
Qed.

(* lot D *)
Lemma compile_lam_kok_camlprim {md} :
  forall kn u op args,
  Forall (fun t => forall r sz cont n, KO (pos_rec r) -> wf_lamM md n t -> wf_branches t -> KO cont -> hk (compile_lam env r t sz cont) (fun c => KO c)) args ->
  forall r sz cont n, KO (pos_rec r) -> wf_lamM md n (Lcamlprim kn u op args) -> wf_branches (Lcamlprim kn u op args) -> KO cont -> hk (compile_lam env r (Lcamlprim kn u op args) sz cont) (fun c => KO c).
Proof.
move=> kn u op args /Forall_forall IHargs r sz cont n Hr /=.
move=> /andP [/andP [_ /forallb_forall Hargs] _] /forallb_forall Bargs Hc.
eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
eapply hk_bind; first exact: hk_make_branch. move=> [jump c1] /= Hc1.
eapply hk_bind; first exact: hk_kf kf_new_label. move=> lbl _.
have Hj : KO [Kshort_apply (S (ArrOps.arr_nargs op)); branch_instr jump].
  by case: op {IHargs}; case: jump; repeat constructor.
apply: (hk_bind _ _ (fun c => KO c)).
  rw /compile_get_global; case: u => [|l u]; last exact: hk_compile_constant.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  by apply: hk_ret; constructor.
move=> cg Hcg.
case: args IHargs Hargs Bargs => [|p args] IHargs Hargs Bargs; first exact: hk_ret.
eapply hk_bind.
  apply: (IHargs p (or_introl erefl) _ _ _ n Hr (Hargs _ (or_introl erefl)) (Bargs _ (or_introl erefl))).
  by constructor.
move=> cp Hcp.
eapply hk_bind; first by apply: hk_push_fun; apply: seg_ok_KO; repeat constructor.
move=> _ _.
apply: hk_comp_args; last by constructor.
move=> a d c Ha Hc'.
exact: (IHargs a (or_intror Ha) r d c n Hr (Hargs _ (or_intror Ha)) (Bargs _ (or_intror Ha)) Hc').
Qed.

Lemma compile_lam_kok {md} r t sz cont n :
  KO (pos_rec r) -> wf_lamM md n t -> wf_branches t -> KO cont ->
  hk (compile_lam env r t sz cont) (fun c => KO c).
Proof.
elim/lambda_ind_decompose: t r sz cont n.
- move=> m r sz cont n Hr _ _ Hc /=.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_pos_rel. move=> k Hk.
  by apply: hk_ret; constructor.
- move=> ids b IH r sz cont n Hr /= /andP [_ Hwf] Bb Hc.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_kf kf_new_label. move=> lbl _.
  eapply hk_bind.
    apply: hk_in_new_function.
    exact: (IH (comp_env_fun #|ids|) #|ids| [Kreturn #|ids|] _ (Forall_nil _) Hwf Bb (KO1 (Kreturn #|ids|) erefl)).
  move=> [[cf fv] mx] Hcf; simpl in Hcf; cbv beta iota.
  eapply hk_bind; first exact: (hk_push_fun _ (seg_ok_add_grab _ _ _ (KO_esc mx _ Hcf))). move=> _ _.
  by apply: hk_compile_fv => //; constructor.
- move=> f args IHf /Forall_forall IHargs r sz cont n Hr /=.
  move=> /andP [/andP [_ Hf] /forallb_forall Hargs] /andP [Bf /forallb_forall Bargs] Hc.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  have Ha : forall a d c, In a args -> KO c -> hk (compile_lam env r a d c) (fun c => KO c).
    by move=> a d c Ha Hc'; exact: (IHargs a Ha r d c n Hr (Hargs a Ha) (Bargs a Ha) Hc').
  case: (const_head f) => [[kn u]|].
    apply: hk_compile_constant => // a d c /in_map_iff [a' [<- Hin]]; exact: Ha.
  apply: hk_comp_app => //; move=> sz' c' Hc'; exact: (IHf r sz' c' n Hr Hf Bf Hc').
- move=> tag r sz cont n Hr _ _ Hc /=; rw /compile_structured_constant.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  by apply: hk_ret; constructor.
- move=> tag args /Forall_forall IHargs r sz cont n Hr /=.
  move=> /andP [_ /forallb_forall Hargs] /forallb_forall Bargs Hc.
  have Ha : forall a d c, In a args -> KO c -> hk (compile_lam env r a d c) (fun c => KO c).
    by move=> a d c Ha Hc'; exact: (IHargs a Ha r d c n Hr (Hargs a Ha) (Bargs a Ha) Hc').
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_code_makeblock. move=> c Hc'.
  case: Nat.eqb; first exact: hk_ret.
  exact: hk_comp_args.
- move=> ci pt sc brs IHpt IHsc /Forall_forall IHc /Forall_forall IHb r sz cont n Hr Hwf Bwf Hc.
  rw compile_lam_case; simpl in Hwf, Bwf.
  move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [Hsc Hz] Hnnc] /forallb_forall Hcb] /forallb_forall Hnb] Hpt] _].
  move: Bwf => /andP [/andP [/andP [Bpt Bsc] /forallb_forall Bcb] /forallb_forall Bnb].
  have Hcl : forall sz b, In b (constant_branches brs) -> forall cont, KO cont ->
      hk (compile_lam env r b sz cont) (fun c => KO c).
    by move=> sz' b Hb cont' Hc'; exact: (IHc b Hb r sz' cont' n Hr (Hcb b Hb) (Bcb b Hb) Hc').
  have Hbl : forall sz ids b, In (ids, b) (nonconstant_branches brs) -> 0 < #|ids| /\
      forall cont, KO cont ->
      hk (compile_lam env (push_param #|ids| sz r) b (sz + #|ids|) cont) (fun c => KO c).
    move=> sz' ids b Hb; have /andP [/Nat.ltb_lt H0 Bb] := Bnb _ Hb; split => // cont' Hc'.
    exact: (IHb _ Hb (push_param #|ids| sz' r) (sz' + #|ids|) cont' (#|ids| + n) Hr (Hnb _ Hb) Bb Hc').
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _; cbv beta zeta.
  eapply hk_bind; first exact: hk_make_branch Hc. move=> [br c0] Hc0; simpl in Hc0; cbv beta iota.
  eapply hk_bind; first exact: hk_kf kf_get_max. move=> max0 _.
  eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
  eapply hk_bind.
    exact: (IHpt r sz [Kpop sz; Kstop] n Hr Hpt Bpt (KO_cons (Kpop sz) _ erefl (KO1 Kstop erefl))).
  move=> fc Hfc.
  eapply hk_bind; first exact: hk_kf kf_get_max. move=> mr _.
  eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
  eapply hk_bind; first exact: (hk_label_code _ (KO_esc mr _ Hfc)).
  move=> [lbl_typ fc'] Hfc'; simpl in Hfc'; cbv beta iota.
  eapply hk_bind; first exact: (hk_push_fun _ (seg_ok_KO _ Hfc')). move=> _ _.
  eapply hk_bind; first exact: hk_kf kf_new_label. move=> lbl_sw _.
  case: br Hc0 => [k|l] Hc0; cbv beta iota.
  all: eapply hk_bind; first exact: hk_alloc_labels.
  all: move=> le Hle.
  all: eapply (hk_bind _ _ (fun p => #|p.1| = Nat.min (S #|nonconstant_branches brs|)
                                        (S last_non_constant_constructor_tag) /\ KO p.2));
    first (case: Nat.eqb;
      [apply: hk_ret; split; [exact: repeat_length|exact: KO_dd]
      |eapply hk_bind;
        [apply: hk_label_code; apply: KO_cons => //; apply: KO_cons => //;
         apply: KO_cons; [by rw /kok Hle; exact: Hnnc|exact: KO_dd]
        |move=> [lbn cn] Hcn; apply: hk_ret; split;
         [by rw /= length_set_nth repeat_length|exact: Hcn]]]).
  all: move=> [lb0 c00] [Hlb0 Hc00]; simpl in Hlb0, Hc00; cbv beta iota.
  all: eapply hk_bind; first (apply: hk_const_loop; [exact: (Hcl _)|done|exact: Hc00]).
  all: move=> [lc c1] [Hlc Hc1]; simpl in Hlc, Hc1; cbv beta iota.
  all: eapply hk_bind; first (apply: hk_block_loop; [exact: (Hbl _)|done|exact: Hc1]).
  all: move=> [lbb c2] [Hlbb Hc2]; simpl in Hlbb, Hc2; cbv beta iota.
  all: eapply hk_bind; first exact: hk_kf kf_get_max.
  all: move=> m _.
  all: eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _).
  all: move=> _ _.
  all: eapply hk_bind; first (apply: hk_label_code; constructor => //; constructor => //).
  all: move=> [lacc ca] Hca; simpl in Hca; cbv beta iota.
  all: apply: (IHsc r sz _ n Hr Hsc Bsc); repeat constructor; try exact: Hca.
  all: rw /kok; cbv beta iota; rw length_set_nth Hlbb Hlb0 Hlc Hz andbT.
  all: apply/Nat.ltb_lt; rw /last_non_constant_constructor_tag; lia.
- move=> s r sz cont n Hr /= _ _ Hc.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  case: closed_sort; first exact: hk_structured_constant.
  apply: hk_comp_app => //; first by move=> ? ? ?; exact: hk_structured_constant.
  by move=> ? ? ? _; exact: hk_compile_sort_instance.
- move=> ind [|l u] r sz cont n Hr /= _ _ Hc.
    rw /compile_structured_constant.
    eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
    eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
    by apply: hk_ret; constructor.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  apply: hk_comp_app => //; first by move=> ? ? ?; exact: hk_structured_constant.
  by move=> ? ? ? /= [<-|//]; exact: hk_compile_instance.
- move=> d c IHd IHc r sz cont n Hr /= /andP [Hd Hc'] /andP [Bd Bc] Hk.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first by apply: (IHd r _ _ n Hr Hd Bd); constructor.
  by move=> c1 Hc1; apply: (IHc r _ _ n Hr Hc' Bc); constructor.
- move=> na d b IHd IHb r sz cont n Hr /= /andP [Hd Hb] /andP [Bd Bb] Hk.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind.
    exact: (IHb (push_local sz r) (S sz) (add_pop 1 cont) (S n) Hr Hb Bb (KO_add_pop 1 cont Hk)).
  by move=> c1 Hc1; apply: (IHd r _ _ n Hr Hd Bd); constructor.
- move=> c r sz cont n Hr _ _ Hc /=; rw /compile_structured_constant.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  by apply: hk_ret; constructor.
- move=> init defs /Forall_forall IH r sz cont n Hr Hwf Bwf Hc.
  rw compile_lam_fix; simpl in Hwf, Bwf.
  move: Hwf Bwf => /andP [/andP [_ /forallb_forall Hdefs] _] /forallb_forall Bdefs.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _; cbv beta zeta.
  eapply hk_bind; first exact: hk_kf kf_get_fv. move=> fv0 _.
  eapply hk_bind; first exact: hk_kf kf_get_max. move=> max0 _.
  eapply hk_bind; first exact: hk_kf (kf_set_fv _). move=> _ _.
  eapply hk_bind.
    apply: hk_fix_type_loop => d Hd.
    have [IHt _] := IH d Hd; have /andP [Ht _] := Hdefs d Hd; have /andP [Bt _] := Bdefs d Hd.
    exact: (IHt comp_env_fix_type 0 [Kstop] n (Forall_nil _) Ht Bt (KO1 Kstop erefl)).
  move=> lts Hlts.
  eapply hk_bind.
    apply: hk_fix_body_loop => d Hd ar.
    have [_ [_ IHb]] := IH d Hd; have /andP [_ Hb] := Hdefs d Hd; have /andP [_ Bb] := Bdefs d Hd.
    have Hwb : wf_lamM md (#|(decompose_Llam (lf_body d)).1| + (#|defs| + n)) (decompose_Llam (lf_body d)).2.
      by case Ebd: (decompose_Llam (lf_body d)) => [ids b] /=; exact: wf_lam_decompose Hb Ebd.
    exact: (IHb (comp_env_fix #|defs| ar) ar [Kreturn ar] _ (KO_fix _ _) Hwb (wf_branches_decompose _ Bb) (KO1 (Kreturn ar) erefl)).
  move=> lbs Hlbs.
  eapply hk_bind; first exact: hk_kf kf_get_fv. move=> fv _.
  eapply hk_bind; first exact: hk_kf (kf_set_fv _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
  apply: hk_compile_fv => //; constructor => //.
  by rw /kok Hlts Hlbs Nat.eqb_refl.
- move=> p c IHc r sz cont n Hr /= /andP [_ Hc'] Bc Hk.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  by apply: (IHc r _ _ n Hr Hc' Bc); constructor.
- move=> init defs /Forall_forall IH r sz cont n Hr Hwf Bwf Hc.
  rw compile_lam_cofix; simpl in Hwf, Bwf.
  move: Hwf Bwf => /andP [_ /forallb_forall Hdefs] /forallb_forall Bdefs.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _; cbv beta zeta.
  eapply hk_bind; first exact: hk_kf kf_get_fv. move=> fv0 _.
  eapply hk_bind; first exact: hk_kf kf_get_max. move=> max0 _.
  eapply hk_bind; first exact: hk_kf (kf_set_fv _). move=> _ _.
  eapply hk_bind.
    apply: hk_cofix_type_loop => -[ty bd] Hd.
    have [IHt _] := IH _ Hd; have /andP [Ht _] := Hdefs _ Hd; have /andP [Bt _] := Bdefs _ Hd.
    exact: (IHt (comp_env_cofix_type #|defs|) 0 [Kstop] n (Forall_nil _) Ht Bt (KO1 Kstop erefl)).
  move=> lts Hlts.
  eapply hk_bind.
    apply: hk_cofix_body_loop => -[ty bd] Hd ar.
    have [_ [_ IHb]] := IH _ Hd; have /andP [_ Hb] := Hdefs _ Hd; have /andP [_ Bb] := Bdefs _ Hd.
    have Hwb : wf_lamM md (#|(decompose_Llam bd).1| + (#|defs| + n)) (decompose_Llam bd).2.
      by case Ebd: (decompose_Llam bd) => [ids b] /=; exact: wf_lam_decompose Hb Ebd.
    exact: (IHb (comp_env_cofix #|defs| ar) (ar + 1) (cont_cofix ar) _ (KO_cofix _ _) Hwb
              (wf_branches_decompose _ Bb) (KO_cont_cofix ar)).
  move=> lbs Hlbs.
  eapply hk_bind; first exact: hk_kf kf_get_fv. move=> fv _.
  eapply hk_bind; first exact: hk_kf (kf_set_fv _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  apply: hk_compile_fv => //; constructor => //.
  by rw /kok Hlts Hlbs Nat.eqb_refl.
- move=> kn [|l u] r sz cont n Hr /= _ _ Hc.
  + eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
    by apply: hk_ret; constructor.
  + eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
    exact: hk_compile_constant.
- move=> i r sz cont n Hr _ _ Hc /=; rw /compile_structured_constant.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  by apply: hk_ret; constructor.
- move=> kn op args /Forall_forall IHargs r sz cont n Hr /=.
  move=> /andP [_ /forallb_forall Hargs] /forallb_forall Bargs Hc.
  have Ha : forall a d c, In a args -> KO c -> hk (compile_lam env r a d c) (fun c => KO c).
    by move=> a d c Ha Hc'; exact: (IHargs a Ha r d c n Hr (Hargs a Ha) (Bargs a Ha) Hc').
  eapply hk_bind; first exact: hk_kf (kf_set_max_stack_size _). move=> _ _.
  by apply: hk_comp_args => //; constructor.
- exact: compile_lam_kok_parray.
- exact: compile_lam_kok_camlprim.
Qed.

End Kok.

Theorem compile_segments_ok ge lam n :
  wf_lam n lam -> wf_branches lam ->
  exists main funs, cp_segments (compile ge lam) = main :: funs /\
    Forall (fun i => kok i) main /\ Forall seg_ok funs.
Proof.
move=> Hwf Hb; rw /compile.
case E: (compile_lam ge empty_comp_env lam 0 [Kstop] init_cstate) => [cont st] /=.
have [Hfs Hc] := compile_lam_kok ge empty_comp_env lam 0 [Kstop] n (Forall_nil _) Hwf Hb
  (KO1 Kstop erefl) _ _ _ E (Forall_nil _).
exists (ensure_stack_capacity (cs_max st) cont), (cs_funs st).
by split => //; split => //; apply: KO_esc.
Qed.

(** The bodies of the code image (Bytegen.image_segments): each is the
    main code of a compilation ([kok]) followed by its function codes. *)
Lemma compile_at_segments_ok {md} ge lbl lam n :
  wf_lamM md n lam -> wf_branches lam ->
  exists main funs, (compile_at ge lbl lam).1 = main :: funs /\
    Forall (fun i => kok i) main /\ Forall seg_ok funs.
Proof.
move=> Hwf Hb; rw /compile_at.
case E: (compile_lam ge empty_comp_env lam 0 [Kstop] (mk_cstate empty_fv 0 [] lbl)) => [cont st] /=.
have [Hfs Hc] := compile_lam_kok ge empty_comp_env lam 0 [Kstop] n (Forall_nil _) Hwf Hb
  (KO1 Kstop erefl) _ _ _ E (Forall_nil _).
exists (ensure_stack_capacity (cs_max st) cont), (cs_funs st).
by split => //; split => //; apply: KO_esc.
Qed.

Lemma compile_poly_at_segments_ok {md} ge lbl lam :
  wf_lamM md (S #|(decompose_Llam lam).1|) (decompose_Llam lam).2 -> wf_branches lam ->
  exists main funs, (compile_poly_at ge lbl lam).1 = main :: funs /\
    Forall (fun i => kok i) main /\ Forall seg_ok funs.
Proof.
move=> Hwf Hb; have {}Hb := wf_branches_decompose _ Hb; rw /compile_poly_at.
case E: (compile_poly_lam ge lam (mk_cstate empty_fv 0 [] lbl)) => [cont st] /=.
suff [Hfs Hc] : Forall seg_ok (cs_funs st) /\ KO cont.
  exists (ensure_stack_capacity (cs_max st) cont), (cs_funs st).
  by split => //; split => //; apply: KO_esc.
suff Hk : hk (compile_poly_lam ge lam) (fun c => KO c) by exact: Hk _ _ _ E (Forall_nil _).
move: Hwf Hb; rw /compile_poly_lam; case: (decompose_Llam lam) => [ids b] /= Hwf Hb.
eapply hk_bind; first exact: hk_kf kf_new_label. move=> lbl_fun _.
eapply hk_bind.
  apply: hk_in_new_function.
  exact: (compile_lam_kok ge (comp_env_fun_univs #|ids|) b (S #|ids|) [Kreturn (S #|ids|)] _
    (Forall_nil _) Hwf Hb (KO1 (Kreturn (S #|ids|)) erefl)).
move=> [[cf fv] mx] Hcf; simpl in Hcf; cbv beta iota.
eapply hk_bind; first exact: (hk_push_fun _ (seg_ok_add_grab _ _ _ (KO_esc mx _ Hcf))). move=> _ _.
by apply: hk_compile_fv => //; repeat constructor.
Qed.

Lemma link_segments_ok ge lbl bs :
  Forall (fun kb => link_ok kb /\ wf_branches kb.2) bs ->
  Forall (fun s => seg_ok s \/ Forall (fun i => kok i) s) (link_segments ge lbl bs).
Proof.
elim: bs lbl => [|[[kn md] b] bs IH] lbl /=; first by constructor.
move=> /Forall_cons_iff [[Hw Hb] Hbs]; simpl in Hw, Hb.
have [main [funs [E [Hm Hf]]]] : exists main funs, (compile_link_at ge lbl md b).1 = main :: funs /\
    Forall (fun i => kok i) main /\ Forall seg_ok funs.
{ move: Hw; rw /link_ok /=; case: md => [|[|nu]] /= Hw.
  - exact: compile_at_segments_ok Hw Hb.
  - exact: compile_at_segments_ok Hw Hb.
  - exact: compile_poly_at_segments_ok Hw Hb. }
case Ec: compile_link_at E => [segs lbl'] /= ->.
apply: app_Forall; last exact: IH.
constructor; first by right.
by apply/Forall_forall => s Hs; left; move: Hf => /Forall_forall; apply.
Qed.
