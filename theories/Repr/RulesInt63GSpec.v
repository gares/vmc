(** * The specifications of the C handlers of the ten other operations on
      primitive integers

    The definitions that the specifications of the handlers of [addc],
    [addcarryc], [subc], [subcarryc], [mulc], [diveucl], [diveucl_21],
    [head0], [tail0] and [addmuldiv] (c/src/vm_int63.h) use, on top of the
    L3 model of these handlers ([ModelInt63.handler_i]: [hi_int_g],
    [hi_alloc_g], [hi_apply_g]):

    - [g_tag], [g_f0], [g_f1], [g_imm]: the tag and the fields of the
      block of a result ([ModelInt63.wres]), or the immediate;
    - [prim_apply1], [prim_apply3]: the fallback of [CheckInt1()] and
      [CheckInt3()], [*--sp = accu; accu = Field(rocq_global_data, *pc++)]
      followed by the code at [apply1] or [apply3] (rocq_interp.c:224-236,
      527-587), as [hi_apply_g] makes it (that of [CheckInt2()] is
      [RulesInt63Spec.prim_apply2]);
    - [i_run_g]: collections (the one that the allocation of the result
      may run, a separate step before the handler, as for MAKEBLOCK), a
      step of [handler_i], then collections (the stack check of the
      fallback), the postcondition of each [step_CHECK<OP>INT63];
    - the lemmas that build [i_run_g] from the postconditions of the parts
      of the handlers ([i_run_g_int], [i_run_g_alloc], [i_run_g_apply1],
      [i_run_g_apply2], [i_run_g_apply3]). *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap relations.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes Capacity PrimInt.
From VMC.Repr Require Import Model ModelInt63 RulesInt63Spec.
Local Open Scope Z_scope.

(** ** The results *)

Definition g_tag (r : wres) : Z := if r is WRblock t _ then t else 0.
Definition g_f0 (r : wres) : Z := if r is WRblock _ (f :: _) then f else 0.
Definition g_f1 (r : wres) : Z := if r is WRblock _ (_ :: f :: _) then f else 0.
Definition g_imm (r : wres) : Z := if r is WRimm v then v else 0.

(** The carries: a block of tag 1 ([C0]) or 2 ([C1]) with one field. *)
Lemma carry_shape pop na nb :
  pop = Int63addc ∨ pop = Int63addCarryC ∨ pop = Int63subc ∨ pop = Int63subCarryC →
  int63_exec_g pop [na; nb] =
    WRblock (if g_tag (int63_exec_g pop [na; nb]) =? 2 then 2 else 1) [g_f0 (int63_exec_g pop [na; nb])].
Proof.
  move=> Hp. rw /int63_exec_g /=.
  case: Hp => [->|[->|[->|->]]] /=; rw /carry_block;
    match goal with |- WRblock (if ?c then _ else _) _ = _ => by case: c end.
Qed.

Lemma carry_c_true (b : bool) : bool_decide (bool_to_Z b ≠ 0) = b.
Proof. by case: b. Qed.

(** The pairs: a block of tag 1 with two fields. *)
Lemma pair_shape pop args :
  pop = Int63mulc ∨ pop = Int63diveucl ∨ pop = Int63div21 →
  length args = prim_arity pop →
  int63_exec_g pop args = WRblock 1 [g_f0 (int63_exec_g pop args); g_f1 (int63_exec_g pop args)].
Proof.
  move=> Hp Hl.
  case: Hp Hl => [->|[->|->]]; case: args => [|a [|b [|c [|d args]]]] //= _; rw /int63_exec_g /=.
  - by case: (_ =? _).
  - by case: uint63_div21_word.
Qed.

(** The immediates: [head0], [tail0], [addmuldiv]. *)
Lemma imm_shape pop args :
  pop = Int63head0 ∨ pop = Int63tail0 ∨ pop = Int63addMulDiv →
  length args = prim_arity pop →
  int63_exec_g pop args = WRimm (g_imm (int63_exec_g pop args)).
Proof.
  move=> Hp Hl.
  by case: Hp Hl => [->|[->|->]]; case: args => [|a [|b [|c [|d args]]]].
Qed.

(** ** The fallbacks of [CheckInt1()] and [CheckInt3()] *)

Inductive prim_apply1 (prog : list Z) (gdp : iroots) : state → state → Prop :=
| pa1 pc stk accu env x h n bg gbl g c :
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
    closure_code (St pc stk accu env x h) g = Some c →
    prim_apply1 prog gdp (St pc stk accu env x h)
      (St c (accu :: WRet (pc + 1) :: env :: WInt x :: stk) g g 0 h).

Inductive prim_apply3 (prog : list Z) (gdp : iroots) : state → state → Prop :=
| pa3 pc y1 y2 rest accu env x h n bg gbl g c :
    operand prog pc = Some n → 0 ≤ n →
    ir_gdata gdp = WPtr bg → h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
    closure_code (St pc (y1 :: y2 :: rest) accu env x h) g = Some c →
    prim_apply3 prog gdp (St pc (y1 :: y2 :: rest) accu env x h)
      (St c (accu :: y1 :: y2 :: WRet (pc + 1) :: env :: WInt x :: rest) g g 2 h).

(** ** The postcondition of the handlers *)

Definition i_run_g (prog : list Z) (acc : Z) (gdp : iroots) (op : opcode) (σ σ2 : state) : Prop :=
  ∃ σa σb, rtc (gc_step_full gdp) σ σa ∧ handler_i prog acc gdp op σa σb ∧ rtc (gc_step_full gdp) σb σ2.

(** A collection whose roots contain those of a state, up to immediates. *)
Lemma collect_imm ws ws' h h' :
  collect ws h h' → (∀ w b, w ∈ ws' → word_blk w = Some b → w ∈ ws) → collect ws' h h'.
Proof.
  move=> [R [HR [Hc ->]]] Hsub. exists R. split_and! => //. move=> w b Hw Hb. apply: (HR w b) => //.
  exact: Hsub Hw Hb.
Qed.

Lemma i_run_g_int prog acc gdp op pop pc a bs rest e x h n :
  prim_op_of_opcode_g op = Some pop → length bs = (prim_arity pop - 1)%nat →
  int63_exec_g pop (a :: bs) = WRimm n →
  i_run_g prog acc gdp op (St pc (map WInt bs ++ rest) (WInt a) e x h) (St (pc + 1) rest (WInt n) e x h).
Proof.
  move=> Hop Hl He. exists (St pc (map WInt bs ++ rest) (WInt a) e x h), (St (pc + 1) rest (WInt n) e x h).
  split_and!; [exact: rtc_refl| |exact: rtc_refl]. exact: hi_int_g.
Qed.

Lemma i_run_g_alloc prog acc gdp op pop pc a bs rest e x h h2 b t ns ws :
  prim_op_of_opcode_g op = Some pop → length bs = (prim_arity pop - 1)%nat →
  int63_exec_g pop (a :: bs) = WRblock t ns →
  collect ws h h2 → (∀ w, w ∈ e :: rest ++ ir_list gdp → w ∈ ws) → h2 !! b = None →
  i_run_g prog acc gdp op (St pc (map WInt bs ++ rest) (WInt a) e x h)
    (St (pc + 1) rest (WPtr b) e x (<[b := Block t (map WInt ns)]> h2)).
Proof.
  move=> Hop Hl He Hc Hsub Hb.
  exists (St pc (map WInt bs ++ rest) (WInt a) e x h2),
    (St (pc + 1) rest (WPtr b) e x (<[b := Block t (map WInt ns)]> h2)).
  split_and!; [|exact: hi_alloc_g|exact: rtc_refl].
  apply: rtc_once. split; last done. apply: (collect_imm _ _ _ _ Hc) => w b' Hw Hwb.
  apply: Hsub. move: Hw. rw /st_roots /=.
  rw !elem_of_cons !elem_of_app.
  case=> [E|[E|[[Hw|Hw]|Hw]]]; [by subst|by left| |by right; left|by right; right].
  move: Hw => /list_elem_of_fmap [? [E _]]. by subst.
Qed.

Lemma i_run_g_apply1 prog acc gdp op pop σ σ' σ2 :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 1%nat →
  prim_apply1 prog gdp σ σ' → ¬ is_long σ.(st_accu) → rtc (gc_step_full gdp) σ' σ2 →
  i_run_g prog acc gdp op σ σ2.
Proof.
  move=> Hop Ha [pc stk accu env x h n bg gbl g c Hn Hn0 Hg Hgbl Hf Hc] /= Hl Hr.
  exists (St pc stk accu env x h), (St c (accu :: WRet (pc + 1) :: env :: WInt x :: stk) g g 0 h).
  split_and!; [exact: rtc_refl| |exact: Hr].
  have := hi_apply_g prog acc gdp op pop pc stk accu env x h n bg gbl g c [] stk Hop.
  rw Ha /=. apply=> //. by case: (is_long accu) Hl.
Qed.

Lemma i_run_g_apply2 prog acc gdp op pop pc y rest a e x h σ' σ2 :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 2%nat →
  prim_apply2 prog gdp (St pc (y :: rest) a e x h) σ' → ¬ (is_long a ∧ is_long y) →
  rtc (gc_step_full gdp) σ' σ2 →
  i_run_g prog acc gdp op (St pc (y :: rest) a e x h) σ2.
Proof.
  move=> Hop Ha Hp Hl Hr. inversion Hp as [pc' y' rest' accu env x' h' n bg gbl g c Hn Hn0 Hg Hgbl Hf Hc]; subst.
  eexists _, _. split_and!; [exact: rtc_refl| |exact: Hr].
  have := hi_apply_g prog acc gdp op pop pc (y :: rest) a e x h n bg gbl g c [y] rest Hop.
  rw Ha /=. apply=> //. move: Hl => H1 H2; apply: H1; move: H2. by case: (is_long a); case: (is_long y).
Qed.

Lemma i_run_g_apply3 prog acc gdp op pop pc y1 y2 rest a e x h σ' σ2 :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 3%nat →
  prim_apply3 prog gdp (St pc (y1 :: y2 :: rest) a e x h) σ' → ¬ (is_long a ∧ is_long y1 ∧ is_long y2) →
  rtc (gc_step_full gdp) σ' σ2 →
  i_run_g prog acc gdp op (St pc (y1 :: y2 :: rest) a e x h) σ2.
Proof.
  move=> Hop Ha Hp Hl Hr.
  inversion Hp as [pc' y1' y2' rest' accu env x' h' n bg gbl g c Hn Hn0 Hg Hgbl Hf Hc]; subst.
  eexists _, _. split_and!; [exact: rtc_refl| |exact: Hr].
  have := hi_apply_g prog acc gdp op pop pc (y1 :: y2 :: rest) a e x h n bg gbl g c [y1; y2] rest Hop.
  rw Ha /=. apply=> //. move: Hl => H1 H2; apply: H1; move: H2.
  by case: (is_long a); case: (is_long y1); case: (is_long y2).
Qed.

(** The results stay folded in the side conditions of the handlers (their
    unfolding, as large as the C computations, is left to the tactics of
    RulesInt63G.v). *)
(** The carry of [uint63_mulc]: [lr += l; if (lr < l) { hr++; }], on
    [(lr, hr)] (as the lets of [uint63_mulc_word]). *)
Definition mulc_carry_lr (lr l : Z) : Z := w64 (lr + l).
Definition mulc_carry_hr (lr hr l : Z) : Z := if w64 (lr + l) <? l then w64 (hr + 1) else hr.

(** [uint63_mulc] on [x >> 1] and [y >> 1], with the expressions of the C
    (the arithmetic of [uint64_t] modulo [2^64]): the high and low halves. *)
Definition mulc_c (x y : Z) : Z * Z :=
  let lx0 := Z.land x 4294967295 in
  let ly0 := Z.land y 4294967295 in
  let hx := Z.shiftr x 32 in
  let hy := Z.shiftr y 32 in
  let hr0 := (hx * hy) mod 2 ^ 64 in
  let lr0 := (lx0 * ly0) mod 2 ^ 64 in
  let lx1 := (lx0 * hy) mod 2 ^ 64 in
  let ly1 := (ly0 * hx) mod 2 ^ 64 in
  let hr1 := (hr0 + (Z.shiftr lx1 32 + Z.shiftr ly1 32) mod 2 ^ 64) mod 2 ^ 64 in
  let lx2 := (Z.shiftl lx1 32) mod 2 ^ 64 in
  let lr1 := mulc_carry_lr lr0 lx2 in
  let hr2 := mulc_carry_hr lr0 hr1 lx2 in
  let ly2 := (Z.shiftl ly1 32) mod 2 ^ 64 in
  let lr2 := mulc_carry_lr lr1 ly2 in
  let hr3 := mulc_carry_hr lr1 hr2 ly2 in
  (Z.lor ((Z.shiftl hr3 1) mod 2 ^ 64) (Z.shiftr lr2 63), lr2).

(** One iteration of the loop of [uint63_div21_aux] ([div21_loop]):
    the new [nl], [nh] and [q]. *)
Definition d21_nl (nl : Z) : Z := w64 (Z.shiftl nl 1).
Definition d21_nh0 (nh nl : Z) : Z := w64 (Z.lor (Z.shiftl nh 1) (Z.shiftr (d21_nl nl) 63)).
Definition d21_nh (y nh nl : Z) : Z :=
  if y <=? d21_nh0 nh nl then w64 (d21_nh0 nh nl - y) else d21_nh0 nh nl.
Definition d21_q (y nh nl q : Z) : Z :=
  if y <=? d21_nh0 nh nl then Z.lor (w64 (Z.shiftl q 1)) 1 else w64 (Z.shiftl q 1).

Lemma div21_loop_S k y nh nl q :
  div21_loop (S k) y nh nl q = div21_loop k y (d21_nh y nh nl) (d21_nl nl) (d21_q y nh nl q).
Proof. rw /= /d21_nh /d21_q /d21_nh0 /d21_nl. by case: (_ <=? _). Qed.

Global Arguments g_tag : simpl never.
Global Arguments g_f0 : simpl never.
Global Arguments g_f1 : simpl never.
Global Arguments g_imm : simpl never.
Global Arguments int63_exec_g : simpl never.
Global Arguments head0_step : simpl never.
Global Arguments tail0_step : simpl never.
Global Arguments mulc_carry_lr : simpl never.
Global Arguments mulc_carry_hr : simpl never.
Global Arguments mulc_c : simpl never.
Global Arguments div21_loop : simpl never.
Global Arguments uint63_mulc_word : simpl never.
Global Arguments uint63_div21_word : simpl never.
Global Arguments d21_nl : simpl never.
Global Arguments d21_nh0 : simpl never.
Global Arguments d21_nh : simpl never.
Global Arguments d21_q : simpl never.
