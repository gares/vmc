(** * Lithium rules and tactics for the handlers of the ten other operations
      on primitive integers (c/src/vm_int63.c) *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect Utf8.
From stdpp Require Import relations.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes PrimInt.
From VMC.Repr Require Import Model ModelSlice ModelFix ModelInt63 RulesInt63Spec RulesInt63GSpec Types Rules
  RulesSlice RulesClosure RulesInt63.
Local Open Scope Z_scope.
Set Default Proof Using "Type".

(** ** The fallbacks [prim_apply1] and [prim_apply3] *)

(** The stack of [step_APPLY3] after the push of [accu] on
    [y1 :: y2 :: rest] (as [RulesInt63.simpl_and_int63_push_stack]). *)
Global Instance simpl_and_int63_push_stack3 (c : nat) (stk ws : list word) :
  SimplAndUnsafe ((c - S (S (length stk)) - 1)%nat = (c - length ws)%nat)
    (∃ w1 w2 w3, ws = w1 :: w2 :: w3 :: stk).
Proof. split => -[w1 [w2 [w3 ->]]] /=. lia. Qed.

Lemma prim_apply1_post prog gdp pc rest a e x h n bg gbl g c H2 :
  0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg →
  h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
  handler prog APPLY1 (St (pc + 1) (a :: rest) g e x h)
    (St c (a :: WRet (pc + 1) :: e :: WInt x :: rest) g g 0 h) →
  collect (g :: g :: a :: WRet (pc + 1) :: e :: WInt x :: rest ++ ir_list gdp) h H2 →
  ∃ σ', prim_apply1 prog gdp (St pc rest a e x h) σ' ∧
    rtc (gc_step_full gdp) σ' (St c (a :: WRet (pc + 1) :: e :: WInt x :: rest) g g 0 H2).
Proof.
  move=> Hpc Hn Hn0 Hg Hgbl Hf Hh Hc.
  have Hcc : closure_code (St pc rest a e x h) g = Some c.
  { inversion Hh; subst; try done;
    match goal with
    | H : closure_code _ _ = Some _ |- closure_code _ _ = Some _ => exact H
    | H : (_, _) ∈ _ |- _ => exfalso; move: H; rw !elem_of_cons elem_of_nil; naive_solver
    end. }
  eexists. split.
  - apply: (pa1 prog gdp pc rest a e x h n bg gbl g c) => //. exact: operand_lookup.
  - apply: rtc_once. by split.
Qed.

Lemma prim_apply3_post prog gdp pc y1 y2 rest a e x h n bg gbl g c H2 :
  0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → ir_gdata gdp = WPtr bg →
  h !! bg = Some gbl → gbl.(blk_fields) !! Z.to_nat n = Some g →
  handler prog APPLY3 (St (pc + 1) (a :: y1 :: y2 :: rest) g e x h)
    (St c (a :: y1 :: y2 :: WRet (pc + 1) :: e :: WInt x :: rest) g g 2 h) →
  collect (g :: g :: a :: y1 :: y2 :: WRet (pc + 1) :: e :: WInt x :: rest ++ ir_list gdp) h H2 →
  ∃ σ', prim_apply3 prog gdp (St pc (y1 :: y2 :: rest) a e x h) σ' ∧
    rtc (gc_step_full gdp) σ' (St c (a :: y1 :: y2 :: WRet (pc + 1) :: e :: WInt x :: rest) g g 2 H2).
Proof.
  move=> Hpc Hn Hn0 Hg Hgbl Hf Hh Hc.
  have Hcc : closure_code (St pc (y1 :: y2 :: rest) a e x h) g = Some c.
  { inversion Hh; subst; try done;
    match goal with
    | H : closure_code _ _ = Some _ |- closure_code _ _ = Some _ => exact H
    | H : (_, _) ∈ _ |- _ => exfalso; move: H; rw !elem_of_cons elem_of_nil; naive_solver
    end. }
  eexists. split.
  - apply: (pa3 prog gdp pc y1 y2 rest a e x h n bg gbl g c) => //. exact: operand_lookup.
  - apply: rtc_once. by split.
Qed.

Ltac int63g_apply_side :=
  unfold apply2_pre in *; vm_refine_destruct; int63_same_lookups;
  first
  [ by vm_normalize_lia
  | match goal with H : ?l !! ?i = Some _ |- context [length ?l] =>
      have := lookup_lt_Some _ _ _ H; lia end
  | (do 6 eexists; split_and!; [reflexivity|reflexivity|eassumption..]); done
  | (do 8 eexists; split_and!; [reflexivity|reflexivity|eassumption..]); done
  | match goal with
    | Hh : handler _ APPLY1 _ _, Hc : collect _ _ _ |- _ =>
        apply: prim_apply1_post; [| | |eassumption..]; done
    | Hh : handler _ APPLY3 _ _, Hc : collect _ _ _ |- _ =>
        apply: prim_apply3_post; [| | |eassumption..]; done
    end ].

(** ** The results of the functions of rocq_uint63_native.h *)

Lemma long_val_odd v : Z.odd v = true → 2 * long_val v + 1 = s64 v.
Proof. move=> H. rw /long_val. apply: odd_shiftr1. by rw odd_s64. Qed.

Lemma w64_w64 z : w64 (w64 z) = w64 z.
Proof. by rw /w64 Zmod_mod. Qed.

Lemma shiftl_mod_idemp a s : 0 ≤ s → (Z.shiftl (a mod 2 ^ 64) s) mod 2 ^ 64 = (Z.shiftl a s) mod 2 ^ 64.
Proof. move=> Hs. rw !Z.shiftl_mul_pow2 //. by rw Zmult_mod_idemp_l. Qed.

Lemma odd_lor_r a b : Z.odd b = true → Z.odd (Z.lor a b) = true.
Proof. move=> H. by rw -Z.bit0_odd Z.lor_spec !Z.bit0_odd H Bool.orb_true_r. Qed.

Lemma eqb_0_r x : 0 = x → (x =? 0) = true.
Proof. by move=> <-. Qed.

Lemma eqb_0_r_false x : 0 ≠ x → (x =? 0) = false.
Proof. move=> H. apply/Z.eqb_neq. by move=> E; apply: H. Qed.

Ltac int63g_odd :=
  repeat first [ done | rw odd_w64 | rw odd_val_long | apply: odd_lor_r
               | match goal with |- context [if ?c then _ else _] => case: c end
               | rw /uint63_zero ].

(** The results, unfolded. *)
Lemma int63_exec_g_mulc a b :
  int63_exec_g Int63mulc [a; b] =
    WRblock 1 [long_val (uint63_mulc_word (val_long a) (val_long b)).1;
               long_val (uint63_mulc_word (val_long a) (val_long b)).2].
Proof. rw /int63_exec_g /=. by case: uint63_mulc_word. Qed.

Lemma int63_exec_g_div21 a b c :
  int63_exec_g Int63div21 [a; b; c] =
    WRblock 1 [long_val (uint63_div21_word (val_long a) (val_long b) (val_long c)).1;
               long_val (uint63_div21_word (val_long a) (val_long b) (val_long c)).2].
Proof. rw /int63_exec_g /=. by case: uint63_div21_word. Qed.

Lemma uint63_div21_word_eq xh xl y :
  uint63_div21_word xh xl y =
    if w64 y <=? w64 xh then (val_long 0, val_long 0)
    else (val_long (div21_loop 63 (uint63_of_value y) (uint63_of_value xh) (uint63_of_value xl) 0).1,
          val_long (div21_loop 63 (uint63_of_value y) (uint63_of_value xh) (uint63_of_value xl) 0).2).
Proof. rw /uint63_div21_word. case: (_ <=? _) => //. by case: div21_loop. Qed.

Ltac int63g_unfold :=
  rw ?int63_exec_g_mulc ?int63_exec_g_div21 ?uint63_div21_word_eq;
  unfold int63_exec_g, g_tag, g_f0, g_f1, g_imm in *;
  cbn [int63_word_g wres_long List.map carry_block fst snd] in *;
  repeat match goal with |- context [wres_long (if ?c then _ else _)] =>
    let E := fresh "E" in destruct c eqn:E; cbn [wres_long List.map] end;
  try (match goal with |- context [uint63_mulc_word] => unfold uint63_mulc_word; cbv zeta; cbn [fst snd] end);
  repeat match goal with
  | |- context [fst (if ?a <=? ?b then _ else _)] => destruct (Z.leb_spec a b); cbn [fst snd]
  | |- context [snd (if ?a <=? ?b then _ else _)] => destruct (Z.leb_spec a b); cbn [fst snd]
  end.

(** [0 ≤ x ≫ k ≫ ...] *)
Ltac int63g_nonneg :=
  match goal with |- 0 ≤ Z.shiftr _ _ => idtac end;
  unfold w64 in *; repeat apply/Z.shiftr_nonneg; apply: (proj1 (Z.mod_pos_bound _ _ _)); lia.

(** [uint63_head0], [uint63_tail0]: on each path of the C, the tests of the
    model are those of the C, in the same order; the count is a constant. *)
Ltac int63g_masks :=
  repeat match goal with |- context [Z.land ?x ?m] =>
    tryif int63_is_num m then fail else (let m' := eval vm_compute in m in change m with m') end.

Ltac int63g_bits :=
  match goal with |- context [uint63_head0_word] => idtac | |- context [uint63_tail0_word] => idtac end;
  unfold uint63_head0_word, uint63_tail0_word, head0_step, tail0_step, val_long, uint63_of_value, w64 in *;
  rw ?Zmod_mod;
  repeat (int63g_masks;
    match goal with
    | H : 0 = Z.land ?x ?m |- context [Z.land ?x ?m =? 0] => rw (eqb_0_r _ H)
    | H : 0 ≠ Z.land ?x ?m |- context [Z.land ?x ?m =? 0] => rw (eqb_0_r_false _ H)
    end; cbv beta iota zeta);
  vm_compute; reflexivity.

(** [uint63_addmuldiv] when [shiftby < 64]. *)
Ltac int63g_addmuldiv :=
  match goal with |- s64 (Z.lor _ _) = 2 * long_val (uint63_addmuldiv_word _ _ _) + 1 => idtac end;
  rw long_val_odd; last (by rw /uint63_addmuldiv_word; int63g_odd);
  rw /uint63_addmuldiv_word /uint63_of_value /val_long !w64_w64;
  match goal with H : (?s ?= 64) = Lt |- _ =>
    assert (Hs : 0 ≤ s < 64) by
      (split; [apply/Z.shiftr_nonneg; rw /w64; apply: (proj1 (Z.mod_pos_bound _ _ _)); lia
              |by move/Z.compare_lt_iff: H]);
    case: (Z.leb_spec 64 s) => ?; [lia|]
  end;
  f_equal; f_equal; [rw shiftl_mod_idemp; [done|lia] | rw (Z.mod_small (63 - _)) //; lia].

(** [uint63_addmuldiv] when [shiftby >= 64]. *)
Ltac int63g_addmuldiv0 :=
  match goal with |- _ = 2 * long_val (uint63_addmuldiv_word _ _ _) + 1 => idtac end;
  unfold uint63_addmuldiv_word; rw /uint63_of_value /val_long !w64_w64;
  case: Z.leb_spec => ?; [by vm_compute|lia].

(** [rocq_head0_step], [rocq_tail0_step]: one step. *)
Ltac int63g_step0 :=
  unfold head0_step, tail0_step in *; cbn [fst snd] in *;
  repeat match goal with
  | H : 0 = Z.land ?x ?m |- context [Z.land ?x ?m =? 0] => rw (eqb_0_r _ H)
  | H : 0 ≠ Z.land ?x ?m |- context [Z.land ?x ?m =? 0] => rw (eqb_0_r_false _ H)
  | H : Z.land ?x ?m = 0 |- context [Z.land ?x ?m =? 0] => rw H
  | H : Z.land ?x ?m ≠ 0 |- context [Z.land ?x ?m =? 0] => rw (proj2 (Z.eqb_neq _ _) H)
  end; cbn [fst snd];
  first [ lia | done | unfold w64; done
        | apply/Z.shiftr_nonneg; lia ].

Lemma head0_step_eta m k xr : head0_step m k (xr.1, xr.2) = head0_step m k xr.
Proof. by case: xr. Qed.
Lemma tail0_step_eta m k xr : tail0_step m k (xr.1, xr.2) = tail0_step m k xr.
Proof. by case: xr. Qed.

Lemma head0_step_r m k xr : 0 ≤ k → xr.2 ≤ (head0_step m k xr).2 ≤ xr.2 + k.
Proof. case: xr => x r /= ?. rw /head0_step. case: (_ =? _) => /=; lia. Qed.
Lemma tail0_step_r m k xr : 0 ≤ k → xr.2 ≤ (tail0_step m k xr).2 ≤ xr.2 + k.
Proof. case: xr => x r /= ?. rw /tail0_step. case: (_ =? _) => /=; lia. Qed.

Lemma long_val_head0 x :
  long_val (uint63_head0_word x) =
    (head0_step (2 ^ 63) 1 (head0_step (2 ^ 64 - 2 ^ 62) 2 (head0_step (2 ^ 64 - 2 ^ 60) 4
      (head0_step (2 ^ 64 - 2 ^ 56) 8 (head0_step (2 ^ 64 - 2 ^ 48) 16
        (head0_step (2 ^ 64 - 2 ^ 32) 32 (w64 x, 0))))))).2.
Proof.
  rw /uint63_head0_word. apply: long_val_val_long. rw /tagged_min /tagged_max.
  have H1 := head0_step_r (2 ^ 64 - 2 ^ 32) 32 (w64 x, 0) ltac:(lia).
  set x1 := head0_step _ 32 _ in H1 *.
  have H2 := head0_step_r (2 ^ 64 - 2 ^ 48) 16 x1 ltac:(lia).
  set x2 := head0_step _ 16 x1 in H2 *.
  have H3 := head0_step_r (2 ^ 64 - 2 ^ 56) 8 x2 ltac:(lia).
  set x3 := head0_step _ 8 x2 in H3 *.
  have H4 := head0_step_r (2 ^ 64 - 2 ^ 60) 4 x3 ltac:(lia).
  set x4 := head0_step _ 4 x3 in H4 *.
  have H5 := head0_step_r (2 ^ 64 - 2 ^ 62) 2 x4 ltac:(lia).
  set x5 := head0_step _ 2 x4 in H5 *.
  have H6 := head0_step_r (2 ^ 63) 1 x5 ltac:(lia).
  set x6 := head0_step _ 1 x5 in H6 *.
  simpl in H1. lia.
Qed.

Lemma long_val_tail0 x :
  long_val (uint63_tail0_word x) =
    (tail0_step 1 1 (tail0_step (2 ^ 2 - 1) 2 (tail0_step (2 ^ 4 - 1) 4
      (tail0_step (2 ^ 8 - 1) 8 (tail0_step (2 ^ 16 - 1) 16
        (tail0_step (2 ^ 32 - 1) 32 (uint63_of_value x, 0))))))).2.
Proof.
  rw /uint63_tail0_word. apply: long_val_val_long. rw /tagged_min /tagged_max.
  have H1 := tail0_step_r (2 ^ 32 - 1) 32 (uint63_of_value x, 0) ltac:(lia).
  set x1 := tail0_step _ 32 _ in H1 *.
  have H2 := tail0_step_r (2 ^ 16 - 1) 16 x1 ltac:(lia).
  set x2 := tail0_step _ 16 x1 in H2 *.
  have H3 := tail0_step_r (2 ^ 8 - 1) 8 x2 ltac:(lia).
  set x3 := tail0_step _ 8 x2 in H3 *.
  have H4 := tail0_step_r (2 ^ 4 - 1) 4 x3 ltac:(lia).
  set x4 := tail0_step _ 4 x3 in H4 *.
  have H5 := tail0_step_r (2 ^ 2 - 1) 2 x4 ltac:(lia).
  set x5 := tail0_step _ 2 x4 in H5 *.
  have H6 := tail0_step_r (1) 1 x5 ltac:(lia).
  set x6 := tail0_step _ 1 x5 in H6 *.
  simpl in H1. lia.
Qed.

(** A step of the model is a step of the C ([rocq_head0_step],
    [rocq_tail0_step] return it as [(x2, r2)]) when the masks and the
    arguments are equal (the C's masks are numerals). *)
Lemma head0_step_conv m m' k xr xr' p :
  m = m' → xr = xr' → head0_step m k xr = p → head0_step m' k xr' = p.
Proof. by move=> <- <-. Qed.
Lemma tail0_step_conv m m' k xr xr' p :
  m = m' → xr = xr' → tail0_step m k xr = p → tail0_step m' k xr' = p.
Proof. by move=> <- <-. Qed.

(** [uint63_head0], [uint63_tail0]: the six steps are those of the model,
    rewritten from the innermost one (the counts [k] tell the steps apart). *)
Ltac int63g_count :=
  match goal with |- _ = 2 * g_imm (int63_exec_g ?op _) + 1 =>
    first [ unify op Int63head0 | unify op Int63tail0 ] end;
  unfold int63_exec_g, g_imm; cbn [int63_word_g wres_long List.map];
  rw ?long_val_head0 ?long_val_tail0;
  repeat match goal with
  | H : head0_step ?m ?k ?xr = _ |- context [head0_step ?m' ?k ?xr'] =>
      rw (head0_step_conv m m' k xr xr' _ ltac:(reflexivity)
            ltac:(by rw /uint63_of_value /val_long ?w64_w64) H)
  | H : tail0_step ?m ?k ?xr = _ |- context [tail0_step ?m' ?k ?xr'] =>
      rw (tail0_step_conv m m' k xr xr' _ ltac:(reflexivity)
            ltac:(by rw /uint63_of_value /val_long ?w64_w64) H)
  end;
  cbn [fst snd]; first [ reflexivity | lia | int63_arith ].

(** [rocq_uint63_div], [rocq_uint63_mod] (the division of
    [CHECKDIVEUCLINT63] by a non-zero integer): the fields of the pair are
    the results of [CHECKDIVINT63], [CHECKMODINT63]. *)
Lemma diveucl_f0 a b : w64 (2 * b + 1) ≠ 1 →
  g_f0 (int63_exec_g Int63diveucl [a; b]) = int63_exec Int63div a b.
Proof.
  move=> H. rw /int63_exec_g /int63_exec /= /val_long /uint63_zero w64_w64.
  by case: Z.eqb_spec.
Qed.

Lemma diveucl_f1 a b : w64 (2 * b + 1) ≠ 1 →
  g_f1 (int63_exec_g Int63diveucl [a; b]) = int63_exec Int63mod a b.
Proof.
  move=> H. rw /int63_exec_g /int63_exec /= /val_long /uint63_zero w64_w64.
  by case: Z.eqb_spec.
Qed.

Ltac int63g_divmod :=
  first
  [ match goal with H : w64 (2 * ?b + 1) ≠ 1 |- _ = 2 * g_f0 (int63_exec_g Int63diveucl [_; ?b]) + 1 =>
      rw (diveucl_f0 _ _ H) int63_exec_val end
  | match goal with H : w64 (2 * ?b + 1) ≠ 1 |- _ = 2 * g_f1 (int63_exec_g Int63diveucl [_; ?b]) + 1 =>
      rw (diveucl_f1 _ _ H) int63_exec_val end
  | idtac ];
  int63_arith.

Lemma shiftr_w64_bound a k : 0 ≤ k → 0 ≤ Z.shiftr (w64 a) k < 2 ^ 64.
Proof.
  move=> Hk. rw /w64 Z.shiftr_div_pow2 //.
  have Hm := Z.mod_pos_bound a (2 ^ 64) ltac:(lia). have Hp := Z.pow_pos_nonneg 2 k ltac:(lia) Hk.
  split; first by apply: Z.div_pos; lia.
  apply: Z.le_lt_trans (proj2 Hm). apply: Z.div_le_upper_bound; nia.
Qed.

Lemma w64_lor_r a b : 0 ≤ b < 2 ^ 64 → w64 (Z.lor a b) = Z.lor (w64 a) b.
Proof.
  move=> Hb. rw /w64 -!Z.land_ones // Z.land_lor_distr_l. f_equal. rw Z.land_ones // Z.mod_small //.
Qed.

(** [rocq_mulc_carry], [rocq_div21_step]: the C decides the test of the
    model. *)
Ltac int63g_helper :=
  unfold mulc_carry_lr, mulc_carry_hr, d21_nh, d21_q, d21_nh0, d21_nl in *; cbn [fst snd] in *;
  repeat match goal with |- context [w64 (Z.lor ?a ?b)] =>
    rw (w64_lor_r a b); last (by apply: shiftr_w64_bound; lia) end;
  unfold w64 in *;
  repeat match goal with H : (?a ?= ?b) = Lt |- _ => change (a < b) in H end;
  first [ done | case: Z.leb_spec => ?; first [done | lia] | case: Z.ltb_spec => ?; first [done | lia] ].

(** [Val_long(n)] of a [uint64_t], as [rocq_value_of_u64((n << 1) mod 2^64) + 1]. *)
Lemma s64_shiftl1 a : s64 ((a ≪ 1) mod 2 ^ 64) + 1 = s64 (w64 (2 * a + 1)).
Proof.
  rw Z.shiftl_mul_pow2 // Z.pow_1_r /s64 /w64 !Zmod_mod.
  have Hb := Z.mod_pos_bound a (2 ^ 63) ltac:(lia).
  have He : (a * 2) mod 2 ^ 64 = 2 * (a mod 2 ^ 63).
  { rw (Z.mul_comm a 2). have -> : 2 ^ 64 = 2 * 2 ^ 63 by done. rw Z.mul_mod_distr_l //. }
  have Ho : (2 * a + 1) mod 2 ^ 64 = 2 * (a mod 2 ^ 63) + 1.
  { have -> : 2 ^ 64 = 2 * 2 ^ 63 by done. rw Z.add_mod // Z.mul_mod_distr_l //.
    rw (Z.mod_small 1) // Z.mod_small //; lia. }
  rw He Ho. case: Z.ltb_spec => ?; case: Z.ltb_spec => ?; lia.
Qed.

(** [uint63_mulc]: the model on the expressions of the C. *)
Lemma uint63_mulc_word_c a b :
  uint63_mulc_word (val_long a) (val_long b) =
    (val_long (mulc_c (Z.shiftr (w64 (2 * a + 1)) 1) (Z.shiftr (w64 (2 * b + 1)) 1)).1,
     val_long (mulc_c (Z.shiftr (w64 (2 * a + 1)) 1) (Z.shiftr (w64 (2 * b + 1)) 1)).2).
Proof.
  rw /uint63_mulc_word /mulc_c /uint63_of_value /val_long !w64_w64 /=.
  rw (w64_lor_r _ (Z.shiftr (w64 _) 63)); last by apply: shiftr_w64_bound; lia.
  change (2 ^ 32 - 1) with 4294967295.
  have E : ∀ p q r, (p + q + r) mod 2 ^ 64 = (p + (q + r) mod 2 ^ 64) mod 2 ^ 64.
  { move=> *. by rw Zplus_mod_idemp_r Z.add_assoc. }
  rw /mulc_carry_lr /mulc_carry_hr /w64 !E. reflexivity.
Qed.

(** [Val_long_u64(n)] is in range. *)
Lemma s64_shiftl1_range a :
  min_int i64 ≤ s64 ((a ≪ 1) mod 2 ^ 64) + 1 ∧ s64 ((a ≪ 1) mod 2 ^ 64) + 1 ≤ max_int i64.
Proof.
  rw s64_shiftl1. have := s64_bounds (w64 (2 * a + 1)).
  have -> : min_int i64 = - 2 ^ 63 by done. have -> : max_int i64 = 2 ^ 63 - 1 by done. lia.
Qed.

Ltac int63g_mulc :=
  first
  [ match goal with |- min_int u64 ≤ Z.land _ _ =>
      (have -> : min_int u64 = 0 by done); apply Z.land_nonneg; right; lia end
  | match goal with |- min_int i64 ≤ s64 ((?a ≪ 1) mod 2 ^ 64) + 1 => exact: (proj1 (s64_shiftl1_range a)) end
  | match goal with |- s64 ((?a ≪ 1) mod 2 ^ 64) + 1 ≤ max_int i64 => exact: (proj2 (s64_shiftl1_range a)) end
  | match goal with |- _ = 2 * _ (int63_exec_g Int63mulc _) + 1 => idtac end;
    rw int63_exec_g_mulc uint63_mulc_word_c /g_f0 /g_f1 /= long_val_odd;
    [ rw -s64_shiftl1; reflexivity | int63g_odd; try by rw Z.add_comm Z.odd_add_mul_2 ] ].

(** [uint63_div21_aux]: the loop invariant (one more iteration of
    [div21_loop]) and the results after the 63 iterations. *)
Ltac int63g_d21 :=
  match goal with H : div21_loop ?k _ _ _ _ = div21_loop 63%nat _ _ _ _ |- _ =>
    first
    [ match goal with |- div21_loop ?k' _ _ _ _ = _ =>
        rw -H; (have -> : k = S k' by lia); by rw div21_loop_S end
    | rw int63_exec_g_div21 /g_f0 /g_f1 /= uint63_div21_word_eq;
      rw /val_long /uint63_of_value !w64_w64; rw /uint63_of_value in H;
      case: Z.leb_spec => ?; [lia|];
      rw -H /=; (have -> : k = 0%nat by lia);
      rw /= long_val_odd;
      [ by rw s64_shiftl1 | int63g_odd; try by rw Z.add_comm Z.odd_add_mul_2 ] ]
  end.

Ltac int63g_arith :=
  first [ int63g_nonneg | int63g_count | int63g_d21 | int63g_mulc | int63g_unfold; first [ int63g_bits | int63g_addmuldiv | int63g_addmuldiv0 | int63_arith ] ].

(** ** The parts of the handlers *)

Ltac int63g_alloc_side := rw ?carry_c_true; done.

Ltac int63g_body_side :=
  unfold word_int in *;
  try (match goal with |- WInt _ = WInt _ => f_equal end);
  first
  [ match goal with |- bool_to_Z _ = bool_to_Z (bool_decide _) => idtac end;
    f_equal; int63g_unfold; let Hc := fresh "Hc" in
    case_bool_decide as Hc; int63_bools => //=; exfalso; revert Hc; int63_arith
  | match goal with |- ?n = g_f0 ?r => enough (2 * n + 1 = 2 * g_f0 r + 1) by lia end; int63g_unfold; int63_arith
  | match goal with |- ?n = g_f1 ?r => enough (2 * n + 1 = 2 * g_f1 r + 1) by lia end; int63g_unfold; int63_arith
  | match goal with |- ?n = g_imm ?r => enough (2 * n + 1 = 2 * g_imm r + 1) by lia end; int63g_unfold; int63_arith
  | int63g_unfold; int63_arith ].

(** ** The handlers *)

Lemma i_run_g_carry prog acc gdp op pop pc na nb rest e x h h2 b ws t f :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 2%nat →
  int63_exec_g pop [na; nb] = WRblock t [f] →
  collect ws h h2 → (∀ w, w ∈ e :: rest ++ ir_list gdp → w ∈ ws) → h2 !! b = None →
  i_run_g prog acc gdp op (St pc (WInt nb :: rest) (WInt na) e x h)
    (St (pc + 1) rest (WPtr b) e x (<[b := Block t [WInt f]]> h2)).
Proof.
  move=> Hop Ha He Hc Hs Hb.
  apply: (i_run_g_alloc prog acc gdp op pop pc na [nb] rest e x h h2 b t [f] ws) => //. by rw Ha.
Qed.

Lemma i_run_g_pair2 prog acc gdp op pop pc na nb rest e x h h2 b ws t f0 f1 :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 2%nat →
  int63_exec_g pop [na; nb] = WRblock t [f0; f1] →
  collect ws h h2 → (∀ w, w ∈ e :: rest ++ ir_list gdp → w ∈ ws) → h2 !! b = None →
  i_run_g prog acc gdp op (St pc (WInt nb :: rest) (WInt na) e x h)
    (St (pc + 1) rest (WPtr b) e x (<[b := Block t [WInt f0; WInt f1]]> h2)).
Proof.
  move=> Hop Ha He Hc Hs Hb.
  apply: (i_run_g_alloc prog acc gdp op pop pc na [nb] rest e x h h2 b t [f0; f1] ws) => //. by rw Ha.
Qed.

Lemma i_run_g_pair3 prog acc gdp op pop pc na n1 n2 rest e x h h2 b ws t f0 f1 :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 3%nat →
  int63_exec_g pop [na; n1; n2] = WRblock t [f0; f1] →
  collect ws h h2 → (∀ w, w ∈ e :: rest ++ ir_list gdp → w ∈ ws) → h2 !! b = None →
  i_run_g prog acc gdp op (St pc (WInt n1 :: WInt n2 :: rest) (WInt na) e x h)
    (St (pc + 1) rest (WPtr b) e x (<[b := Block t [WInt f0; WInt f1]]> h2)).
Proof.
  move=> Hop Ha He Hc Hs Hb.
  apply: (i_run_g_alloc prog acc gdp op pop pc na [n1; n2] rest e x h h2 b t [f0; f1] ws) => //. by rw Ha.
Qed.

Lemma i_run_g_imm1 prog acc gdp op pop pc na stk e x h n :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 1%nat →
  int63_exec_g pop [na] = WRimm n →
  i_run_g prog acc gdp op (St pc stk (WInt na) e x h) (St (pc + 1) stk (WInt n) e x h).
Proof.
  move=> Hop Ha He. apply: (i_run_g_int prog acc gdp op pop pc na [] stk e x h n) => //. by rw Ha.
Qed.

Lemma i_run_g_imm3 prog acc gdp op pop pc na n1 n2 rest e x h n :
  prim_op_of_opcode_g op = Some pop → prim_arity pop = 3%nat →
  int63_exec_g pop [na; n1; n2] = WRimm n →
  i_run_g prog acc gdp op (St pc (WInt n1 :: WInt n2 :: rest) (WInt na) e x h) (St (pc + 1) rest (WInt n) e x h).
Proof.
  move=> Hop Ha He. apply: (i_run_g_int prog acc gdp op pop pc na [n1; n2] rest e x h n) => //. by rw Ha.
Qed.

Ltac int63g_roots := first [eassumption | move=> ?; rw /ir_list; set_solver].

Ltac int63g_run :=
  first
  [ eapply i_run_g_carry; [reflexivity|reflexivity|(apply: carry_shape; naive_solver)|eassumption|int63g_roots|eassumption]
  | eapply i_run_g_pair2; [reflexivity|reflexivity|(apply: pair_shape; [naive_solver|reflexivity])|eassumption|int63g_roots|eassumption]
  | eapply i_run_g_pair3; [reflexivity|reflexivity|(apply: pair_shape; [naive_solver|reflexivity])|eassumption|int63g_roots|eassumption]
  | eapply i_run_g_imm1; [reflexivity|reflexivity|(apply: imm_shape; [naive_solver|reflexivity])]
  | eapply i_run_g_imm3; [reflexivity|reflexivity|(apply: imm_shape; [naive_solver|reflexivity])]
  | match goal with H : prim_apply1 _ _ _ ?σ', H2 : rtc _ ?σ' _ |- _ =>
      eapply i_run_g_apply1; [reflexivity|reflexivity|exact H|simpl; tauto|exact H2] end
  | match goal with H : prim_apply2 _ _ _ ?σ', H2 : rtc _ ?σ' _ |- _ =>
      eapply i_run_g_apply2; [reflexivity|reflexivity|exact H|simpl; tauto|exact H2] end
  | match goal with H : prim_apply3 _ _ _ ?σ', H2 : rtc _ ?σ' _ |- _ =>
      eapply i_run_g_apply3; [reflexivity|reflexivity|exact H|simpl; tauto|exact H2] end ].

(** The side conditions of [step_CHECK<OP>INT63]. *)
Ltac int63g_step_side :=
  int63_words; cbn [word_int] in *; rw ?carry_c_true;
  first
  [ match goal with H : ¬ _ → ?P |- ?P => apply: H; simpl; tauto end
  | (eexists; split_and!; first [reflexivity | lia])
  | (do 2 eexists; split_and!; first [reflexivity | lia])
  | (do 3 eexists; split_and!; first [reflexivity | lia])
  | (try move=> ?; int63g_run)
  | simpl; lia ].

(** The results of [uint63_mulc] are large terms, on which the generic
    solvers spend minutes: they are solved before those see them.
    [sidecond_hook] is redefined for every proof that loads this file
    (only the proofs of c/src/vm_int63.c do). *)
Ltac sidecond_hook ::=
  try (lazymatch goal with
       | |- context [mulc_carry_lr] =>
           solve [int63g_mulc | prepare_sideconditions; normalize_and_simpl_goal; int63g_mulc]
       end).
