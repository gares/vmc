(** * The handlers of fixpoints and of pointers into blocks of mutually
    recursive closures, in the shape of the C specifications (c/src/vm_ext.h,
    c/src/vm_fix.h), and the preconditions of these specifications derived
    from the handler relation ([Repr/Model.v], [handler_y]) and [c_ok]. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt ModelY.
Local Open Scope Z_scope.

Section handlers.
  Context (prog : list Z) (acc : Z) (gdp : iroots).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  (** ** ENVACC0..3, ENVACC, PUSHENVACC0..3, PUSHENVACC through [ptr_word] *)
  Lemma handler_envacc_n_ptr op n pc stk a e x h be k bl w m :
    (op, n) ∈ [(ENVACC0, 0%nat); (ENVACC1, 1%nat); (ENVACC2, 2%nat); (ENVACC3, 3%nat)] →
    e = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! m = Some w →
    m = (Z.to_nat k + 2 + n)%nat →
    handler_y prog acc gdp op (St pc stk a e x h) (St pc stk w e x h).
  Proof. move=> ? ? ? ? Hw Em. subst m. by apply: hy_envacc_n_ptr. Qed.

  Lemma handler_pushenvacc_n_ptr op n pc stk a e x h be k bl w m :
    (op, n) ∈ [(PUSHENVACC0, 0%nat); (PUSHENVACC1, 1%nat); (PUSHENVACC2, 2%nat); (PUSHENVACC3, 3%nat)] →
    e = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! m = Some w →
    m = (Z.to_nat k + 2 + n)%nat →
    handler_y prog acc gdp op (St pc stk a e x h) (St pc (a :: stk) w e x h).
  Proof. move=> ? ? ? ? Hw Em. subst m. by apply: hy_pushenvacc_n_ptr. Qed.

  Lemma handler_envacc_ptr pc stk a e x h n be k bl w m :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n →
    e = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! m = Some w →
    m = Z.to_nat (k + 2 + n) →
    handler_y prog acc gdp ENVACC (St pc stk a e x h) (St (pc + 1) stk w e x h).
  Proof. move=> ? ? ? ? ? ? Hw Em. subst m. apply: (hy_envacc_ptr prog acc gdp pc stk a e x h n be k bl w) => //. by apply: operand_lookup. Qed.

  Lemma handler_pushenvacc_ptr pc stk a e x h n be k bl w m :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n →
    e = ptr_word be k → 0 ≤ k → h !! be = Some bl → bl.(blk_fields) !! m = Some w →
    m = Z.to_nat (k + 2 + n) →
    handler_y prog acc gdp PUSHENVACC (St pc stk a e x h) (St (pc + 1) (a :: stk) w e x h).
  Proof. move=> ? ? ? ? ? ? Hw Em. subst m. apply: (hy_pushenvacc_ptr prog acc gdp pc stk a e x h n be k bl w) => //. by apply: operand_lookup. Qed.

  (** PUSHENVACCMANY, with the fields of [env] from its field on. *)
  Lemma handler_pushenvaccmany_env pc stk a e x h first size be k bl w :
    0 ≤ pc → prog !! Z.to_nat pc = Some first → prog !! Z.to_nat (pc + 1) = Some size →
    0 ≤ first → 1 ≤ size → e = ptr_word be k → 0 ≤ k → h !! be = Some bl →
    bl.(blk_fields) !! Z.to_nat (k + first + 2) = Some w →
    (Z.to_nat (k + first + 2 + size) ≤ length bl.(blk_fields))%nat →
    handler_y prog acc gdp PUSHENVACCMANY (St pc stk a e x h)
      (St (pc + 2) (penv_stk first size (env_fields h e) a stk) w e x h).
  Proof.
    move=> ? ? ? ? ? Ee ? Hbe ? ?.
    have -> : penv_stk first size (env_fields h e) a stk = penv_stk (k + first) size bl.(blk_fields) a stk.
    { rw Ee (env_fields_ptr_word _ _ _ _ Hbe) /penv_stk drop_drop.
      by have -> : (Z.to_nat k + Z.to_nat (first + 3) = Z.to_nat (k + first + 3))%nat by lia. }
    exact: handler_pushenvaccmany.
  Qed.
End handlers.

(** ** Preconditions *)
Section pre.
  Context (prog : list Z) (acc : Z) (gdp : iroots).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  Lemma pre_ENVACC_n_y op n pc stk a e x h σ' :
    (op, n) ∈ [(ENVACC0, 2%nat); (ENVACC1, 3%nat); (ENVACC2, 4%nat); (ENVACC3, 5%nat);
               (PUSHENVACC0, 2%nat); (PUSHENVACC1, 3%nat); (PUSHENVACC2, 4%nat); (PUSHENVACC3, 5%nat)] →
    handler_y prog acc gdp op (St pc stk a e x h) σ' →
    ∃ be k bl, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat k + n < length bl.(blk_fields))%nat.
  Proof.
    move=> Hop Hh. mem_inv Hop; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
      do 3 eexists; split_and!; try done;
      (have := lookup_lt_Some _ _ _ ltac:(eassumption)); lia.
  Qed.

  Lemma pre_ENVACC_y op pc stk a e x h σ' :
    op = ENVACC ∨ op = PUSHENVACC →
    handler_y prog acc gdp op (St pc stk a e x h) σ' → c_ok prog op (St pc stk a e x h) →
    ∃ n be k bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧
      e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧ (Z.to_nat (k + 2 + n) < length bl.(blk_fields))%nat ∧
      2 + n < 2 ^ 31.
  Proof.
    move=> [->|->] Hh Hc; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
      match goal with H : operand _ _ = Some _ |- _ => have Hc' := Hc _ H; case: (operand_inv _ _ _ H) => ? ? end;
      do 4 eexists; split_and!; try done; by apply: lookup_lt_Some.
  Qed.
End pre.

(** ** APPLY, APPLY1..4, RETURN on a pointer into a block ([ptr_word]):
    [Code_val] is the field the pointer points to. *)
Section apply.
  Context (prog : list Z).

  Lemma handler_apply_ptr pc stk b k e x h n bl c :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ k → h !! b = Some bl →
    bl.(blk_fields) !! Z.to_nat k = Some (WCode c) →
    handler prog APPLY (St pc stk (ptr_word b k) e x h)
      (St c stk (ptr_word b k) (ptr_word b k) (n - 1) h).
  Proof.
    move=> ? ? ? Hb Hf. apply: h_apply; first by apply: operand_lookup.
    exact: (closure_code_ptr_word (St pc stk (ptr_word b k) e x h) b k bl c).
  Qed.

  Lemma handler_apply_k_ptr op ws pc stk b k e x h bl c :
    (op, length ws) ∈ [(APPLY1, 1%nat); (APPLY2, 2%nat); (APPLY3, 3%nat); (APPLY4, 4%nat)] →
    0 ≤ k → h !! b = Some bl → bl.(blk_fields) !! Z.to_nat k = Some (WCode c) →
    handler prog op (St pc (ws ++ stk) (ptr_word b k) e x h)
      (St c (ws ++ [WRet pc; e; WInt x] ++ stk) (ptr_word b k) (ptr_word b k) (Z.of_nat (length ws) - 1) h).
  Proof.
    move=> Hop ? Hb Hf.
    have := h_apply_k prog op (length ws) pc (ws ++ stk) (ptr_word b k) e x h c Hop.
    rw take_app_length drop_app_length. apply; first by rw length_app; lia.
    exact: (closure_code_ptr_word (St pc (ws ++ stk) (ptr_word b k) e x h) b k bl c).
  Qed.

  Lemma handler_return_extra_ptr pc stk b k e x h n bl c :
    0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n → (Z.to_nat n ≤ length stk)%nat → 0 < x →
    0 ≤ k → h !! b = Some bl → bl.(blk_fields) !! Z.to_nat k = Some (WCode c) →
    handler prog RETURN (St pc stk (ptr_word b k) e x h)
      (St c (drop (Z.to_nat n) stk) (ptr_word b k) (ptr_word b k) (x - 1) h).
  Proof.
    move=> ? ? ? ? ? ? Hb Hf. apply: h_return_extra => //; first by apply: operand_lookup.
    exact: (closure_code_ptr_word (St pc stk (ptr_word b k) e x h) b k bl c).
  Qed.
End apply.

(** ** OFFSETCLOSURE1/n, PUSHOFFSETCLOSURE1/n *)
Section pre_offset.
  Context (prog : list Z) (acc : Z) (gdp : iroots).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  Lemma pre_OFFSETCLOSURE1 op pc stk a e x h σ' :
    op = OFFSETCLOSURE1 ∨ op = PUSHOFFSETCLOSURE1 →
    handler_y prog acc gdp op (St pc stk a e x h) σ' →
    ∃ be k bl, e = ptr_word be k ∧ h !! be = Some bl ∧ 0 ≤ k - 3 ∧ k < Z.of_nat (length bl.(blk_fields)).
  Proof.
    move=> [->|->] Hh; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end; by do 3 eexists.
  Qed.

  Lemma pre_OFFSETCLOSURE op pc stk a e x h σ' :
    op = OFFSETCLOSURE ∨ op = PUSHOFFSETCLOSURE →
    handler_y prog acc gdp op (St pc stk a e x h) σ' → c_ok prog op (St pc stk a e x h) →
    ∃ n be k bl, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ - 2 ^ 31 < 3 * n < 2 ^ 31 ∧
      e = ptr_word be k ∧ h !! be = Some bl ∧ 0 ≤ k < Z.of_nat (length bl.(blk_fields)) ∧
      0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields)).
  Proof.
    move=> [->|->] Hh Hc; inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
      match goal with H : operand _ _ = Some _ |- _ => have Hc' := Hc _ H; case: (operand_inv _ _ _ H) => ? ? end;
      do 4 eexists; split_and!; try done; lia.
  Qed.

  (** [hy_offsetclosure] and [hy_pushoffsetclosure] with the index of the
      result up to an arithmetic equality (the C computes [k - n * 3]). *)
  Lemma handler_offsetclosure pc stk a e x h n be k bl k' :
    operand prog pc = Some n →
    e = ptr_word be k → h !! be = Some bl → 0 ≤ k < Z.of_nat (length bl.(blk_fields)) →
    0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields)) → k' = k - 3 * n →
    handler_y prog acc gdp OFFSETCLOSURE (St pc stk a e x h) (St (pc + 1) stk (ptr_word be k') e x h).
  Proof. move=> ? ? ? ? ? ->. by apply: hy_offsetclosure. Qed.

  Lemma handler_pushoffsetclosure pc stk a e x h n be k bl k' :
    operand prog pc = Some n →
    e = ptr_word be k → h !! be = Some bl → 0 ≤ k < Z.of_nat (length bl.(blk_fields)) →
    0 ≤ k - 3 * n < Z.of_nat (length bl.(blk_fields)) → k' = k - 3 * n →
    handler_y prog acc gdp PUSHOFFSETCLOSURE (St pc stk a e x h) (St (pc + 1) (a :: stk) (ptr_word be k') e x h).
  Proof. move=> ? ? ? ? ? ->. by apply: hy_pushoffsetclosure. Qed.
End pre_offset.

(** ** GRABREC *)

(** The recursive argument read by [Is_accu]: an integer or a block of the
    heap, with a tag below 256 (the header byte read by [Tag_val]). *)
Definition grabrec_arg (h : gmap blk block) (w : word) : Prop :=
  match w with
  | WInt _ => True
  | WPtr b => ∃ bl, h !! b = Some bl ∧ 0 ≤ bl.(blk_tag) < 256
  | _ => False
  end.

(** The facts the three cases of GRABREC need, by case. *)
Definition grabrec_pre (h : gmap blk block) (stk : list word) (e : word) (x rp : Z) : Prop :=
  (rp ≤ x → 0 ≤ rp ∧ ∃ w, stk !! Z.to_nat rp = Some w ∧ grabrec_arg h w ∧
     (is_accu_word h w ≠ Some true →
        ∃ be k bl info, e = ptr_word be k ∧ 0 ≤ k ∧ h !! be = Some bl ∧
          bl.(blk_fields) !! Z.to_nat (k + 1) = Some (WInt info) ∧ - 2 ^ 31 + 2 ≤ info < 2 ^ 31 ∧
          0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields))) ∧
     (is_accu_word h w = Some true →
        ∃ c e' x' stk3, drop (Z.to_nat (x + 1)) stk = WRet c :: e' :: WInt x' :: stk3)) ∧
  (x < rp → 0 ≤ x ∧ ∃ c e' x' rest, drop (Z.to_nat (1 + x)) stk = WRet c :: e' :: WInt x' :: rest).

Lemma is_accu_word_arg h w b :
  is_accu_word h w = Some b → (∀ b' bl, w = WPtr b' → h !! b' = Some bl → 0 ≤ bl.(blk_tag) < 256) →
  grabrec_arg h w.
Proof.
  case: w => //= b'. case E: (h !! b') => [bl|] //= _ Ht. exists bl. split; [done|exact: Ht].
Qed.

Lemma drop_args3 {A} (l1 : list A) y l2 l3 n :
  n = (length l1 + S (length l2))%nat → drop n (l1 ++ y :: l2 ++ l3) = l3.
Proof. move=> ->. elim: l1 => [|a l1 IH] /=; [by rw drop_app_length|exact IH]. Qed.

Section pre_grabrec.
  Context (prog : list Z) (acc : Z) (gdp : iroots).

  Lemma pre_GRABREC pc stk a e x h σ' :
    handler_y prog acc gdp GRABREC (St pc stk a e x h) σ' → c_ok prog GRABREC (St pc stk a e x h) →
    ∃ rp, 2 ≤ pc ∧ pc + 2 ≤ Z.of_nat (length prog) ∧ prog !! Z.to_nat pc = Some rp ∧ rp + 3 < 2 ^ 31 ∧
      0 ≤ x ≤ tagged_max ∧ grabrec_pre h stk e x rp.
  Proof.
    move=> Hh Hc. rw /c_ok /= in Hc. case: Hc => Hpc [Hlen [Hx [Hrp Htag]]]. inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end;
      match goal with H : operand _ _ = Some ?r |- _ =>
        have := Hrp _ H; have Htg := fun b t fs => Htag _ b t fs H; case: (operand_inv _ _ _ H) => ? ? ?; exists r end;
      (split; [lia|]); (split; [lia|]); (split; [done|]); (split; [lia|]); (split; [lia|]);
      rw /grabrec_pre.
    - (* not an accumulator *)
      split=> ?; last lia. split; first lia.
      eexists; split_and!; [eassumption|apply: is_accu_word_arg; [eassumption|]|..].
      + move=> b' [t fs] Ew Hb; subst; apply: Htg; [lia|lia|eassumption|exact Hb].
      + move=> _. do 4 eexists; split_and!; first [reflexivity|eassumption|lia].
      + congruence.
    - (* partial application *)
      split=> ?; first lia. split; first lia. by do 4 eexists.
    - (* accumulator *)
      split=> ?; last lia. split; first lia.
      match goal with |- context [(?A ++ ?W :: ?R) !! Z.to_nat ?r] =>
        assert (Hw : (A ++ W :: R) !! Z.to_nat r = Some W) by
          (assert (Hl : (length A ≤ Z.to_nat r)%nat) by lia;
           assert (E : (Z.to_nat r - length A)%nat = 0%nat) by lia;
           rw (lookup_app_r A (W :: R) (Z.to_nat r) Hl) E; done) end.
      eexists; split_and!.
      + exact Hw.
      + apply: is_accu_word_arg; [eassumption|].
        move=> b' [t fs] Ew Hb; subst; apply: Htg; [lia|lia|exact Hw|exact Hb].
      + by move=> [].
      + move=> _. do 4 eexists.
        apply: drop_args3. lia.
  Qed.
End pre_grabrec.

(** ** CLOSUREREC *)
Section pre_closurerec.
  Context (prog : list Z) (acc : Z) (gdp : iroots).

  Lemma pre_CLOSUREREC pc stk a e x h σ' :
    handler_y prog acc gdp CLOSUREREC (St pc stk a e x h) σ' → c_ok prog CLOSUREREC (St pc stk a e x h) →
    ∃ nf nv st, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some nf ∧ prog !! Z.to_nat (pc + 1) = Some nv ∧
      prog !! Z.to_nat (pc + 2) = Some st ∧ 0 < nf ∧ 0 ≤ nv ∧ 0 ≤ st < nf ∧ nf * 3 + nv < 2 ^ 31 ∧
      (Z.to_nat (pc + 3 + 2 * nf) ≤ length prog)%nat ∧
      (Z.to_nat nv ≤ length (if bool_decide (0 < nv)%Z then a :: stk else stk))%nat ∧
      ∀ j, (j < Z.to_nat nf)%nat →
        0 ≤ lbl_at prog (pc + 3) j ≤ Z.of_nat (length prog) ∧
        0 ≤ lbl_at prog (pc + 3 + nf) j ≤ Z.of_nat (length prog).
  Proof.
    move=> Hh Hc. rw /c_ok /= in Hc. inversion Hh; subst;
      repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end.
    match goal with
    | H1 : operand _ _ = Some ?f, H2 : operand _ (_ + 1) = Some ?v, H3 : operand _ (_ + 2) = Some ?s |- _ =>
      have [? Hl] := Hc _ _ _ H1 H2 H3;
      case: (operand_inv _ _ _ H1) => ? ?; case: (operand_inv _ _ _ H2) => ? ?;
      case: (operand_inv _ _ _ H3) => ? ?; exists f, v, s
    end.
    split_and!; try done; lia.
  Qed.
End pre_closurerec.

(** ** The three cases of GRABREC in the shape of the C (c/src/vm_fix.c) *)
Lemma is_accu_word_collect ws h h' w : collect ws h h' → w ∈ ws → is_accu_word h' w = is_accu_word h w.
Proof. case: w => //= b Hc Hw. by rw (collect_root _ _ _ _ Hc Hw). Qed.

Section grabrec_c.
  Context (prog : list Z) (acc : Z) (gdp : iroots).

  Lemma handler_grabrec' pc stk accu env x h rp w be k bl info pc' k' :
    operand prog pc = Some rp → 0 ≤ rp ≤ x → stk !! Z.to_nat rp = Some w →
    is_accu_word h w ≠ Some true → grabrec_arg h w →
    env = ptr_word be k → 0 ≤ k → h !! be = Some bl →
    bl.(blk_fields) !! Z.to_nat (k + 1) = Some (WInt info) → - 2 ^ 31 + 2 ≤ info < 2 ^ 31 →
    0 ≤ k + info - 2 < Z.of_nat (length bl.(blk_fields)) → pc' = pc + 2 → k' = k + info - 2 →
    handler_y prog acc gdp GRABREC (St pc stk accu env x h) (St pc' stk accu (ptr_word be k') x h).
  Proof.
    move=> Hop Hrp Hw Hna Harg -> Hk Hbe Hi Hinfo Hr -> ->.
    apply: (hy_grabrec prog acc gdp pc stk accu _ x h rp w be k bl info); try done.
    move: Hna Harg. case: w {Hw} => //= b Hna [bl' [Hb _]]. move: Hna. rw Hb /=.
    by case: (bool_decide _).
  Qed.

  Lemma handler_grabrec_partial' pc stk accu env x h rp b c e x' rest cp k :
    operand prog pc = Some rp → x < rp → 0 ≤ x →
    drop (Z.to_nat (1 + x)) stk = WRet c :: e :: WInt x' :: rest → h !! b = None → cp = pc - 2 →
    k = Z.to_nat (1 + x) →
    handler_y prog acc gdp GRABREC (St pc stk accu env x h)
      (St c rest (WPtr b) e x'
          (<[b := Block Closure_tag (WCode cp :: WInt 2 :: env :: take k stk)]> h)).
  Proof. move=> ? ? ? ? ? -> ->. by apply: hy_grabrec_partial. Qed.

  Lemma handler_grabrec_accu' pc stk accu env x h rp w n m c e x' stk3 b1 b2 b3 h1 h2 cp R1 R2 fa rest :
    operand prog pc = Some rp → 0 ≤ rp ≤ x → n = Z.to_nat rp → m = Z.to_nat (x - rp) →
    stk !! n = Some w → is_accu_word h w = Some true →
    drop (n + 1 + m) stk = WRet c :: e :: WInt x' :: stk3 →
    h !! b1 = None →
    collect (WPtr b1 :: env :: R1 ++ ir_list gdp)
      (<[b1 := Block Closure_tag (WCode cp :: WInt 2 :: env :: take n stk)]> h) h1 →
    cp = pc + 1 → R1 = drop n stk →
    h1 !! b2 = None →
    collect (WPtr b2 :: env :: R2 ++ ir_list gdp) (<[b2 := Block Atom_fix_tag fa]> h1) h2 →
    R2 = drop (n + 1) stk → fa = take 1 (drop n stk) ++ [WPtr b1] →
    h2 !! b3 = None →
    rest = take m (drop (n + 1) stk) →
    handler_y prog acc gdp GRABREC (St pc stk accu env x h)
      (St c stk3 (WPtr b3) e x'
          (<[b3 := Block Closure_tag (WCode acc :: WInt 2 :: WPtr b2 :: rest)]> h2)).
  Proof.
    move=> Hop Hrp En Em Hw Hacc Hd Hb1 Hc1 Ecp ER1 Hb2 Hc2 ER2 Efa Hb3 ->. subst cp R1 R2 fa.
    have Hdn : drop n stk = w :: drop (n + 1) stk.
    { rw (drop_S _ _ _ Hw). by rw Nat.add_1_r. }
    remember (drop (n + 1) stk) as R eqn:ER.
    have Hd' : drop m R = WRet c :: e :: WInt x' :: stk3 by rw ER drop_drop.
    have Hm : (m < length R)%nat.
    { have Hl := f_equal length Hd'. rw length_drop /= in Hl. lia. }
    have HR : R = take m R ++ WRet c :: e :: WInt x' :: stk3 by rw -{1}(take_drop m R) Hd'.
    have Hstk : stk = take n stk ++ w :: take m R ++ WRet c :: e :: WInt x' :: stk3.
    { rw -{1}(take_drop n stk) Hdn. f_equal. f_equal. exact HR. }
    have Hn : (n < length stk)%nat by exact: lookup_lt_Some.
    rw Hdn HR in Hc1. rw Hdn /= HR in Hc2.
    rw {1}Hstk.
    apply: (hy_grabrec_accu prog acc gdp pc _ accu env x h rp w (take n stk) (take m R) c e x' stk3
              b1 b2 b3 h1 h2); try done.
    - rw length_take. lia.
    - rw length_take. lia.
  Qed.
End grabrec_c.

(** ** CLOSUREREC in the shape of the C (c/src/vm_fix.c) *)
Section closurerec_c.
  Context (prog : list Z) (acc : Z) (gdp : iroots).

  Lemma handler_closurerec' pc stk accu env x h nf nv st bt bc h1 stk' fs pc' k p1 p2 :
    operand prog pc = Some nf → operand prog (pc + 1) = Some nv → operand prog (pc + 2) = Some st →
    0 < nf → 0 ≤ nv → 0 ≤ st < nf → (Z.to_nat (pc + 3 + 2 * nf) ≤ length prog)%nat →
    stk' = (if bool_decide (0 < nv) then accu :: stk else stk) →
    (Z.to_nat nv ≤ length stk')%nat →
    h !! bt = None →
    collect (WPtr bt :: env :: WPtr bt :: stk' ++ ir_list gdp)
      (<[bt := Block Abstract_tag (WCode <$> lbls_at prog p1 (Z.to_nat nf))]> h) h1 →
    h1 !! bc = None →
    fs = rec_funs (lbls_at prog p2 (Z.to_nat nf)) ++ take (Z.to_nat nv) stk' ++ [WPtr bt] →
    p1 = pc + 3 → p2 = pc + 3 + nf →
    pc' = pc + 3 + 2 * nf → k = 3 * st →
    handler_y prog acc gdp CLOSUREREC (St pc stk accu env x h)
      (St pc' (drop (Z.to_nat nv) stk') (ptr_word bc k) env x (<[bc := Block Closure_tag fs]> h1)).
  Proof. move=> ? ? ? ? ? ? ? -> ? ? Hc ? -> E1 -> -> ->. subst p1. by apply: hy_closurerec. Qed.
End closurerec_c.

Lemma length_lbls_at prog p n : length (lbls_at prog p n) = n.
Proof. by rw /lbls_at length_fmap length_seq. Qed.

Lemma lbls_at_lookup prog p n k : (k < n)%nat → lbls_at prog p n !! k = Some (lbl_at prog p k).
Proof. move=> Hk. by rw /lbls_at list_lookup_fmap lookup_seq_lt. Qed.

Lemma lbls_at_lookup_total prog p n k : (k < n)%nat → lbls_at prog p n !!! k = lbl_at prog p k.
Proof. move=> Hk. by rw list_lookup_total_alt lbls_at_lookup. Qed.
