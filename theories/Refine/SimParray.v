(** * L3 to L2 for primitive arrays

    The steps of [ModelParrayStep.handler_pa] that are not [handler_pi]
    match L2's steps:
    - a call CHECKCAMLCALL* ([ccall_step]) is L2's [Icamlcall]
      ([ccall_refine]): the jump when a tested argument is an accumulator
      ([SimFix.is_accu_repr]), otherwise the operation, computed on both
      sides by [ArrOps.arr_eval] on related views ([arr_eval_rel]: an
      immediate is an integer, a handle or the plain blocks of a constant
      literal is an array);
    - the adoption of a literal is L2's [Imkparray] ([adopt_refine]): the
      blocks [k] and [ar] are removed, which changes no other represented
      value since nothing else reaches them ([GC.repr_val_restrict]). *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import base list gmap.
From VMC.Spec Require Import ArrOps.
From VMC.Machine Require Import Opcodes Values PrimArray.
From VMC.Machine Require Machine PrimInt.
From VMC.Repr Require Import Model ParrayWords RulesParraySpec ModelParrayStep.
From VMC.Util Require Import StdppLists.
From VMC.Refine Require Import Repr Sim SimFix SimSwitch SimInt63.
Local Open Scope Z_scope.

(** ** [arr_eval] on related arguments *)

Inductive arr_res_rel {A B} (R : A → B → Prop) : arr_res A → arr_res B → Prop :=
| arr_rel_val x y : R x y → arr_res_rel R (ARval x) (ARval y)
| arr_rel_int i : arr_res_rel R (ARint i) (ARint i)
| arr_rel_arr l l' d d' : Forall2 R l l' → R d d' → arr_res_rel R (ARarr l d) (ARarr l' d').

Lemma list_set_rel {A B} (R : A → B → Prop) l l' n x y :
  Forall2 R l l' → R x y → Forall2 R (list_set l n x) (list_set l' n y).
Proof.
  move=> H Hxy. elim: H n => [|a b l1 l1' Hab Hl IH] [|n] //=; constructor => //.
Qed.

Lemma arr_eval_rel {A B} (R : A → B → Prop) ia ib va vb op xs ys r :
  (∀ x y i, R x y → ia x = Some i → ib y = Some i) →
  (∀ x y l d, R x y → va x = Some (l, d) →
     ∃ l' d', vb y = Some (l', d') ∧ Forall2 R l l' ∧ R d d') →
  Forall2 R xs ys → arr_eval ia va op xs = Some r →
  ∃ r', arr_eval ib vb op ys = Some r' ∧ arr_res_rel R r r'.
Proof.
  move=> Hi Ha Hxs.
  case: op; case: Hxs => [|x y xs1 ys1 Hxy Hxs] //;
    try (case: Hxs => [|x2 y2 xs2 ys2 Hxy2 Hxs] //);
    try (case: Hxs => [|x3 y3 xs3 ys3 Hxy3 Hxs] //);
    try (case: Hxs => [|? ? ? ? ? ?] //); rw /arr_eval.
  - (* make *) case Ex: (ia x) => [n|] // [<-]. rw (Hi _ _ _ Hxy Ex).
    eexists; split; first done. constructor => //. rw /arr_make.
    elim: (trunc_size n) => /= [|k IH]; by constructor.
  - (* get *) case Ex: (va x) => [[l d]|] //; case Ex2: (ia x2) => [n|] // [<-].
    have [l' [d' [-> [Hl Hd]]]] := Ha _ _ _ _ Hxy Ex. rw (Hi _ _ _ Hxy2 Ex2).
    eexists; split; first done. constructor. rw /arr_get.
    elim: Hl (int_nat n) => [|a b l1 l1' Hab _ IH] [|k] //=.
  - (* default *) case Ex: (va x) => [[l d]|] // [<-].
    have [l' [d' [-> [Hl Hd]]]] := Ha _ _ _ _ Hxy Ex. eexists; split; first done. by constructor.
  - (* set *) case Ex: (va x) => [[l d]|] //; case Ex2: (ia x2) => [n|] // [<-].
    have [l' [d' [-> [Hl Hd]]]] := Ha _ _ _ _ Hxy Ex. rw (Hi _ _ _ Hxy2 Ex2).
    eexists; split; first done. constructor => //. exact: list_set_rel.
  - (* copy *) case Ex: (va x) => [[l d]|] // [<-].
    have [l' [d' [-> [Hl Hd]]]] := Ha _ _ _ _ Hxy Ex. eexists; split; first done. by constructor.
  - (* length *) case Ex: (va x) => [[l d]|] // [<-].
    have [l' [d' [-> [Hl Hd]]]] := Ha _ _ _ _ Hxy Ex. eexists; split; first done.
    rw /arr_length (Forall2_length _ _ _ Hl). constructor.
Qed.

(** [set] out of range leaves the elements unchanged. *)
Lemma list_set_out {A} (l : list A) n x : (length l ≤ n)%nat → list_set l n x = l.
Proof. elim: l n => [|a l IH] [|n] //= H; [lia|]. rw IH //. lia. Qed.

Section sim_parray.
  Context (acc_pc : Z) (fw : nat → word).
  Local Abbreviation repr_val := (repr_val acc_pc fw).

  (** The views of the arguments at both levels. *)
  Lemma word_int_repr m h v w i :
    repr_val m h v w → val_int v = Some i → word_int w = Some i.
  Proof. case: v => //= i' Hv [<-]. inversion Hv; subst. rw /=. f_equal. exact: (PrimInt.int_of_immK i'). Qed.

  Lemma arr_handle_repr m h v w l d :
    repr_val m h v w → val_handle v = Some (l, d) →
    ∃ l' d', arr_handle h w = Some (l', d') ∧ Forall2 (repr_val m h) l l' ∧ repr_val m h d d'.
  Proof.
    case: v => //= es d0 Hv [<- <-]. inversion Hv; subst.
    eexists _, _. rw /arr_handle. match goal with H : h !! _ = Some _ |- _ => rw H end.
    rw bool_decide_true //.
  Qed.

  Lemma arr_elems_repr m h es w :
    repr_val m h (Vblock 0 es) w → ∃ l, arr_elems h w = Some l ∧ Forall2 (repr_val m h) es l.
  Proof.
    move=> Hv. inversion Hv; subst.
    - by exists [].
    - eexists; split; last eassumption. rw /arr_elems.
      match goal with H : h !! _ = Some _ |- _ => rw H end. done.
  Qed.

  Lemma arr_ro_repr m h v w l d :
    repr_val m h v w → val_arr_ro v = Some (l, d) →
    ∃ l' d', arr_ro h w = Some (l', d') ∧ Forall2 (repr_val m h) l l' ∧ repr_val m h d d'.
  Proof.
    move=> Hv E.
    have [[es [d0 Ev]]|Ev] : (∃ es d0, v = Varray es d0) ∨ val_handle v = None.
    { case: v {Hv E} => *; try by right. left. by do 2 eexists. }
    - subst v. move: E => /= [<- <-].
      have [l' [d' [Eh Hr]]] := arr_handle_repr _ _ _ _ _ _ Hv eq_refl.
      exists l', d'. by rw /arr_ro Eh.
    - have {E Ev} Eb : v = Vblock 0 [Vblock 0 [Vblock 0 l; d]].
      { move: E Ev; rw /val_arr_ro. clear Hv. case: v => //=; try (by move=> *; discriminate).
        move=> t fs.
        repeat match goal with |- context [match ?x with _ => _ end] =>
          let E := fresh "E" in destruct x eqn:E end; move=> //= [<- <-] _; subst; done. }
      subst v. inversion Hv as [| |? ? p ws Hp Htg Hfs Hnp| | | | | | | | | |]; subst.
      inversion Hfs as [|? wk ? ? Hk Hnil]; subst. inversion Hnil; subst.
      inversion Hk as [| |? ? k wsk Hkb Htg2 Hfk Hnk| | | | | | | | | |]; subst.
      inversion Hfk as [|? war ? ? Har Hfk']; subst.
      inversion Hfk' as [|? wd ? ? Hd Hnil']; subst. inversion Hnil'; subst.
      have [l' [El Hl]] := arr_elems_repr _ _ _ _ Har.
      exists l', wd. split; last done.
      rw /arr_ro /arr_handle Hp /arr_plain Hp Hkb El. done.
  Qed.
  (** The result of a call: a value of the arguments, an integer, or a new
      handle (none for [set] out of range, which returns its argument). *)
  Lemma arr_call_refine {m} h1 h2 op args ws r w st :
    store_inv acc_pc fw m h1 st → Forall2 (repr_val m h1) args ws → arr_exec op args = Some r →
    arr_call_result op h1 ws w h2 → h1 ⊆ h2 ∧ repr_val m h2 r w.
  Proof.
    move=> Hsi Hargs.
    rw arr_call_result_unseal /arr_call_result_def /arr_eval_words /arr_exec.
    case E: (arr_eval val_int _ op args) => [r0|] // [<-].
    have Hview : ∀ x y l d, repr_val m h1 x y →
        (match op with Arrayset => val_handle | _ => val_arr_ro end) x = Some (l, d) →
        ∃ l' d', arr_view op h1 y = Some (l', d') ∧ Forall2 (repr_val m h1) l l' ∧ repr_val m h1 d d'.
    { move=> x y l d Hxy; case: (op) => /=; try exact: arr_ro_repr; exact: arr_handle_repr. }
    have [r0' [E' Hrel]] := arr_eval_rel _ _ _ _ _ op _ _ _ (word_int_repr m h1) Hview Hargs E.
    rw E'. destruct Hrel as [x y Hxy|i|l l' d d' Hl Hd].
    - by move=> [-> ->].
    - move=> [-> ->]. split=> //. constructor.
    - move=> [[Hout [-> ->]]|[_ [b [Hb [-> ->]]]]]; last first.
      { have Hs : h1 ⊆ <[b := Block parray_tag (d' :: l')]> h1 by exact: insert_subseteq.
        split=> //=. apply: RArray; first by rw lookup_insert_eq.
        - apply: Forall2_impl; first exact: Hl. move=> ? ?. exact: repr_val_weaken Hs.
        - exact: repr_val_weaken Hs Hd.
        - exact: store_inv_fresh Hsi Hb. }
      split=> //. case: op Hview E E' Hout => // Hview E E' Hout.
      case: Hargs Hout E => [|a1 t args1 ws1 H1 Hargs] //; case: Hargs => [|a2 i args2 ws2 H2 Hargs] //;
        case: Hargs => [|a3 z args3 ws3 H3 Hargs] //; case: Hargs => // Hout E.
      case: Hout => l0 [d0 [n [Eh [Ei Hlen]]]].
      move: E; rw /arr_eval. case Ea1: (val_handle a1) => [[es dd]|] //.
      case Ea2: (val_int a2) => [n2|] // [El Ed]. subst l d.
      have := word_int_repr _ _ _ _ _ H2 Ea2. rw Ei => -[<-].
      have [l1 [d1 [Eh1 [Hes _]]]] := arr_handle_repr _ _ _ _ _ _ H1 Ea1.
      rw Eh in Eh1. case: Eh1 => ? ?; subst l1 d1.
      have Hle := Forall2_length _ _ _ Hes.
      rw /= /arr_set list_set_out; last lia.
      by case: a1 H1 Ea1 => // ? ? ? [<- <-].
  Qed.
  (** Deleting a block that no block points to keeps the values whose root
      word does not point to it. *)
  Definition unref (h : gmap blk block) (t : blk) : Prop :=
    ∀ b bl u, h !! b = Some bl → u ∈ blk_fields bl → word_blk u ≠ Some t.

  Lemma repr_val_delete m h t v w :
    unref h t → word_blk w ≠ Some t → repr_val m h v w → repr_val m (delete t h) v w.
  Proof.
    move=> Ht Hw H. move: H Hw.
    elim/repr_val_ind' => [n|tg|tg fs b ws Hb Htg _ IH Hn|cp info env b c ws Hb Hc _ IH Hn|k Hk|cp b c Hb Hc Hn|cp c Hc
                          |cps env i b cs ws Hb Hc _ IH Hi Hl Hn|cps b cs Hb Hc Hn|l b Hl|n
                          |es d b ws wd Hb _ IH Hd IHd Hn|op b Hb Hn] Hw.
    all: try (by constructor).
    all: try (have Hbt : t ≠ b by move=> E; apply: Hw; rw -E).
    - apply: RBlock => //; first by rw lookup_delete_ne.
      apply: (Forall2_mem_impl _ (λ u, word_blk u ≠ Some t)); first exact: IH.
      move=> u Hu. exact: Ht Hb Hu.
    - apply: RClos => //; first by rw lookup_delete_ne.
      apply: (Forall2_mem_impl _ (λ u, word_blk u ≠ Some t)); first exact: IH.
      move=> u Hu. apply: Ht Hb _. by right; right.
    - constructor. move: Hk Hw. case: (fw k) => //= b [[bl [Hb Ht']] Hn] Hw.
      split=> //. exists bl. split=> //. rw lookup_delete_ne // => E. apply: Hw. by rw E.
    - apply: RCode => //. by rw lookup_delete_ne.
    - have {}Hbt : t ≠ b by move=> E; apply: Hw; rw /ptr_word; case_bool_decide; rw E.
      apply: RInfix => //; first by rw lookup_delete_ne.
      apply: (Forall2_mem_impl _ (λ u, word_blk u ≠ Some t)); first exact: IH.
      move=> u Hu. apply: Ht Hb _. apply/elem_of_app. by right.
    - apply: RCodes => //. by rw lookup_delete_ne.
    - apply: RArray => //; first by rw lookup_delete_ne.
      + apply: (Forall2_mem_impl _ (λ u, word_blk u ≠ Some t)); first exact: IH.
        move=> u Hu. apply: Ht Hb _. by right.
      + apply: IHd. apply: Ht Hb _. by left.
    - apply: RCamlprim => //. by rw lookup_delete_ne.
  Qed.

  Lemma store_inv_delete m h t st :
    unref h t → not_cell m t → store_inv acc_pc fw m h st → store_inv acc_pc fw m (delete t h) st.
  Proof.
    move=> Ht Hn [Hi Hc]. split=> // l b Hl.
    case: (Hc _ _ Hl) => c [wa [ws [Hs [Hb [Ha Hws]]]]].
    have Hbt : t ≠ b by move=> E; subst b; exact: Hn Hl.
    exists c, wa, ws. split=> //. split; first by rw lookup_delete_ne.
    split.
    - apply: repr_val_delete Ha => //. apply: Ht Hb _. by right; right; left.
    - apply: (Forall2_mem_impl _ (λ u, word_blk u ≠ Some t)).
      + apply: Forall2_impl; first exact: Hws. move=> ? ? Hv Hu. exact: repr_val_delete Hu Hv.
      + move=> u Hu. apply: Ht Hb _. by right; right; right.
  Qed.
  (** The heap after an adoption, without the handle: [k] and the block of
      the elements removed. *)
  Definition adopt_heap (h : gmap blk block) (k : blk) (war : word) : gmap blk block :=
    match war with WPtr ar => delete ar (delete k h) | _ => delete k h end.

  Lemma adopt_heap_sub h k war : adopt_heap h k war ⊆ h.
  Proof.
    rw /adopt_heap. case: war => *; try exact: delete_subseteq.
    etransitivity; exact: delete_subseteq.
  Qed.

  Lemma adopt_heap_repr m h k war st :
    unref h k → (∀ ar, war = WPtr ar → unref (delete k h) ar) →
    not_cell m k → (∀ ar, war = WPtr ar → not_cell m ar) → store_inv acc_pc fw m h st →
    store_inv acc_pc fw m (adopt_heap h k war) st ∧
    ∀ v u, word_blk u ≠ Some k → (∀ ar, war = WPtr ar → word_blk u ≠ Some ar) →
      repr_val m h v u → repr_val m (adopt_heap h k war) v u.
  Proof.
    move=> Hk Har Nk Nar Hsi.
    have Hsi1 := store_inv_delete _ _ _ _ Hk Nk Hsi.
    rw /adopt_heap. case: war Har Nar => [z|ar|t|c|c|c i] Har Nar.
    all: try (split; [done|move=> v u Hu _; exact: repr_val_delete]).
    split; first exact: store_inv_delete (Har _ eq_refl) (Nar _ eq_refl) Hsi1.
    move=> v u Hu Hu' Hv. apply: repr_val_delete (Har _ eq_refl) (Hu' _ eq_refl) _.
    exact: repr_val_delete.
  Qed.
End sim_parray.

Lemma camlcall_kn_of op k : camlcall_of_opcode op = Some k →
  ModelParrayStep.camlcall_kn op = Some (camlcall_nargs k, camlcall_ntested k).
Proof. by case: op => // -[<-]. Qed.

Lemma decode_camlcall_pos (prog : M.code) op k p :
  operand prog p = Some (Z.of_nat (opcode_number op)) → camlcall_of_opcode op = Some k →
  M.decode prog (Cpos p) =
    match M.fetch prog (p + 1) with
    | Some ofs =>
        match M.fetch_count prog (p + 1 + 1) with
        | Some n => Some (M.Icamlcall k (p + 1 + ofs) n, p + 1 + 2)
        | None => None
        end
    | None => None
    end.
Proof.
  move=> Hf Hk. rw /M.decode; cbn beta iota. rw fetch_operand Hf; cbn beta iota.
  rw M.opcode_of_word_number; cbn beta iota zeta.
  case: op Hf Hk => // _ [<-]; by case: M.fetch => [ofs|] //=; case: M.fetch_count.
Qed.

Lemma decode_mkparray (prog : M.code) p :
  p ∈ M.clit prog → operand prog p = Some (Z.of_nat (opcode_number MAKEBLOCK1)) →
  operand prog (p + 1) = Some 0 → M.decode prog (Cpos p) = Some (M.Imkparray, p + 1 + 1).
Proof.
  move=> Hl Hf Ht. rw /M.decode; cbn beta iota. rw fetch_operand Hf; cbn beta iota.
  rw M.opcode_of_word_number; cbn beta iota zeta. rw fetch_operand Ht /=.
  have -> // : M.is_lit prog p = true.
  rw /M.is_lit. apply/existsb_exists. exists p. split; [exact/list_elem_of_In|exact: Z.eqb_refl].
Qed.

Section sim_parray_step.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Context {na : nat}.
  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Local Abbreviation repr_gd := (SimSwitch.repr_gd_n gd acc_pc fw gdp na).

  (** The slot of [rocq_global_data] read by a call holds the primitive of
      its [ocaml_prim_word]. *)
  Lemma gd_prim_repr {m} h bg gbl j wf op op' :
    repr_gd m h → ir_gdata gdp = WPtr bg → h !! bg = Some gbl → blk_fields gbl !! j = Some wf →
    ocaml_prim_word h wf op → nth_error gd j = Some (Vcamlprim op') → op' = op.
  Proof using.
    move=> [Hg _] Ebg Hbg Hj Hpw Eg. rw Ebg in Hg.
    inversion Hg as [| |? ? ? ws Hb Htg Hfs _| | | | | | | | | |]; subst.
    rw Hbg in Hb. case: Hb => ?; subst gbl.
    have [w' [Hw' Hv]] := Forall2_lookup_l _ _ _ _ _ Hfs (eq_trans (eq_sym (nth_error_lookup _ _)) Eg).
    rw /= Hj in Hw'. case: Hw' => ?; subst w'.
    move: Hpw; rw /ocaml_prim_word => -[bp [? Hbp]]; subst wf.
    inversion Hv as [| | | | | | | | | | | |? ? Hb' _]; subst.
    rw Hbp in Hb'. case: Hb' => /Nat2Z.inj E.
    by clear -E; case: op op' E => -[].
  Qed.

  (** A call CHECKCAMLCALL*: the jump, or the operation. *)
  Lemma ccall_refine {m} op k nt pc stk a e x h σ' sp accu env extra sto o :
    camlcall_kn op = Some (k, nt) → ccall_step prog gdp k nt (St pc stk a e x h) σ' →
    operand prog (pc - 1) = Some (Z.of_nat (opcode_number op)) →
    Forall2 (repr_item m h) sp stk → repr_val m h accu a → repr_val m h env e →
    x = Z.of_nat extra → repr_gd m h → store_inv m h sto →
    M.step prog gd (M.mkState (Cpos (pc - 1)) sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using.
    move=> Hkn Hcc Hop Hst Ha He Hx Hgd Hsi.
    have [kk Ekk] : ∃ kk, camlcall_of_opcode op = Some kk by case: op Hkn {Hcc Hop} => // _; eexists.
    move: Hkn; rw (camlcall_kn_of _ _ Ekk) => -[Ek Ent]; subst k nt.
    rw /M.step; cbn [M.st_pc]. rw (decode_camlcall_pos _ _ _ _ Hop Ekk) Z.sub_add.
    case Eo: (M.fetch prog pc) => [ofs|] //; case En: (M.fetch_count prog (pc + 1)) => [n|] //; cbn iota.
    rw /M.exec. case Ep: M.pop_vals => [[ys sp']|] //; cbn iota.
    case: (M.pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app acc_pc fw _ _ _ _ Hst). rw Hl => Hys Hsp'.
    have Hk1 : camlcall_nargs kk = S (camlcall_nargs kk - 1) by case: (kk).
    have Hargs : Forall2 (repr_val m h) (accu :: ys) (take (camlcall_nargs kk) (a :: stk))
      by rw Hk1 /=; constructor.
    have Hnt : (camlcall_ntested kk ≤ camlcall_nargs kk)%nat by case: (kk) => /=; lia.
    have Htst : Forall2 (repr_val m h) (take (camlcall_ntested kk) (accu :: ys))
        (take (camlcall_ntested kk) (a :: stk)).
    { have := Forall2_take _ _ _ (camlcall_ntested kk) Hargs. rw take_take.
      by have -> : (camlcall_ntested kk `min` camlcall_nargs kk = camlcall_ntested kk)%nat by lia. }
    inversion Hcc as [? ? ? ? ? ? w ofs' Hw Hwa Hofs|? ? ? ? ? ? σ'' Hall Hcall]; subst.
    - move: Hw => /list_elem_of_lookup [j Hj].
      case: (Forall2_lookup_r _ _ _ _ _ Htst Hj) => v [Hvj Hv].
      have Hia := is_accu_repr acc_pc fw _ _ _ _ _ Hsi Hv Hwa.
      have -> : existsb M.is_accu (take (camlcall_ntested kk) (accu :: ys)) = true.
      { apply/existsb_exists. exists v. split=> //.
        apply/list_elem_of_In. exact: list_elem_of_lookup_2 _ _ _ Hvj. }
      move=> [<-]. rw fetch_operand Hofs in Eo. case: Eo => <-.
      eexists _, m. split; first done. split; last done. by split.
    - have Hnf : existsb M.is_accu (take (camlcall_ntested kk) (accu :: ys)) = false.
      { apply: Bool.not_true_is_false => /existsb_exists [v [/list_elem_of_In /list_elem_of_lookup [j Hj] Hv]].
        case: (Forall2_lookup_l _ _ _ _ _ Htst Hj) => w [Hwj Hvw].
        have Hwf := proj1 (Forall_lookup _ _) Hall _ _ Hwj.
        by rw (is_accu_repr acc_pc fw _ _ _ _ _ Hsi Hvw Hwf) in Hv. }
      rw Hnf.
      inversion Hcall as [? ? ? ? ? ? n' bg gbl wf op0 h1 w h2 Hn' Hn0 Hbg Hgbl Hgo Hwf Hpw Hna Hlen Hcol Hres];
        subst.
      rw (fetch_count_of _ _ _ Hn' Hn0) in En. case: En => <-.
      case Eg: (nth_error gd (Z.to_nat n')) => [g|] //. case: g Eg => // op1 Eg.
      have ? := gd_prim_repr _ _ _ _ _ _ _ Hgd Hbg Hgbl Hwf Hpw Eg; subst op1.
      rw Hna Nat.eqb_refl. case Er: arr_exec => [r|] // [<-].
      have [m' [Hm' [Hsi' Tr]]] := collect_repr acc_pc fw _ _ _ _ Hcol Hsi.
      have Kr : ∀ u, u ∈ a :: e :: stk ++ ir_list gdp → kept_by (a :: e :: stk ++ ir_list gdp) h u
        by move=> u Hu; exact: kept_root.
      have Kst : ∀ u, u ∈ stk → kept_by (a :: e :: stk ++ ir_list gdp) h u.
      { move=> u Hu. apply: Kr. do 2 apply: list_elem_of_further. apply/elem_of_app. by left. }
      have Hargs1 : Forall2 (repr_val m' h1) (accu :: ys) (take (camlcall_nargs kk) (a :: stk)).
      { apply: (Forall2_tr _ _ _ _ _ Tr) Hargs => u Hu.
        have {}Hu : u ∈ a :: stk by exact: (subseteq_take _ _ u Hu).
        move: Hu => /elem_of_cons [->|Hu]; [apply: Kr; exact: list_elem_of_here|exact: Kst]. }
      have [Hs12 Hr] := arr_call_refine acc_pc fw h1 h2 op0 _ _ r w sto Hsi' Hargs1 Er Hres.
      eexists _, m'. split; first done. split; last first.
      { apply: (@SimSwitch.repr_gd_ext gd acc_pc fw gdp na m h m' h2 _ Hgd) => v u Hu Hv.
        apply: repr_val_weaken Hs12 _. apply: Tr Hv. apply: Kr.
        do 2 apply: list_elem_of_further. apply/elem_of_app. by right. }
      split=> //=.
      + apply: repr_stack_weaken Hs12 _.
        apply: (Forall2_tr _ _ _ _ _ (repr_item_tr acc_pc fw _ _ _ _ _ Tr)) Hsp' => u Hu.
        apply: Kst. exact: (subseteq_drop _ _ u Hu).
      + apply: repr_val_weaken Hs12 _. apply: Tr He. apply: Kr.
        apply: list_elem_of_further. exact: list_elem_of_here.
      + exact: store_inv_weaken Hs12 Hsi'.
  Qed.
  (** The adoption of a literal: L2's [Imkparray]. *)
  Lemma adopt_refine {m} pc stk k war d l b env x h sp accu envv extra sto o :
    pc - 1 ∈ M.clit prog → operand prog (pc - 1) = Some (Z.of_nat (opcode_number MAKEBLOCK1)) →
    operand prog pc = Some 0 →
    h !! k = Some (Block 0 [war; d]) → arr_elems h war = Some l →
    adopt_ok (stk ++ env :: ir_list gdp) h k war d → h !! b = None →
    Forall2 (repr_item m h) sp stk → repr_val m h accu (WPtr k) → repr_val m h envv env →
    x = Z.of_nat extra → repr_gd m h → store_inv m h sto →
    M.step prog gd (M.mkState (Cpos (pc - 1)) sp accu envv extra sto) = Some o →
    ∃ s', o = M.Continue s' ∧
      repr_state m (St (pc + 1) stk (WPtr b) env x
        (<[b := Block parray_tag (d :: l)]>
           (delete k (match war with WPtr ar => delete ar h | _ => h end)))) s' ∧
      repr_gd m (<[b := Block parray_tag (d :: l)]>
           (delete k (match war with WPtr ar => delete ar h | _ => h end))).
  Proof using.
    move=> Hlit Hop Htag Hk El [[Rk Uk] Har] Hb Hst Ha He Hx Hgd Hsi.
    rw /M.step; cbn [M.st_pc]. have := decode_mkparray _ _ Hlit Hop. rw Z.sub_add => /(_ Htag) ->.
    cbn beta iota zeta. rw /M.exec. cbn iota.
    case: accu Ha => // - [|tp|tp] // [|vel [|dv [|? ?]]] Ha //; case: vel Ha => // - [|?|?] // es Ha [<-].
    inversion Ha as [| |? ? ? ws Hkb Htg Hfs Nk| | | | | | | | | |]; subst.
    rw Hk in Hkb. case: Hkb => ?; subst ws.
    inversion Hfs as [|? ? ? ? Hel Hfs1]; subst. inversion Hfs1 as [|? ? ? ? Hd Hnil]; subst.
    have [l' [El' Hes]] := arr_elems_repr _ _ _ _ _ _ Hel. rw El in El'. case: El' => ?; subst l'.
    have Ukh : unref h k by move=> b0 bl u Hb0 Hu; exact: Uk Hb0 _ Hu.
    have Hwk : word_blk war ≠ Some k by apply: Ukh Hk _; left.
    have Hdk : word_blk d ≠ Some k by apply: Ukh Hk _; right; left.
    have Nar : ∀ ar, war = WPtr ar → not_cell m ar by move=> ar ?; subst war; inversion Hel; subst.
    have Uar : ∀ ar, war = WPtr ar → unref (delete k h) ar.
    { move=> ar Ear b0 bl u Hb0 Hu. exact: (proj2 (Har ar Ear)) Hb0 _ Hu. }
    have [Hsi0 T] := adopt_heap_repr acc_pc fw _ _ _ _ _ Ukh Uar Nk Nar Hsi.
    have -> : delete k (match war with WPtr ar => delete ar h | _ => h end) = adopt_heap h k war.
    { rw /adopt_heap. case: (war) => // ar. apply: map_eq => i. rw !lookup_delete. by repeat case_decide. }
    pose Cr u := word_blk u ≠ Some k ∧ (∀ ar, war = WPtr ar → word_blk u ≠ Some ar).
    have Hroot : ∀ u, u ∈ stk ++ env :: ir_list gdp → Cr u.
    { move=> u Hu. split; first exact: Rk. move=> ar Ear. apply: (proj1 (Har ar Ear)).
      by do 2 apply: list_elem_of_further. }
    have HdC : Cr d.
    { split=> // ar Ear. apply: (proj1 (Har ar Ear)). apply: list_elem_of_further. exact: list_elem_of_here. }
    have Hl : ∀ u, u ∈ l → Cr u.
    { move=> u Hu. move: El Hwk Uar. rw /arr_elems.
      case Ew: war => [z|ar|t|c|c|c i] //=; last first.
      { case: t Ew => [|?|?] //= _ [Hl0]. rw -Hl0 in Hu. by apply not_elem_of_nil in Hu. }
      case Ear: (h !! ar) => [[t0 fs0]|] //. case: t0 Ear => [|?|?] // Ear [Hl0] Hwk' Uar'. subst fs0.
      split; first exact: Ukh Ear Hu.
      move=> ar' Ear'. rw Ew in Ear'. case: Ear' => <-.
      have Ed : delete k h !! ar = h !! ar by rw lookup_delete_ne // => E; apply: Hwk'; rw E.
      exact: (Uar' ar eq_refl ar _ u (eq_trans Ed Ear) Hu). }
    set h0 := adopt_heap h k war.
    have Hb0 : h0 !! b = None by exact: (lookup_weaken_None _ _ _ Hb (adopt_heap_sub _ _ _)).
    have Hs : h0 ⊆ <[b := Block parray_tag (d :: l)]> h0 by exact: insert_subseteq.
    have T' : ∀ v u, Cr u → repr_val m h v u → repr_val m (<[b := Block parray_tag (d :: l)]> h0) v u.
    { move=> v u [H1 H2] Hv. apply: repr_val_weaken Hs _. exact: T. }
    eexists. split; first done. split; last first.
    { apply: (@SimSwitch.repr_gd_ext gd acc_pc fw gdp na m h m _ _ Hgd) => v u Hu Hv.
      apply: T' Hv. apply: Hroot. apply/elem_of_app. right. exact: list_elem_of_further. }
    split=> //=.
    - apply: (Forall2_tr _ _ _ _ _ (repr_item_tr acc_pc fw _ _ _ _ _ T')) Hst => u Hu.
      apply: Hroot. apply/elem_of_app. by left.
    - apply: RArray; first by rw lookup_insert_eq.
      + apply: (Forall2_mem_impl _ Cr); last exact: Hl.
        apply: Forall2_impl; first exact: Hes. move=> ? ? Hv Hu. exact: T' Hu Hv.
      + exact: T' HdC Hd.
      + exact: store_inv_fresh Hsi0 Hb0.
    - apply: T' He. apply: Hroot. apply/elem_of_app. right. exact: list_elem_of_here.
    - exact: store_inv_weaken Hs Hsi0.
  Qed.
End sim_parray_step.

(** ** The machine with primitive arrays *)

Section sim_parray_run.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).
  Context {na : nat}.
  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation repr_gd := (SimSwitch.repr_gd_n gd acc_pc fw gdp na).

  (** One step of [handler_pa] on the state [σ] before its fetch: a step of
      [handler_pi] off the adoption positions ([SimInt63.step_pi_refine]),
      an adoption ([adopt_refine]) or a call ([ccall_refine]). *)
  Theorem handler_pa_refine {m} op σ σ' s o :
    operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    handler_pa prog (M.clit prog) acc_pc gdp op (Loop.fetched σ) σ' →
    repr_state m σ s → repr_gd m (st_heap σ) → M.step prog gd s = Some o → accu_at prog s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hop Hh Hr Hgd Hstep Hat. move Ef: (Loop.fetched σ) Hh => σf Hh. case: Hh Hop Ef.
    - move=> op1 σ0 σ1 Hna Hh Hop E. subst σ0.
      apply: (step_pi_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hr Hgd
                (ex_intro _ op1 (conj Hop Hh)) _ Hstep Hat).
      move=> op' Hop'. have Eo : op' = op1.
      { apply: opcode_number_inj. apply: Nat2Z.inj. congruence. }
      by subst op'.
    - move=> pc stk env x h k war d l b Hl Ht Hk El Hok Hb Hop E.
      case: σ Hr Hgd E Hop => pc0 stk0 a0 e0 x0 h0 Hr Hgd /= [E1 E2 E3 E4 E5 E6] Hop.
      subst pc stk a0 env x h.
      case: Hr Hstep Hat => /= Hpc' Hst Ha He Hx Hs Hstep Hat.
      case: s Hpc' Hst Ha He Hx Hs Hstep Hat => pc2 sp accu envv extra sto /= Hpc' Hst Ha He Hx Hs Hstep _.
      case: pc2 Hpc' Hstep => [p|] /= Hpc' Hstep; last first.
      { subst pc0. move: Hop. rw prog_acc => -[E]. discriminate E. }
      subst pc0. have Ep : p = p + 1 - 1 by lia. rw Ep in Hop Hstep.
      move: Hl Ht Hop Hstep. move: (p + 1) => q Hl Ht Hop Hstep.
      have [s' [-> [Hr' Hgd']]] := adopt_refine prog gd acc_pc fw gdp (na := na) q _ _ _ _ _ _ _ _ _
        sp accu envv extra sto o Hl Hop Ht Hk El Hok Hb Hst Ha He Hx Hgd Hs Hstep.
      by exists s', m.
    - move=> op1 kk nt σ0 σ1 Hkn Hcc Hop E. subst σ0.
      case: σ Hr Hgd Hcc Hop => pc0 stk0 a0 e0 x0 h0 Hr Hgd /= Hcc Hop.
      case: Hr Hstep Hat => /= Hpc' Hst Ha He Hx Hs Hstep Hat.
      case: s Hpc' Hst Ha He Hx Hs Hstep Hat => pc2 sp accu envv extra sto /= Hpc' Hst Ha He Hx Hs Hstep _.
      case: pc2 Hpc' Hstep => [p|] /= Hpc' Hstep; last first.
      { subst pc0. move: Hop. rw prog_acc => -[/Nat2Z.inj E].
        have Eo : op1 = ACCUMULATE by apply: opcode_number_inj; rw -E.
        by subst op1. }
      subst pc0. have Ep : p = p + 1 - 1 by lia. rw Ep in Hop Hstep.
      rw /Loop.fetched /= in Hcc.
      exact: (ccall_refine prog gd acc_pc fw gdp (na := na) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hkn Hcc Hop Hst Ha He Hx Hgd Hs Hstep).
  Qed.

  Theorem step_pa_refine {m} σ σ' s o :
    repr_state m σ s → repr_gd m (st_heap σ) → step_pa prog (M.clit prog) acc_pc gdp σ σ' →
    M.step prog gd s = Some o → accu_at prog s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd [op [Hop Hh]]. exact: handler_pa_refine Hop Hh Hr Hgd.
  Qed.

  Corollary step_pa_refine_rel {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → step_pa prog (M.clit prog) acc_pc gdp σ σ' →
    (∃ o, M.step_rel prog gd s o) → accu_at prog s →
    ∃ s' m', M.step_rel prog gd s (M.Continue s') ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Hs [o /M.step_sound Ho] Hat.
    case: (step_pa_refine _ _ _ _ Hr Hgd Hs Ho Hat) => s' [m' [? Hr']]; subst.
    exists s', m'. split=> //. exact: M.step_complete.
  Qed.

  Theorem vm_star_pa_refine {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ σ' →
    safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Hrtc.
    elim: Hrtc m s Hr Hgd => {σ σ'} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hgd Hsafe Hacc.
    - exists s, m. split=> //. exact: M.star_refl.
    - case: (step_pa_refine_rel _ _ _ Hr Hgd H12 (Hsafe s (M.star_refl _ _ _))
               (Hacc s (M.star_refl _ _ _)))
        => s2 [m2 [Hs2 [Hr2 Hgd2]]].
      case: (IH m2 s2 Hr2 Hgd2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
        => s3 [m3 [Hs3 Hr3]].
      exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
    - case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd H12) => m2 [_ [Hr2 Hgd2]].
      exact: IH Hr2 Hgd2 Hsafe Hacc.
  Qed.

  Theorem vm_run_pa_refine {m} σ σ' s r :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ σ' →
    final prog σ' r → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state m' σ' s' ∧ repr_val m' (st_heap σ') (M.st_accu s') r.
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Hrtc Hfin Hsafe Hacc.
    case: (vm_star_pa_refine _ _ _ Hr Hgd Hrtc Hsafe Hacc) => s' [m' [Hs' [Hr' _]]].
    case: (final_refine prog gd acc_pc fw prog_acc _ _ _ Hr' Hfin) => Hh Hv. by exists s', m'.
  Qed.
End sim_parray_run.
