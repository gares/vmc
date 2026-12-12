(** * Lithium rules for the VM stack array, handling the whole array at once

    The handlers access the VM stack at small constant offsets from [sp]
    ([sp[0]], [sp - 3], ...). Lithium's generic array rules type each access
    by inserting into the list of element types and then looking the slots up
    again through the chain of inserts, deciding every index (in)equality with
    its general solver; at the end, the array is compared slot by slot. Here,
    the stack array is kept in a normal form, a [stack_view]: the slots
    around [sp] as an explicit list of types between the free words and the
    rest of the stack. Reads and writes at a constant offset compute the slot
    in that list ([stack_lookup], [stack_put]: one [lia] call each), and the
    final comparison with the stack of a specification is one pure side
    condition per slot that is not syntactically equal ([StackLe]). When the
    offset is not a constant, the generic rules apply as before. *)
From refinedc.typing Require Import typing.
From VMC.Repr Require Import Model Types Rules.
Set Default Proof Using "Type".
Local Open Scope Z_scope.

(** ** Views of the stack array

    [stack_view L ws0 k ts ws]: the stack array, whose slots from [k] slots
    below the stack pointer of the stack [ws0] (the anchor) have the types
    [ts], followed by the words [ws]. *)
Definition stack_view `{!typeG Σ} (L : vmlay) (ws0 : list word) (k : nat) (ts : list type)
    (ws : list word) : list type :=
  replicate (stack_free L ws0 - k) (uninit value_ly) ++ ts ++ (ws `at_type` vmword L)%I.
Arguments stack_view : simpl never.

Global Instance word_inhabited : Inhabited word := populate (WInt 0).

(** A slot type that can be weakened to another one. *)
Definition slot_le `{!typeG Σ} (t1 t2 : type) : Prop := ∀ l, (l ◁ₗ t1 ⊢ l ◁ₗ t2).

Section view.
  Context `{!typeG Σ}.

  Lemma stack_tys_view L ws : stack_tys L ws = stack_view L ws 0 [] ws.
  Proof. by rw /stack_view /stack_tys Nat.sub_0_r. Qed.

  Lemma stack_view_below L ws0 k j ts ws :
    (j ≤ stack_free L ws0)%nat → (k ≤ j)%nat →
    stack_view L ws0 k ts ws = stack_view L ws0 j (replicate (j - k) (uninit value_ly) ++ ts) ws.
  Proof.
    move=> ? ?. rw /stack_view.
    have -> : (stack_free L ws0 - k = (stack_free L ws0 - j) + (j - k))%nat by lia.
    by rw replicate_add -!app_assoc.
  Qed.

  Lemma stack_view_above L ws0 k ts w ws :
    stack_view L ws0 k ts (w :: ws) = stack_view L ws0 k (ts ++ [(w @ vmword L)%I]) ws.
  Proof. by rw /stack_view fmap_cons -app_assoc. Qed.

  Lemma stack_view_lookup L ws0 k ts ws i j t :
    i = (stack_free L ws0 - k + j)%nat → ts !! j = Some t → stack_view L ws0 k ts ws !! i = Some t.
  Proof.
    move=> -> Ht. rw /stack_view lookup_app_r length_replicate; [|lia].
    have -> : (stack_free L ws0 - k + j - (stack_free L ws0 - k) = j)%nat by lia.
    by rw lookup_app_l; [|apply: lookup_lt_Some].
  Qed.

  Lemma stack_view_insert L ws0 k ts ws i j t :
    i = (stack_free L ws0 - k + j)%nat → (j < length ts)%nat →
    <[i := t]> (stack_view L ws0 k ts ws) = stack_view L ws0 k (<[j := t]> ts) ws.
  Proof.
    move=> -> ?. rw /stack_view.
    rw -{1}(length_replicate (stack_free L ws0 - k) (uninit value_ly)) insert_app_r insert_app_l //.
  Qed.

  Lemma stack_view_fold L ws0 k qs ws :
    (stack_free L ws0 - k)%nat = stack_free L (qs ++ ws) →
    stack_view L ws0 k (qs `at_type` vmword L)%I ws = stack_tys L (qs ++ ws).
  Proof. move=> H. by rw /stack_view /stack_tys H fmap_app. Qed.

  Lemma stack_tys_as_view L ws0 k n qs ws :
    stack_free L (qs ++ ws) = (stack_free L ws0 - k + n)%nat →
    stack_tys L (qs ++ ws) =
      stack_view L ws0 k (replicate n (uninit value_ly) ++ (qs `at_type` vmword L)%I) ws.
  Proof. move=> H. by rw /stack_view /stack_tys H replicate_add fmap_app -!app_assoc. Qed.

  (** ** Slots *)
  Lemma slot_le_refl t : slot_le t t.
  Proof. by move=> l. Qed.

  Lemma slot_le_vmword w1 w2 L1 L2 :
    w1 = w2 ∧ L1 = L2 → slot_le (w1 @ vmword L1) (w2 @ vmword L2).
  Proof. by move=> [-> ->] l. Qed.

  Lemma slot_le_int_WInt n m L : n = 2 * m + 1 → slot_le (n @ int i64) ((WInt m) @ vmword L).
  Proof.
    move=> -> l. rw /ty_own/=. iIntros "Hl". iDestruct "Hl" as (v ? ?) "Hl". iExists v. by iFrame.
  Qed.

  Lemma slot_le_int_WRet n c L :
    n = (vl_code L offset{code_ly}ₗ c).2 + 1 ∧ 0 ≤ c ≤ length (vl_prog L) →
    slot_le (n @ int i64) ((WRet c) @ vmword L).
  Proof.
    move=> [-> ?] l. rw /ty_own/=. iIntros "Hl". iDestruct "Hl" as (v ? ?) "Hl". iExists v. by iFrame.
  Qed.

  Lemma slot_le_intptr_WCode p c L :
    p = vl_code L offset{code_ly}ₗ c ∧ 0 ≤ c ≤ length (vl_prog L) →
    slot_le (p @ intptr i64) ((WCode c) @ vmword L).
  Proof.
    move=> [-> ?] l. rw /ty_own/=. iDestruct 1 as (v aid ? ? ? ?) "[#Hlib Hl]".
    iExists v. iFrame. iSplit; [done|]. iSplit; [done|]. iExists aid. by iFrame "Hlib".
  Qed.

  Lemma slot_le_intptr_WAtom p t L :
    p = vl_atoms L offset{value_ly}ₗ (t + 1) → slot_le (p @ intptr i64) ((WAtom t) @ vmword L).
  Proof.
    move=> -> l. rw /ty_own/=. iDestruct 1 as (v aid ? ? ? ?) "[#Hlib Hl]".
    iExists v. iFrame. iSplit; [done|]. iExists aid. by iFrame "Hlib".
  Qed.

  Lemma slot_le_uninit t : ty_has_op_type t (UntypedOp value_ly) MCNone → slot_le t (uninit value_ly).
  Proof.
    move=> Hop l. iIntros "Ht".
    iDestruct (ty_aligned with "Ht") as %?; [done|].
    iDestruct (ty_deref with "Ht") as (v) "[Hl Hv]"; [done|].
    iDestruct (ty_size_eq with "Hv") as %?; [done|].
    rw /ty_own/=. iExists v. iFrame. iPureIntro. split_and!; [done|done|by rw Forall_forall].
  Qed.

  (** Slot lists, with the residual side condition [P]. *)
  Lemma slots_nil : True → Forall2 slot_le [] [].
  Proof. by constructor. Qed.
  Lemma slots_ok P t u ts us :
    slot_le t u → (P → Forall2 slot_le ts us) → P → Forall2 slot_le (t :: ts) (u :: us).
  Proof. move=> ? H ?. constructor; [done|by apply: H]. Qed.
  Lemma slots_res Q P t u ts us :
    (Q → slot_le t u) → (P → Forall2 slot_le ts us) → Q ∧ P → Forall2 slot_le (t :: ts) (u :: us).
  Proof. move=> H1 H2 [? ?]. constructor; [by apply: H1|by apply: H2]. Qed.

  Lemma slots_le_eq (P : Prop) tys1 tys2 tys1' tys2' :
    tys1 = tys1' → tys2 = tys2' → (P → Forall2 slot_le tys1' tys2') → P → Forall2 slot_le tys1 tys2.
  Proof. by move=> -> ->. Qed.

  Lemma stack_view_slots_le (P : Prop) L ws0 k ts1 ts2 ws :
    (P → Forall2 slot_le ts1 ts2) → P →
    Forall2 slot_le (stack_view L ws0 k ts1 ws) (stack_view L ws0 k ts2 ws).
  Proof.
    move=> H ?. rw /stack_view. apply: Forall2_app; [|apply: Forall2_app; [by apply: H|]].
    all: apply: Forall_Forall2_diag; apply Forall_forall => ? _; apply: slot_le_refl.
  Qed.

  Lemma array_slots_le l ly tys1 tys2 :
    Forall2 slot_le tys1 tys2 → l ◁ₗ array ly tys1 ⊢ l ◁ₗ array ly tys2.
  Proof.
    move=> Hle. have Hlen := Forall2_length _ _ _ Hle.
    rw !/(ty_own (array _ _))/=. iIntros "(%Hly & #Hb & Hl)". rw -Hlen.
    iSplit; [done|]. iSplit; [done|].
    iApply (big_sepL_impl2 with "Hl"); [done|]. iIntros "!>" (k t1 t2 H1 H2) "Ht".
    by iApply (Forall2_lookup_lr _ _ _ _ _ _ Hle H1 H2).
  Qed.
End view.


(** [stack_sview L ws0 m ts]: the stack array of the stack [ws0], whose slots
    of the words [m ..] of [ws0] ([m] symbolic) have the types [ts]. *)
Definition stack_sview `{!typeG Σ} (L : vmlay) (ws0 : list word) (m : nat) (ts : list type) : list type :=
  replicate (stack_free L ws0) (uninit value_ly) ++ (take m ws0 `at_type` vmword L)%I ++ ts ++
  (drop (m + length ts) ws0 `at_type` vmword L)%I.
Arguments stack_sview : simpl never.

Section sview.
  Context `{!typeG Σ}.

  Lemma stack_tys_sview L ws m : stack_tys L ws = stack_sview L ws m [].
  Proof. by rw /stack_sview /stack_tys /= Nat.add_0_r -fmap_app take_drop. Qed.

  Lemma stack_sview_above L ws0 m ts :
    (m + length ts < length ws0)%nat →
    stack_sview L ws0 m ts = stack_sview L ws0 m (ts ++ [((ws0 !!! (m + length ts)%nat) @ vmword L)%I]).
  Proof.
    move=> Hlt. rw /stack_sview length_app /= Nat.add_assoc.
    have [w Hw] := lookup_lt_is_Some_2 _ _ Hlt.
    rw (drop_S _ w) // list_lookup_total_alt Hw /= ?fmap_cons -!app_assoc /=. by rw Nat.add_1_r.
  Qed.

  Lemma stack_sview_lookup L ws0 m ts i j t :
    (m ≤ length ws0)%nat → i = (stack_free L ws0 + m + j)%nat → ts !! j = Some t →
    stack_sview L ws0 m ts !! i = Some t.
  Proof.
    move=> ? -> ?. rw /stack_sview lookup_app_r length_replicate; [|lia].
    rw lookup_app_r length_fmap length_take; [|lia].
    have -> : (stack_free L ws0 + m + j - stack_free L ws0 - m `min` length ws0 = j)%nat by lia.
    by rw lookup_app_l; [|apply: lookup_lt_Some].
  Qed.

  Lemma stack_sview_insert L ws0 m ts i j t :
    (m ≤ length ws0)%nat → i = (stack_free L ws0 + m + j)%nat → (j < length ts)%nat →
    <[i := t]> (stack_sview L ws0 m ts) = stack_sview L ws0 m (<[j := t]> ts).
  Proof.
    move=> ? -> ?. rw /stack_sview length_insert.
    have -> : (stack_free L ws0 + m + j = length (replicate (stack_free L ws0) (uninit value_ly)) +
               (length (take m ws0 `at_type` vmword L)%I + j))%nat.
    { rw length_replicate length_fmap length_take. lia. }
    by rw !insert_app_r insert_app_l.
  Qed.

  Lemma stack_sview_le L ws0 m ts1 qs X :
    (m + length ts1 ≤ length ws0 ≤ vl_cap L)%nat → length qs = length ts1 →
    drop (m + length ts1) ws0 = X →
    Forall2 slot_le ts1 (qs `at_type` vmword L)%I →
    Forall2 slot_le (stack_sview L ws0 m ts1) (stack_tys L (qs ++ X)).
  Proof.
    move=> ? Hq <- Hle. rw /stack_sview /stack_tys fmap_app.
    have -> : stack_free L (qs ++ drop (m + length ts1) ws0) = (stack_free L ws0 + m)%nat.
    { rw /stack_free length_app length_drop. lia. }
    rw replicate_add -!app_assoc. apply: Forall2_app.
    { apply: Forall_Forall2_diag. apply Forall_forall => ? _. apply: slot_le_refl. }
    apply: Forall2_app; [|apply: Forall2_app; [done|]].
    - apply Forall2_same_length_lookup. rw length_fmap length_take length_replicate. split; [lia|].
      move=> i t1 t2 /list_lookup_fmap_Some [w [-> _]] /lookup_replicate [-> _].
      apply: slot_le_uninit. done.
    - apply: Forall_Forall2_diag. apply Forall_forall => ? _. apply: slot_le_refl.
  Qed.
End sview.

(** ** Ltac: lists and offsets *)

(** [l] as [hs ++ t] with the explicit head words [hs]. *)
Ltac vs_peel l :=
  lazymatch l with
  | ?x :: ?l' => let r := vs_peel l' in
                 lazymatch r with (?hs, ?t) => constr:((x :: hs, t)) end
  | _ => constr:(([] : list word, l))
  end.

(** A word list with its explicit head words as [cons] cells (convertible). *)
Ltac vs_wnorm l :=
  lazymatch l with
  | ?x :: ?l' => let r := vs_wnorm l' in constr:(x :: r)
  | drop 0 ?l' => vs_wnorm l'
  | drop (S ?n) (?x :: ?l') => vs_wnorm constr:(drop n l')
  | take 0 _ => constr:(@nil word)
  | take (S ?n) (?x :: ?l') => let r := vs_wnorm constr:(take n l') in constr:(x :: r)
  | ?a ++ ?b =>
      let a' := vs_wnorm a in
      lazymatch a' with
      | [] => vs_wnorm b
      | ?x :: ?a'' => let r := vs_wnorm constr:(a'' ++ b) in constr:(x :: r)
      | _ => l
      end
  | _ => l
  end.

Ltac vs_len l :=
  lazymatch l with
  | [] => constr:(0%nat)
  | _ :: ?l' => let n := vs_len l' in constr:(S n)
  end.

Ltac vs_nth l n :=
  lazymatch n with
  | O => lazymatch l with ?x :: _ => x end
  | S ?n' => lazymatch l with _ :: ?l' => vs_nth l' n' end
  end.

Ltac vs_set l n x :=
  lazymatch n with
  | O => lazymatch l with _ :: ?l' => constr:(x :: l') end
  | S ?n' => lazymatch l with ?y :: ?l' => let r := vs_set l' n' x in constr:(y :: r) end
  end.

(** [hs `at_type` vmword L ++ tl], explicit. *)
Ltac vs_words L hs tl :=
  lazymatch hs with
  | [] => tl
  | ?w :: ?hs' => let r := vs_words L hs' tl in constr:(((w @ vmword L)%I) :: r)
  end.

(** [ts] with only [vmword L] types: their words. *)
Ltac vs_unwords L ts :=
  lazymatch ts with
  | [] => constr:([] : list word)
  | with_refinement (vmword L) ?w :: ?ts' => let r := vs_unwords L ts' in constr:(w :: r)
  end.

Ltac vs_app l1 l2 :=
  lazymatch l1 with
  | [] => l2
  | ?x :: ?l => let r := vs_app l l2 in constr:(x :: r)
  end.

Ltac vs_zlit c := lazymatch c with Z0 => c | Zpos _ => c | Zneg _ => c end.

(** [idx] as [stack_free L ws + c] with a literal [c]. *)
Ltac vs_parse_idx idx :=
  lazymatch idx with
  | (?a + ?c)%Z => let c := vs_zlit c in let r := vs_parse_idx a in
      lazymatch r with (?L, ?ws, ?c0) => let s := eval vm_compute in (c0 + c)%Z in constr:((L, ws, s)) end
  | (?a - ?c)%Z => let c := vs_zlit c in let r := vs_parse_idx a in
      lazymatch r with (?L, ?ws, ?c0) => let s := eval vm_compute in (c0 - c)%Z in constr:((L, ws, s)) end
  | Z.of_nat (stack_free ?L ?ws) => constr:((L, ws, 0%Z))
  end.

(** [idx] as [base + c] with a literal [c]. *)
Ltac vs_strip idx :=
  lazymatch idx with
  | (?a + ?c)%Z =>
      lazymatch c with
      | Z0 => let r := vs_strip a in r
      | Zpos _ => let r := vs_strip a in
          lazymatch r with (?b, ?c0) => let s := eval vm_compute in (c0 + c)%Z in constr:((b, s)) end
      | Zneg _ => let r := vs_strip a in
          lazymatch r with (?b, ?c0) => let s := eval vm_compute in (c0 + c)%Z in constr:((b, s)) end
      | _ => constr:((idx, 0%Z))
      end
  | (?a - ?c)%Z =>
      lazymatch c with
      | Z0 => let r := vs_strip a in r
      | Zpos _ => let r := vs_strip a in
          lazymatch r with (?b, ?c0) => let s := eval vm_compute in (c0 - c)%Z in constr:((b, s)) end
      | Zneg _ => let r := vs_strip a in
          lazymatch r with (?b, ?c0) => let s := eval vm_compute in (c0 - c)%Z in constr:((b, s)) end
      | _ => constr:((idx, 0%Z))
      end
  | _ => constr:((idx, 0%Z))
  end.

(** [idx] as [stack_free L ws + e + c] with a symbolic [e]: [(L, ws, e, c)]. *)
Ltac vs_parse_sym idx :=
  let r := vs_strip idx in
  lazymatch r with (?b, ?c) =>
  lazymatch b with (?a + ?e)%Z =>
  let r0 := vs_parse_idx a in
  lazymatch r0 with (?L, ?ws, ?c0) =>
    let s := eval vm_compute in (c0 + c)%Z in constr:((L, ws, e, s))
  end end end.

(** The offset, relative to the stack pointer of [ws0], of [c] words above
    the stack pointer of [wsA]. *)
Ltac vs_rebase ws0 wsA c :=
  lazymatch constr:((ws0, wsA)) with
  | (?x, ?x) => c
  | _ =>
      let r0 := vs_peel ws0 in let rA := vs_peel wsA in
      lazymatch constr:((r0, rA)) with ((?h0, ?t), (?hA, ?t)) =>
        let n0 := vs_len h0 in let nA := vs_len hA in
        eval vm_compute in (c + Z.of_nat n0 - Z.of_nat nA)%Z
      end
  end.

(** Arithmetic about the stack geometry. *)
Ltac vs_lia :=
  unfold stack_free; cbn [length app vl_cap vmlay_set_addr];
  repeat match goal with H : context [length (_ :: _)] |- _ => progress cbn [length] in H end;
  lia.

(** A view of [tys] whose tail [ws] is not a [cons]: [(L, ws0, k, ts, ws)]. *)
Ltac vs_view tys :=
  lazymatch tys with
  | stack_tys ?L ?ws0 =>
      let r := vs_peel ws0 in
      lazymatch r with (?hs, ?t) =>
        let ts := vs_words L hs (@nil type) in constr:((L, ws0, 0%nat, ts, t)) end
  | stack_view ?L ?ws0 ?k ?ts ?ws =>
      let r := vs_peel ws in
      lazymatch r with (?hs, ?t) =>
        let ts' := vs_words L hs (@nil type) in let ts'' := vs_app ts ts' in
        constr:((L, ws0, k, ts'', t)) end
  end.

(** Proves [tys = stack_view L ws0 k ts ws] for the view computed by [vs_view]
    and extended below to [k]. *)
Ltac vs_view_eq :=
  lazymatch goal with
  | |- ?tys = stack_view ?L ?ws0 ?k ?ts ?ws =>
      lazymatch tys with
      | stack_tys _ _ => rw stack_tys_view
      | _ => idtac
      end;
      rw ?stack_view_above;
      lazymatch goal with
      | |- stack_view _ _ ?k0 _ _ = _ =>
          tryif constr_eq k0 k then idtac else
            (rw (stack_view_below L ws0 k0 k); [|vs_lia|lia])
      end;
      reflexivity
  end.

(** The view of [tys] that covers the slot [idx]: [(L, ws0, k, ts, ws, j)]
    with [j] the position of the slot in [ts]. Fails if [idx] is not a
    constant offset from a stack pointer, or beyond the explicit words. *)
Ltac vs_locate tys idx :=
  let v := vs_view tys in
  lazymatch v with (?L, ?ws0, ?k, ?ts, ?ws) =>
  let r := vs_parse_idx idx in
  lazymatch r with (L, ?wsA, ?c) =>
  let d := vs_rebase ws0 wsA c in
  let pos := eval vm_compute in (d + Z.of_nat k)%Z in
  let k' := eval vm_compute in (if (pos <? 0)%Z then Z.to_nat (- d) else k) in
  let nk := eval vm_compute in (k' - k)%nat in
  let ts' := eval cbn [replicate app] in (replicate nk (uninit value_ly) ++ ts) in
  let j := eval vm_compute in (Z.to_nat (d + Z.of_nat k')) in
  let n' := vs_len ts' in
  let b := eval vm_compute in (j <? n')%nat in
  lazymatch b with true => constr:((L, ws0, k', ts', ws, j)) end
  end end.


(** A window at a symbolic offset: [(L, ws0, m, ts, j)] with the slot [idx]
    at position [j] of [ts] (the window is created, or extended by one word
    above). *)
Ltac vs_slocate tys idx :=
  let r := vs_parse_sym idx in
  lazymatch r with (?L, ?wsA, ?e, ?c) =>
  lazymatch tys with
  | stack_tys L wsA =>
      let m := lazymatch c with
               | Z0 => constr:(Z.to_nat e)
               | _ => constr:(Z.to_nat (e + c))
               end in
      constr:((L, wsA, m, [((wsA !!! (m + 0)%nat) @ vmword L)%I], 0%nat))
  | stack_sview L wsA ?m ?ts =>
      let c0 := lazymatch m with
                | Z.to_nat (e + ?c0) => c0
                | Z.to_nat e => constr:(0%Z)
                end in
      let o := eval vm_compute in (c - c0)%Z in
      let n := vs_len ts in
      lazymatch o with
      | Zneg _ => fail
      | _ =>
          let j := eval vm_compute in (Z.to_nat o) in
          let b := eval vm_compute in (Nat.ltb j n) in
          lazymatch b with
          | true => constr:((L, wsA, m, ts, j))
          | false =>
              let b' := eval vm_compute in (Nat.eqb j n) in
              lazymatch b' with true =>
                let ts' := vs_app ts constr:([((wsA !!! (m + n)%nat) @ vmword L)%I]) in
                constr:((L, wsA, m, ts', j))
              end
          end
      end
  end end.

(** Proves [tys = stack_sview L ws0 m ts] for the window of [vs_slocate]. *)
Ltac vs_sview_eq :=
  lazymatch goal with
  | |- stack_tys ?L ?ws0 = stack_sview _ _ ?m _ =>
      rw (stack_tys_sview L ws0 m) (stack_sview_above L ws0 m []); [reflexivity|vs_lia]
  | |- ?t = ?t => reflexivity
  | |- stack_sview ?L ?ws0 ?m ?ts = _ =>
      rw (stack_sview_above L ws0 m ts); [reflexivity|vs_lia]
  end.

(** ** Lithium tactics *)

(** The type of the slot [idx], if [vs_locate] finds it. *)
Definition stack_lookup `{!typeG Σ} (wr : bool) (tys : list type) (idx : Z) (T : option type → iProp Σ) : iProp Σ :=
  ∃ o, ⌜if o is Some ty then 0 ≤ idx ∧ tys !! Z.to_nat idx = Some ty else True⌝ ∗ T o.
Arguments stack_lookup : simpl never.
Global Typeclasses Opaque stack_lookup.

(** [<[Z.to_nat idx := t]> tys], computed. *)
Definition stack_put `{!typeG Σ} (tys : list type) (idx : Z) (t : type) (T : list type → iProp Σ) : iProp Σ :=
  ∃ tys', ⌜<[Z.to_nat idx := t]> tys = tys'⌝ ∗ T tys'.
Arguments stack_put : simpl never.
Global Typeclasses Opaque stack_put.

(** After a read of [ty] at [idx]: [tys] is unchanged if [t] is [ty]. *)
Definition stack_put_read `{!typeG Σ} (tys : list type) (idx : Z) (ty t : type) (T : list type → iProp Σ) : iProp Σ :=
  ∃ tys', ⌜tys !! Z.to_nat idx = Some ty → <[Z.to_nat idx := t]> tys = tys'⌝ ∗ T tys'.
Arguments stack_put_read : simpl never.
Global Typeclasses Opaque stack_put_read.

(** A slot among the words [X] of the view, at a symbolic offset [j]: the
    arithmetic [R] that places it there is left as a side condition when
    [lia] does not prove it at once. *)
Definition stack_lookup_word `{!typeG Σ} (tys : list type) (idx : Z)
    (T : option (vmlay * list word * nat * Prop) → iProp Σ) : iProp Σ :=
  ∃ o, ⌜if o is Some (L, X, j, R) then
         R → 0 ≤ idx ∧ ∀ w, X !! j = Some w → tys !! Z.to_nat idx = Some (w @ vmword L)%I
       else True⌝ ∗ T o.
Arguments stack_lookup_word : simpl never.
Global Typeclasses Opaque stack_lookup_word.

Section tac.
  Context `{!typeG Σ}.

  Lemma stack_lookup_some Δ M wr tys idx ty (T : option type → iProp Σ) :
    0 ≤ idx ∧ tys !! Z.to_nat idx = Some ty →
    LiEntailsShelved Δ M (T (Some ty)) → LiEntails Δ M (li_tactic (stack_lookup wr tys idx) T).
  Proof.
    rw /LiEntails /LiEntailsShelved /li_tactic /stack_lookup => ?. rw environments.envs_entails_unseal => ->. apply: li_modal_mono. iIntros "?". iExists (Some ty). by iFrame.
  Qed.

  Lemma stack_lookup_none Δ M wr tys idx (T : option type → iProp Σ) :
    LiEntailsShelved Δ M (T None) → LiEntails Δ M (li_tactic (stack_lookup wr tys idx) T).
  Proof.
    rw /LiEntails /LiEntailsShelved /li_tactic /stack_lookup. rw environments.envs_entails_unseal => ->. apply: li_modal_mono. iIntros "?". iExists None. by iFrame.
  Qed.

  Lemma stack_put_tac Δ M tys idx t tys' (T : list type → iProp Σ) :
    <[Z.to_nat idx := t]> tys = tys' →
    LiEntailsShelved Δ M (T tys') → LiEntails Δ M (li_tactic (stack_put tys idx t) T).
  Proof.
    rw /LiEntails /LiEntailsShelved /li_tactic /stack_put => ?. rw environments.envs_entails_unseal => ->. apply: li_modal_mono. iIntros "?". iExists tys'. by iFrame.
  Qed.

  Lemma stack_put_read_id Δ M tys idx ty (T : list type → iProp Σ) :
    LiEntailsShelved Δ M (T tys) → LiEntails Δ M (li_tactic (stack_put_read tys idx ty ty) T).
  Proof.
    rw /LiEntails /LiEntailsShelved /li_tactic /stack_put_read. rw environments.envs_entails_unseal => ->. apply: li_modal_mono. iIntros "?". iExists tys. iFrame. iPureIntro. apply: list_insert_id.
  Qed.

  Lemma stack_put_read_tac Δ M tys idx ty t (T : list type → iProp Σ) :
    LiEntails Δ M (li_tactic (stack_put tys idx t) T) →
    LiEntails Δ M (li_tactic (stack_put_read tys idx ty t) T).
  Proof.
    rw /LiEntails /li_tactic /stack_put_read /stack_put. rw environments.envs_entails_unseal => ->. apply: li_modal_mono. iIntros "(%tys' & % & ?)". iExists tys'. by iFrame.
  Qed.

  Lemma stack_lookup_view tys idx L ws0 k ts ws j t :
    tys = stack_view L ws0 k ts ws → 0 ≤ idx ∧ Z.to_nat idx = (stack_free L ws0 - k + j)%nat →
    ts !! j = Some t → 0 ≤ idx ∧ tys !! Z.to_nat idx = Some t.
  Proof. move=> -> [? ?] ?. split; [done|]. by apply: stack_view_lookup. Qed.

  Lemma stack_put_view tys idx L ws0 k ts ws j t ts' :
    tys = stack_view L ws0 k ts ws → Z.to_nat idx = (stack_free L ws0 - k + j)%nat →
    (j < length ts)%nat → <[j := t]> ts = ts' →
    <[Z.to_nat idx := t]> tys = stack_view L ws0 k ts' ws.
  Proof. move=> -> ? ? <-. by apply: stack_view_insert. Qed.
  Lemma stack_lookup_word_some Δ M tys idx L X j (R : Prop) T :
    (R → 0 ≤ idx ∧ ∀ w, X !! j = Some w → tys !! Z.to_nat idx = Some (w @ vmword L)%I) →
    LiEntailsShelved Δ M (T (Some (L, X, j, R))) → LiEntails Δ M (li_tactic (stack_lookup_word tys idx) T).
  Proof.
    rw /LiEntails /LiEntailsShelved /li_tactic /stack_lookup_word => ?. rw environments.envs_entails_unseal => ->.
    apply: li_modal_mono. iIntros "?". iExists (Some (L, X, j, R)). by iFrame.
  Qed.

  Lemma stack_lookup_word_none Δ M tys idx T :
    LiEntailsShelved Δ M (T None) → LiEntails Δ M (li_tactic (stack_lookup_word tys idx) T).
  Proof.
    rw /LiEntails /LiEntailsShelved /li_tactic /stack_lookup_word. rw environments.envs_entails_unseal => ->.
    apply: li_modal_mono. iIntros "?". iExists None. by iFrame.
  Qed.

  Lemma stack_word_view tys idx L ws0 k ts X j (R : Prop) :
    tys = stack_view L ws0 k ts X →
    (R → 0 ≤ idx ∧ Z.to_nat idx = (stack_free L ws0 - k + length ts + j)%nat) →
    R → 0 ≤ idx ∧ ∀ w, X !! j = Some w → tys !! Z.to_nat idx = Some (w @ vmword L)%I.
  Proof.
    move=> -> H /H [? Hi]. split; [done|]. move=> w Hw. rw Hi /stack_view.
    rw lookup_app_r length_replicate; [|lia].
    have -> : (stack_free L ws0 - k + length ts + j - (stack_free L ws0 - k) = length ts + j)%nat by lia.
    rw lookup_app_r; [|lia]. have -> : (length ts + j - length ts = j)%nat by lia.
    by rw list_lookup_fmap Hw.
  Qed.
  Lemma stack_lookup_sview tys idx L ws0 m ts j t :
    tys = stack_sview L ws0 m ts →
    (m ≤ length ws0)%nat ∧ 0 ≤ idx ∧ Z.to_nat idx = (stack_free L ws0 + m + j)%nat →
    ts !! j = Some t → 0 ≤ idx ∧ tys !! Z.to_nat idx = Some t.
  Proof. move=> -> [? [? ?]] ?. split; [done|]. by apply: stack_sview_lookup. Qed.

  Lemma stack_put_sview tys idx L ws0 m ts j t ts' :
    tys = stack_sview L ws0 m ts →
    (m ≤ length ws0)%nat ∧ 0 ≤ idx ∧ Z.to_nat idx = (stack_free L ws0 + m + j)%nat →
    (j < length ts)%nat → <[j := t]> ts = ts' →
    <[Z.to_nat idx := t]> tys = stack_sview L ws0 m ts'.
  Proof. move=> -> [? [? ?]] ? <-. by apply: stack_sview_insert. Qed.

  Lemma stack_sview_le_res (P : Prop) L ws0 m ts1 qs X :
    (m + length ts1 ≤ length ws0 ≤ vl_cap L)%nat → length qs = length ts1 →
    drop (m + length ts1) ws0 = X →
    (P → Forall2 slot_le ts1 (qs `at_type` vmword L)%I) → P →
    Forall2 slot_le (stack_sview L ws0 m ts1) (stack_tys L (qs ++ X)).
  Proof. move=> ? ? ? H ?. apply: stack_sview_le => //. by apply: H. Qed.
End tac.

Ltac vs_lookup_tac :=
  lazymatch goal with
  | |- LiEntails _ _ (li_tactic (stack_lookup ?wr ?tys ?idx) _) =>
      first [
        let r := vs_locate tys idx in
        lazymatch r with (?L, ?ws0, ?k, ?ts, ?ws, ?j) =>
          let t := vs_nth ts j in
          eapply (stack_lookup_some _ _ wr tys idx t);
          [ apply: (stack_lookup_view tys idx L ws0 k ts ws j t);
            [ vs_view_eq | vs_lia | reflexivity ]
          | shelve ]
        end
      | lazymatch wr with true => idtac end;
        let r := vs_slocate tys idx in
        lazymatch r with (?L, ?ws0, ?m, ?ts, ?j) =>
          let t := vs_nth ts j in
          eapply (stack_lookup_some _ _ wr tys idx t);
          [ apply: (stack_lookup_sview tys idx L ws0 m ts j t);
            [ vs_sview_eq | vs_lia | reflexivity ]
          | shelve ]
        end
      | eapply stack_lookup_none; shelve ]
  end.
Global Hint Extern 10 (LiEntails _ _ (li_tactic (stack_lookup _ _ _) _)) => vs_lookup_tac : li_entails.


Ltac vs_lookup_word_tac :=
  lazymatch goal with
  | |- LiEntails _ _ (li_tactic (stack_lookup_word ?tys ?idx) _) =>
      first [
        let v := vs_view tys in
        lazymatch v with (?L, ?ws0, ?k, ?ts, ?X) =>
        let r := match idx with
                 | _ => vs_parse_sym idx
                 | _ => let r0 := vs_parse_idx idx in
                        lazymatch r0 with (?L0, ?ws, ?c) => constr:((L0, ws, 0%Z, c)) end
                 end in
        lazymatch r with (L, ?wsA, ?e, ?c) =>
        let d := vs_rebase ws0 wsA c in
        let n := vs_len ts in
        let c' := eval vm_compute in (d + Z.of_nat k - Z.of_nat n)%Z in
        let j := lazymatch e with
                 | 0%Z => lazymatch c' with
                          | Z0 => constr:(0%nat)
                          | Zpos _ => eval vm_compute in (Z.to_nat c')
                          end
                 | _ => lazymatch c' with
                        | Z0 => constr:(Z.to_nat e)
                        | Zpos _ => let c'' := eval vm_compute in (Z.to_nat c') in constr:((Z.to_nat e + c'')%nat)
                        | Zneg _ => constr:(Z.to_nat (e + c'))
                        end
                 end in
        let A := constr:(0 ≤ idx ∧ Z.to_nat idx = (stack_free L ws0 - k + n + j)%nat) in
        let R := match goal with _ => let _ := constr:(ltac:(vs_lia) : A) in constr:(True) | _ => A end in
        eapply (stack_lookup_word_some _ _ tys idx L X j R);
        [ apply: (stack_word_view tys idx L ws0 k ts X j R);
          [ vs_view_eq | first [ move=> _; vs_lia | exact: id ] ]
        | shelve ]
        end end
      | eapply stack_lookup_word_none; shelve ]
  end.
Global Hint Extern 10 (LiEntails _ _ (li_tactic (stack_lookup_word _ _) _)) => vs_lookup_word_tac : li_entails.

(** After a write: fold the view into [stack_tys] if it holds words only. *)
Ltac vs_put_tac :=
  lazymatch goal with
  | |- LiEntails _ _ (li_tactic (stack_put ?tys ?idx ?t) _) =>
      first [
        let r := vs_locate tys idx in
        lazymatch r with (?L, ?ws0, ?k, ?ts, ?ws, ?j) =>
          let ts' := vs_set ts j t in
          first [
            let qs := vs_unwords L ts' in
            let qws := vs_app qs ws in
            eapply (stack_put_tac _ _ tys idx t (stack_tys L qws));
            [ etrans; [apply: (stack_put_view tys idx L ws0 k ts ws j t ts');
                       [vs_view_eq | vs_lia | (cbn [length]; lia) | reflexivity] |];
              change (stack_tys L qws) with (stack_tys L (qs ++ ws));
              apply: (stack_view_fold L ws0 k qs ws); vs_lia
            | shelve ]
          | eapply (stack_put_tac _ _ tys idx t (stack_view L ws0 k ts' ws));
            [ apply: (stack_put_view tys idx L ws0 k ts ws j t ts');
              [vs_view_eq | vs_lia | (cbn [length]; lia) | reflexivity]
            | shelve ] ]
        end
      | let r := vs_slocate tys idx in
        lazymatch r with (?L, ?ws0, ?m, ?ts, ?j) =>
          let ts' := vs_set ts j t in
          eapply (stack_put_tac _ _ tys idx t (stack_sview L ws0 m ts'));
          [ apply: (stack_put_sview tys idx L ws0 m ts j t ts');
            [vs_sview_eq | vs_lia | (cbn [length]; lia) | reflexivity]
          | shelve ]
        end
      | eapply (stack_put_tac _ _ tys idx t (<[Z.to_nat idx := t]> tys)); [reflexivity|shelve] ]
  end.
Global Hint Extern 10 (LiEntails _ _ (li_tactic (stack_put _ _ _) _)) => vs_put_tac : li_entails.
Global Hint Extern 10 (LiEntails _ _ (li_tactic (stack_put_read _ _ _ _) _)) =>
  first [ eapply stack_put_read_id; shelve | eapply stack_put_read_tac; vs_put_tac ] : li_entails.

(** ** Comparing a view with the stack of a specification *)
Class StackLe `{!typeG Σ} (tys1 tys2 : list type) (P : Prop) : Prop :=
  stack_le_pf : P → Forall2 slot_le tys1 tys2.
Global Hint Mode StackLe + + + + - : typeclass_instances.

(** One slot: solved, or a residual condition. *)
Ltac vs_slot :=
  lazymatch goal with
  | |- slot_le ?t ?t => apply: slot_le_refl
  | |- slot_le (with_refinement (vmword ?L) ?w) (with_refinement (vmword ?L) ?w) => apply: slot_le_refl
  | |- slot_le _ (uninit value_ly) => apply: slot_le_uninit; done
  end.
Ltac vs_slot_res :=
  lazymatch goal with
  | |- _ → slot_le (with_refinement (vmword _) _) (with_refinement (vmword _) _) => exact: slot_le_vmword
  | |- _ → slot_le (with_refinement (int i64) _) (with_refinement (vmword _) (WInt _)) => exact: slot_le_int_WInt
  | |- _ → slot_le (with_refinement (int i64) _) (with_refinement (vmword _) (WRet _)) => exact: slot_le_int_WRet
  | |- _ → slot_le (with_refinement (intptr i64) _) (with_refinement (vmword _) (WCode _)) => exact: slot_le_intptr_WCode
  | |- _ → slot_le (with_refinement (intptr i64) _) (with_refinement (vmword _) (WAtom _)) => exact: slot_le_intptr_WAtom
  | |- _ → slot_le _ (uninit value_ly) => exact: slot_le_uninit
  end.
Ltac vs_slots :=
  lazymatch goal with
  | |- _ → Forall2 slot_le [] [] => exact: slots_nil
  | |- _ → Forall2 slot_le (_ :: _) (_ :: _) =>
      first [ eapply slots_ok; [vs_slot|vs_slots]
            | eapply slots_res; [vs_slot_res|vs_slots] ]
  end.

(** [StackLe (stack_view ...) (stack_tys L ws2) ?P]. *)
Lemma stack_le_refl `{!typeG Σ} tys : StackLe tys tys True.
Proof. move=> _. apply: Forall_Forall2_diag. apply Forall_forall => ? _. apply: slot_le_refl. Qed.

Ltac vs_stack_le :=
  lazymatch goal with
  | |- StackLe ?tys ?tys _ => exact: stack_le_refl
  | |- StackLe (stack_sview ?L ?ws0 ?m ?ts1) (stack_tys ?L2 ?ws2) _ =>
      tryif has_evar L2 then fail else idtac;
      tryif has_evar ws2 then fail else idtac;
      lazymatch L2 with L =>
      let ws2s := vs_wnorm ws2 in
      let r := vs_peel ws2s in
      lazymatch r with (?qs, ?X) =>
      let qts := vs_words L qs (@nil type) in
      rw /StackLe; change (stack_tys L2 ws2) with (stack_tys L (qs ++ X));
      apply: (stack_sview_le_res _ L ws0 m ts1 qs X);
      [ vs_lia | reflexivity | f_equal; vs_lia
      | change (qs `at_type` vmword L)%I with qts; vs_slots ]
      end end
  | |- StackLe ?tys1 (stack_tys ?L2 ?ws2) _ =>
      tryif has_evar L2 then fail else idtac;
      tryif has_evar ws2 then fail else idtac;
      let v := vs_view tys1 in
      lazymatch v with (?L, ?ws0, ?k1, ?ts1, ?X) =>
      lazymatch L2 with L =>
      let ws2s := vs_wnorm ws2 in
      let r := vs_peel ws2s in
      lazymatch r with (?qs, X) =>
      let n1 := vs_len ts1 in let nq := vs_len qs in
      (* the source window ends [m] words above the anchor *)
      let m := eval vm_compute in (Z.of_nat n1 - Z.of_nat k1)%Z in
      let k2 := eval vm_compute in (Z.to_nat (Z.of_nat nq - m)) in
      let n2 := eval vm_compute in (Z.to_nat (m - Z.of_nat nq)) in
      let K := eval vm_compute in (Nat.max k1 k2) in
      let n1' := eval vm_compute in (K - k1)%nat in
      let ts1' := eval cbn [replicate app] in (replicate n1' (uninit value_ly) ++ ts1) in
      let qts := vs_words L qs (@nil type) in
      let n2' := eval vm_compute in (K - k2 + n2)%nat in
      let ts2' := eval cbn [replicate app] in (replicate n2' (uninit value_ly) ++ qts) in
      rw /StackLe;
      let E1 := fresh "E" in let E2 := fresh "E" in
      assert (E1 : tys1 = stack_view L ws0 K ts1' X) by vs_view_eq;
      assert (E2 : stack_tys L2 ws2 = stack_view L ws0 K ts2' X) by
        (change (stack_tys L2 ws2) with (stack_tys L (qs ++ X));
         rw (stack_tys_as_view L ws0 k2 n2 qs X); [|vs_lia];
         tryif constr_eq k2 K then reflexivity else
           (rw (stack_view_below L ws0 k2 K); [reflexivity|vs_lia|lia]));
      apply: (slots_le_eq _ _ _ _ _ E1 E2); clear E1 E2;
      apply: stack_view_slots_le; vs_slots
      end end end
  end.
Global Hint Extern 10 (StackLe _ _ _) => vs_stack_le : typeclass_instances.

(** ** The rules *)
Section rules.
  Context `{!typeG Σ}.

  (** The stack array, found by its location. *)
  Definition FindStackArr (L : vmlay) :=
    {| fic_A := list type; fic_Prop tys := (vl_stk L ◁ₗ array value_ly tys)%I; |}.
  Lemma find_in_context_stack_arr L T :
    find_in_context (FindStackArr L) T :-
      pattern: tys, vl_stk L ◁ₗ array value_ly tys; return T tys.
  Proof. iDestruct 1 as (tys) "[Hs HT]". iExists tys. iFrame. Qed.
  Definition find_in_context_stack_arr_inst := [instance find_in_context_stack_arr with FICSyntactic].
  Global Existing Instance find_in_context_stack_arr_inst | 1.

  Lemma type_read_stack_slot l L idx len ot mc T tys ty :
    0 ≤ idx → tys !! Z.to_nat idx = Some ty →
    vl_stk L ◁ₗ array value_ly tys -∗
    typed_read_end false ⊤ l Own ty ot mc (λ v tyl tyv,
      li_tactic (stack_put_read tys idx ty tyl) (λ tys',
        vl_stk L ◁ₗ array value_ly tys' -∗ T v (array_ptr value_ly (vl_stk L) idx len) tyv)) -∗
    typed_read_end false ⊤ l Own (array_ptr value_ly (vl_stk L) idx len) ot mc T.
  Proof.
    rw /li_tactic /stack_put_read. iIntros (? Hty) "Harr HT".
    iApply typed_read_end_mono_strong; [done|]. iIntros "H !>".
    rw !/(ty_own (array_ptr _ _ _ _))/=. iDestruct "H" as "(->&%&%&Hb)".
    rw !/(ty_own (array _ _))/=. iDestruct "Harr" as "[% [#Hinb Hcontents]]".
    iDestruct (big_sepL_insert_acc with "Hcontents") as "[Hl Hc]" => //.
    rw Z2Nat.id//.
    iFrame "Hl". iExists True%I. iSplit; [done|]. iApply (typed_read_end_wand with "HT").
    iIntros (v ty1 ty2) "Hupdate ? Hoffset Hv !>".
    iDestruct "Hupdate" as (tys' Htys') "Hupdate". have ? := Htys' Hty. subst tys'.
    iDestruct ("Hc" with "Hoffset") as "Hc". rw !/(ty_own (array _ _))/=.
    rw length_insert. iFrame. iExists _. iSplitL "Hb"; last first.
    - iApply "Hupdate". by iFrame "∗#%".
    - rw /(ty_own (array_ptr _ _ _ _))/=. by iFrame "∗#%".
  Qed.

  Lemma type_read_stack l L idx len ot mc T :
    find_in_context (FindStackArr L) (λ tys,
      li_tactic (stack_lookup false tys idx) (λ o,
        match o with
        | Some ty =>
            typed_read_end false ⊤ l Own ty ot mc (λ v tyl tyv,
              li_tactic (stack_put_read tys idx ty tyl) (λ tys',
                vl_stk L ◁ₗ array value_ly tys' -∗ T v (array_ptr value_ly (vl_stk L) idx len) tyv))
        | None =>
          li_tactic (stack_lookup_word tys idx) (λ o',
            match o' with
            | Some (L', X, j, R) =>
                ⌜R⌝ ∗ ⌜(j < length X)%nat⌝ ∗ ∀ w, ⌜X !! j = Some w⌝ -∗
                typed_read_end false ⊤ l Own (w @ vmword L') ot mc (λ v tyl tyv,
                  li_tactic (stack_put_read tys idx (w @ vmword L') tyl) (λ tys',
                    vl_stk L ◁ₗ array value_ly tys' -∗ T v (array_ptr value_ly (vl_stk L) idx len) tyv))
            | None =>
                vl_stk L ◁ₗ array value_ly tys -∗
                ∃ tys0, vl_stk L ◁ₗ array value_ly tys0 ∗ ⌜idx < length tys0⌝ ∗ ⌜len = length tys0⌝ ∗
                ∀ ty, ⌜tys0 !! Z.to_nat idx = Some ty⌝ -∗
                  typed_read_end false ⊤ l Own ty ot mc (λ v tyl tyv,
                    vl_stk L ◁ₗ array value_ly (<[Z.to_nat idx := tyl]> tys0) -∗
                    T v (array_ptr value_ly (vl_stk L) idx len) tyv)
            end)
        end))
    ⊢ typed_read_end false ⊤ l Own (array_ptr value_ly (vl_stk L) idx len) ot mc T.
  Proof.
    rw /li_tactic /stack_lookup /stack_lookup_word. iDestruct 1 as (tys) "[Harr (%o & %Ho & HT)]".
    case: o Ho => [ty [? Hty] | _].
    { by iApply (type_read_stack_slot with "Harr HT"). }
    iDestruct "HT" as (o' Ho') "HT".
    case: o' Ho' => [[[[L' X] j] R] HR | _]; last first.
    { iDestruct ("HT" with "Harr") as "HT". iApply type_read_array_ptr. liFromSyntax. done. }
    iDestruct "HT" as (HRp Hj) "HT". have [? Hw] := HR HRp.
    have [w Hwj] := lookup_lt_is_Some_2 _ _ Hj.
    iApply (type_read_stack_slot with "Harr [HT]"); [done|by apply: Hw|]. by iApply "HT".
  Qed.
  Definition type_read_stack_inst := [instance type_read_stack].
  Global Existing Instance type_read_stack_inst | 5.

  Lemma type_write_stack L idx len ot v ty l T :
    find_in_context (FindStackArr L) (λ tys,
      li_tactic (stack_lookup true tys idx) (λ o,
        match o with
        | Some tyl =>
            typed_write_end false ⊤ ot v ty l Own tyl (λ tyv,
              li_tactic (stack_put tys idx tyv) (λ tys',
                vl_stk L ◁ₗ array value_ly tys' -∗ T (array_ptr value_ly (vl_stk L) idx len)))
        | None =>
            vl_stk L ◁ₗ array value_ly tys -∗
            ∃ tys0, vl_stk L ◁ₗ array value_ly tys0 ∗ ⌜idx < length tys0⌝ ∗ ⌜len = length tys0⌝ ∗
            ∀ tyl, ⌜tys0 !! Z.to_nat idx = Some tyl⌝ -∗
              typed_write_end false ⊤ ot v ty l Own tyl (λ tyv,
                vl_stk L ◁ₗ array value_ly (<[Z.to_nat idx := tyv]> tys0) -∗
                T (array_ptr value_ly (vl_stk L) idx len))
        end))
    ⊢ typed_write_end false ⊤ ot v ty l Own (array_ptr value_ly (vl_stk L) idx len) T.
  Proof.
    rw /li_tactic /stack_lookup /stack_put. iDestruct 1 as (tys) "[Harr (%o & %Ho & HT)]".
    case: o Ho => [tyl [? Htyl] | ?]; last first.
    { iDestruct ("HT" with "Harr") as "HT". iApply type_write_array_ptr. liFromSyntax. done. }
    iApply typed_write_end_mono_strong; [done|]. iIntros "Hv Hptr !>".
    rw !/(ty_own (array_ptr _ _ _ _))/=. iDestruct "Hptr" as "(-> & % & % & Hb)".
    rw !/(ty_own (array _ _))/=. iDestruct "Harr" as "[% [#Hinb Hcontents]]".
    iDestruct (big_sepL_insert_acc with "Hcontents") as "[Hl Hc]" => //.
    rw Z2Nat.id//.
    iFrame "Hv Hl". iExists True%I. iSplit; [done|]. iApply (typed_write_end_wand with "HT").
    iIntros (ty') "HT _ Hoffset !>". iDestruct "HT" as (tys' <-) "HT".
    iExists _. iSplitL "Hb"; last first.
    - iApply "HT". rw !/(ty_own (array _ _))/= length_insert. iFrame "#%". by iApply ("Hc" with "Hoffset").
    - rw /(ty_own (array_ptr _ _ _ _))/=. by iFrame "∗#%".
  Qed.
  Definition type_write_stack_inst := [instance type_write_stack].
  Global Existing Instance type_write_stack_inst | 5.

  (** The final comparison: one pure side condition. *)
  Lemma subsume_stack_view A M l L ws0 k ts ws L2 ws2 P
      `{!StackLe (stack_view L ws0 k ts ws) (stack_tys L2 ws2) P} T :
    (⌜P⌝ ∗ ∃ x, T x)
    ⊢ subsume (l ◁ₗ array value_ly (stack_view L ws0 k ts ws)) M
        (λ x : A, l ◁ₗ array value_ly (stack_tys L2 ws2)) T.
  Proof.
    iIntros "[%HP [%x HT]] Hl !>". iExists x. iFrame "HT".
    by iApply (array_slots_le with "Hl"); apply: stack_le_pf.
  Qed.
  Definition subsume_stack_view_inst := [instance subsume_stack_view].
  Global Existing Instance subsume_stack_view_inst | 0.

  Lemma subsume_stack_tys A M l L ws L2 ws2 P
      `{!StackLe (stack_tys L ws) (stack_tys L2 ws2) P} T :
    (⌜P⌝ ∗ ∃ x, T x)
    ⊢ subsume (l ◁ₗ array value_ly (stack_tys L ws)) M
        (λ x : A, l ◁ₗ array value_ly (stack_tys L2 ws2)) T.
  Proof.
    iIntros "[%HP [%x HT]] Hl !>". iExists x. iFrame "HT".
    by iApply (array_slots_le with "Hl"); apply: stack_le_pf.
  Qed.
  Definition subsume_stack_tys_inst := [instance subsume_stack_tys].
  Global Existing Instance subsume_stack_tys_inst | 0.

  Lemma subsume_stack_sview A M l L ws0 m ts L2 ws2 P
      `{!StackLe (stack_sview L ws0 m ts) (stack_tys L2 ws2) P} T :
    (⌜P⌝ ∗ ∃ x, T x)
    ⊢ subsume (l ◁ₗ array value_ly (stack_sview L ws0 m ts)) M
        (λ x : A, l ◁ₗ array value_ly (stack_tys L2 ws2)) T.
  Proof.
    iIntros "[%HP [%x HT]] Hl !>". iExists x. iFrame "HT".
    by iApply (array_slots_le with "Hl"); apply: stack_le_pf.
  Qed.
  Definition subsume_stack_sview_inst := [instance subsume_stack_sview].
  Global Existing Instance subsume_stack_sview_inst | 0.
End rules.
