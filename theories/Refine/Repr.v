(** * Representation of abstract states (L2) by memory-level states (L3)

    [repr_state σ s]: the L3 state [σ] (Repr/Model.v: logical blocks, words)
    represents the L2 state [s] (Machine/Machine.v: abstract values).

    - Values ([repr_val h v w]): [Vint n] is [WInt n]; a [Vblock t []] is the
      static atom [WAtom t] (MAKEBLOCK 0); a [Vblock t fs] is a pointer to a
      heap block of tag [t] whose fields represent [fs]; a [Vclos cp info env]
      (accumulators included) is a pointer to a block
      [Closure_tag | WCode c | WInt info | env...] with [c] representing [cp];
      a [Vforeign k] is the word [fw k] of the foreign table [fw], kept by the
      OCaml side (the VM never inspects it, so its block, if any, is not
      described, except that it is not a closure: [fgn_ok]); a bytecode wrapper [Vcode cp] is, as built by
      MAKESWITCHBLOCK ([Rocq_alloc_small(accu, 1, Abstract_tag);
      Code_val(accu) = typlbl]), a pointer to a block
      [Abstract_tag | WCode c] with [c] representing [cp]; a return address
      [Vretaddr cp] copied from the stack into a block is the stack word
      itself, [WRet c]; a pointer [Vinfix cps env i] to the function [i] of a
      block of mutually recursive closures (CLOSUREREC) is [ptr_word b (3i)]
      (a pointer to field [3i] of the block [b], [WPtr b] for [i = 0]), where
      the block is [Closure_tag | rec_funs cs | env...] with [cs]
      representing [cps]; a type vector [Vcodes cps] is a pointer to a
      block [Abstract_tag | WCode c ...].
    - Code pointers ([repr_cp]): [Cpos p] is [p]; the static [accumulate]
      code, which L3 does not distinguish, is a fixed position [acc_pc] of
      the bytecode holding ACCUMULATE (hypothesis of Refine/Sim.v).
    - Stack: word by word; a return address [SRetAddr cp] is [WRet c].
    - [rocq_extra_args]: [Z.of_nat].

    The relation mentions logical block identities only, never addresses:
    it does not depend on the address map [vl_addr] of a [vmlay]
    (Repr/Types.v), so it is unchanged when an allocation replaces the
    layout [L] by [vmlay_set_addr L A]. That a moving collection is such a
    replacement (plus the removal of dead blocks, which [repr_state] does not
    see either) is the glue lemma of Repr/GC.v. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
Local Open Scope Z_scope.

Module M := VMC.Machine.Machine.

(** Silences the warning on the nested inductive [repr_val]. *)
Scheme All for Forall2.

Section repr.
  Context (acc_pc : Z) (fw : nat → word).

  Definition repr_cp (cp : codeptr) (c : Z) : Prop :=
    match cp with Cpos p => c = p | Caccumulate => c = acc_pc end.

  (** The word of a foreign value: an immediate, or a pointer to a block of
      the heap that is not a closure (OCaml data such as the names of the
      atoms). GRABREC reads the tag of its recursive argument ([Is_accu]),
      which on a foreign value must not find [Closure_tag], since L2 treats
      a foreign value as no accumulator. *)
  Definition fgn_ok (h : gmap blk block) (w : word) : Prop :=
    match w with
    | WPtr b => ∃ bl, h !! b = Some bl ∧ bl.(blk_tag) ≠ Closure_tag
    | WInfix _ _ => False
    | _ => True
    end.

  Lemma fgn_ok_weaken h h' w : h ⊆ h' → fgn_ok h w → fgn_ok h' w.
  Proof.
    move=> Hs. case: w => //= b [bl [Hb Ht]]. exists bl. split=> //. exact: lookup_weaken Hb Hs.
  Qed.

  Inductive repr_val (h : gmap blk block) : value → word → Prop :=
  | RInt n : repr_val h (Vint n) (WInt n)
  | RAtom t : repr_val h (Vblock t []) (WAtom t)
  | RBlock t fs b ws :
      h !! b = Some (Block t ws) → Forall2 (repr_val h) fs ws →
      repr_val h (Vblock t fs) (WPtr b)
  | RClos cp info env b c ws :
      h !! b = Some (Block Closure_tag (WCode c :: WInt info :: ws)) →
      repr_cp cp c → Forall2 (repr_val h) env ws →
      repr_val h (Vclos cp info env) (WPtr b)
  | RForeign k : fgn_ok h (fw k) → repr_val h (Vforeign k) (fw k)
  | RCode cp b c :
      h !! b = Some (Block abstract_tag [WCode c]) → repr_cp cp c →
      repr_val h (Vcode cp) (WPtr b)
  | RRetaddr cp c : repr_cp cp c → repr_val h (Vretaddr cp) (WRet c)
  | RInfix cps env i b cs ws :
      h !! b = Some (Block Closure_tag (rec_funs cs ++ ws)) →
      Forall2 repr_cp cps cs → Forall2 (repr_val h) env ws → (i < length cps)%nat →
      repr_val h (Vinfix cps env i) (ptr_word b (3 * Z.of_nat i))
  | RCodes cps b cs :
      h !! b = Some (Block abstract_tag (WCode <$> cs)) → Forall2 repr_cp cps cs →
      repr_val h (Vcodes cps) (WPtr b).

  (** Induction principle with the induction hypothesis on the fields. *)
  Section ind.
    Context (h : gmap blk block) (P : value → word → Prop).
    Hypothesis HInt : ∀ n, P (Vint n) (WInt n).
    Hypothesis HAtom : ∀ t, P (Vblock t []) (WAtom t).
    Hypothesis HBlock : ∀ t fs b ws,
      h !! b = Some (Block t ws) → Forall2 (repr_val h) fs ws → Forall2 P fs ws →
      P (Vblock t fs) (WPtr b).
    Hypothesis HClos : ∀ cp info env b c ws,
      h !! b = Some (Block Closure_tag (WCode c :: WInt info :: ws)) →
      repr_cp cp c → Forall2 (repr_val h) env ws → Forall2 P env ws →
      P (Vclos cp info env) (WPtr b).
    Hypothesis HForeign : ∀ k, fgn_ok h (fw k) → P (Vforeign k) (fw k).
    Hypothesis HCode : ∀ cp b c,
      h !! b = Some (Block abstract_tag [WCode c]) → repr_cp cp c → P (Vcode cp) (WPtr b).
    Hypothesis HRetaddr : ∀ cp c, repr_cp cp c → P (Vretaddr cp) (WRet c).
    Hypothesis HInfix : ∀ cps env i b cs ws,
      h !! b = Some (Block Closure_tag (rec_funs cs ++ ws)) →
      Forall2 repr_cp cps cs → Forall2 (repr_val h) env ws → Forall2 P env ws → (i < length cps)%nat →
      P (Vinfix cps env i) (ptr_word b (3 * Z.of_nat i)).
    Hypothesis HCodes : ∀ cps b cs,
      h !! b = Some (Block abstract_tag (WCode <$> cs)) → Forall2 repr_cp cps cs →
      P (Vcodes cps) (WPtr b).

    Fixpoint repr_val_ind' v w (H : repr_val h v w) {struct H} : P v w :=
      let fix go vs ws (H : Forall2 (repr_val h) vs ws) : Forall2 P vs ws :=
        match H with
        | List.Forall2_nil _ => List.Forall2_nil _
        | List.Forall2_cons _ _ Hx Hl =>
            List.Forall2_cons _ _ (repr_val_ind' _ _ Hx) (go _ _ Hl)
        end in
      match H with
      | RInt _ n => HInt n
      | RAtom _ t => HAtom t
      | RBlock _ t fs b ws Hb Hfs => HBlock t fs b ws Hb Hfs (go _ _ Hfs)
      | RClos _ cp info env b c ws Hb Hc Hfs =>
          HClos cp info env b c ws Hb Hc Hfs (go _ _ Hfs)
      | RForeign _ k Hk => HForeign k Hk
      | RCode _ cp b c Hb Hc => HCode cp b c Hb Hc
      | RRetaddr _ cp c Hc => HRetaddr cp c Hc
      | RInfix _ cps env i b cs ws Hb Hc Hfs Hi => HInfix cps env i b cs ws Hb Hc Hfs (go _ _ Hfs) Hi
      | RCodes _ cps b cs Hb Hc => HCodes cps b cs Hb Hc
      end.
  End ind.

  (** A larger heap (e.g. after an allocation) represents the same values. *)
  Lemma repr_val_weaken h h' v w : h ⊆ h' → repr_val h v w → repr_val h' v w.
  Proof.
    move=> Hsub H. elim/repr_val_ind': H.
    - by constructor.
    - by constructor.
    - move=> t fs b ws Hb _ IH. econstructor; [exact: lookup_weaken Hb Hsub|exact IH].
    - move=> cp info env b c ws Hb Hc _ IH. econstructor; [exact: lookup_weaken Hb Hsub|done|exact IH].
    - move=> k Hk. constructor. exact: fgn_ok_weaken Hsub Hk.
    - move=> cp b c Hb Hc. apply: RCode; [exact: lookup_weaken Hb Hsub|done].
    - by constructor.
    - move=> cps env i b cs ws Hb Hc _ IH Hi. apply: RInfix => //; exact: lookup_weaken Hb Hsub.
    - move=> cps b cs Hb Hc. apply: RCodes => //; exact: lookup_weaken Hb Hsub.
  Qed.

  Lemma repr_vals_weaken h h' vs ws :
    h ⊆ h' → Forall2 (repr_val h) vs ws → Forall2 (repr_val h') vs ws.
  Proof. move=> Hsub H. eapply Forall2_impl; first exact H. move=> v w. exact: repr_val_weaken. Qed.

  (** Stack words. *)
  Definition repr_item (h : gmap blk block) (i : stack_item) (w : word) : Prop :=
    match i, w with
    | SVal v, w => repr_val h v w
    | SRetAddr cp, WRet c => repr_cp cp c
    | SRetAddr _, _ => False
    end.

  Lemma repr_item_weaken h h' i w : h ⊆ h' → repr_item h i w → repr_item h' i w.
  Proof. case: i => [v|cp] //= Hsub. exact: repr_val_weaken. Qed.

  Lemma repr_stack_weaken h h' sp ws :
    h ⊆ h' → Forall2 (repr_item h) sp ws → Forall2 (repr_item h') sp ws.
  Proof. move=> Hsub H. eapply Forall2_impl; first exact H. move=> i w. exact: repr_item_weaken. Qed.

  Lemma repr_stack_vals h vs ws :
    Forall2 (repr_item h) (map SVal vs) ws ↔ Forall2 (repr_val h) vs ws.
  Proof.
    elim: vs ws => [|v vs IH] [|w ws] /=; split=> H; inversion H; subst; constructor => //.
    all: by apply/IH.
  Qed.

  (** ** States *)

  Record repr_state (σ : state) (s : M.state) : Prop := {
    rs_pc : repr_cp (M.st_pc s) (st_pc σ);
    rs_stack : Forall2 (repr_item (st_heap σ)) (M.st_sp s) (st_stack σ);
    rs_accu : repr_val (st_heap σ) (M.st_accu s) (st_accu σ);
    rs_env : repr_val (st_heap σ) (M.st_env s) (st_env σ);
    rs_extra : st_extra σ = Z.of_nat (M.st_extra s);
  }.
  (* The store [M.st_store s] is not constrained: see "The store" below. *)

  (** The heap may grow (allocation) without changing what is represented. *)
  Lemma repr_state_weaken σ s h' :
    st_heap σ ⊆ h' → repr_state σ s →
    repr_state (St (st_pc σ) (st_stack σ) (st_accu σ) (st_env σ) (st_extra σ) h') s.
  Proof.
    move=> Hsub [Hpc Hst Ha He Hx]. split=> //=.
    - exact: repr_stack_weaken Hst.
    - exact: repr_val_weaken Ha.
    - exact: repr_val_weaken He.
  Qed.

  (** ** The store

      The cofixpoint accumulators of L2 ([Vref], the cells of the store
      [M.st_store]) have no representation yet: no rule of [repr_val]
      relates a [Vref], and [repr_state] does not constrain the store. A
      represented value is thus read without the store, and the
      refinement lemmas hold for the L2 steps that leave the store
      unchanged (every step but CLOSURECOFIX, SETFIELD, and ACCUMULATE on
      a cofixpoint atom). *)
  Lemma repr_sfield h v w st i : repr_val h v w → sfield st v i = field v i.
  Proof. by case. Qed.

  Lemma repr_accu_args h cp info a args w st :
    repr_val h (Vclos cp info (a :: args)) w → accu_args st (Vclos cp info (a :: args)) = Some args.
  Proof. done. Qed.

  (** ACCUMULATE that leaves the store unchanged builds an immutable
      accumulator. *)
  Lemma alloc_accu_same (st : store) cp info fs v :
    alloc_accu st cp info fs = (v, st) → v = Vclos cp info fs.
  Proof.
    rw /alloc_accu. case: fs => [|a args]; first by case.
    case: is_cofix_atom; last by case.
    case=> _ /(f_equal (@length _)). rw length_app /=. lia.
  Qed.

  (** ** Blocks of mutually recursive closures *)

  Lemma nth_error_lookup_repr {A} (l : list A) n : nth_error l n = l !! n.
  Proof. by elim: l n => [|x l IH] [|n] //=. Qed.

  (** A field of the block ([rec_field], Values.v) is represented by the
      word of the L3 block. *)
  Lemma rec_field_repr h cps cs env ws a u :
    Forall2 repr_cp cps cs → Forall2 (repr_val h) env ws →
    rec_field (length cps) env a = Some u →
    ∃ w, (rec_funs cs ++ ws) !! a = Some w ∧ repr_val h u w.
  Proof.
    move=> Hcs Hws. have En : length cps = length cs := Forall2_length _ _ _ Hcs.
    rw /rec_field En. case: (Nat.ltb_spec a (3 * length cs - 1)) => Ha.
    - case: (Nat.eqb_spec (a mod 3) 1) => // Hm [<-].
      eexists; split.
      + have Hl : (a < length (rec_funs cs))%nat by rw length_rec_funs.
        rw lookup_app_l // rec_funs_lookup //.
      + have Hdiv : (a / 3 < length cs)%nat.
        { apply: Nat.Div0.div_lt_upper_bound. lia. }
        rw /rec_word Hm.
        have -> : ((Z.of_nat (length cs) - Z.of_nat (a / 3)) * 3 - 1)%Z =
                  Z.of_nat ((length cs - a / 3) * 3 - 1) by lia.
        constructor.
    - rw nth_error_lookup_repr => Hu.
      have [w Hw] := Forall2_lookup_l _ _ _ _ _ Hws Hu.
      exists w. have Hl : (length (rec_funs cs) ≤ a)%nat by rw length_rec_funs; lia.
      rw lookup_app_r // length_rec_funs. exact Hw.
  Qed.

  (** [Field(v, n)] of a value represented by a pointer to field [k] of a
      block is represented by field [k + n] of the block. *)
  Lemma field_repr_ptr h v b k bl n u :
    repr_val h v (ptr_word b k) → 0 ≤ k → h !! b = Some bl → field v n = Some u →
    ∃ w, blk_fields bl !! (Z.to_nat k + n)%nat = Some w ∧ repr_val h u w.
  Proof.
    move=> Hv Hk Hb. remember (ptr_word b k) as pw eqn:E.
    case: Hv E => [n'|t|t fs b' ws Hb' Hfs|cp info env b' c ws Hb' Hc Hfs|k'|cp b' c Hb' Hc|cp c Hc
                  |cps env i b' cs ws Hb' Hcs Hws Hi|cps b' cs Hb' Hcs] E;
      try by move: E; rw /ptr_word; case_bool_decide.
    all: rw /= in E |- *.
    - move: E; rw /ptr_word; case_bool_decide as Hk0 => // -[?]; subst.
      move: Hb; rw Hb' => -[<-] /=. rw nth_error_lookup_repr => Hu.
      have [w [Hw ?]] := Forall2_lookup_l _ _ _ _ _ Hfs Hu. exists w. by split.
    - move: E; rw /ptr_word; case_bool_decide as Hk0 => // -[?]; subst.
      move: Hb; rw Hb' => -[<-] /=. case: n => [|[|n]] //=.
      + move=> [<-]. eexists; split; first done. by constructor.
      + rw nth_error_lookup_repr => Hu.
        have [w [Hw ?]] := Forall2_lookup_l _ _ _ _ _ Hfs Hu. exists w. by split.
    - case: (ptr_word_inj _ _ _ _ (eq_sym E)) => ??; subst.
      move: Hb; rw Hb' => -[<-] /= Hu.
      have [w [Hw ?]] := rec_field_repr _ _ _ _ _ _ _ Hcs Hws Hu.
      exists w. split=> //. have E3 : (Z.to_nat (3 * Z.of_nat i) + n = 3 * i + n)%nat by lia. by rw E3.
  Qed.
End repr.

Arguments repr_val_weaken {_ _ _ _ _ _}.
Arguments repr_vals_weaken {_ _ _ _ _ _}.
Arguments repr_item_weaken {_ _ _ _ _ _}.
Arguments repr_stack_weaken {_ _ _ _ _ _}.
Arguments repr_state_weaken {_ _ _ _ _}.
