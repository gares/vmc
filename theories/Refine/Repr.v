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
      described); a bytecode wrapper [Vcode cp] is, as built by
      MAKESWITCHBLOCK ([Rocq_alloc_small(accu, 1, Abstract_tag);
      Code_val(accu) = typlbl]), a pointer to a block
      [Abstract_tag | WCode c] with [c] representing [cp]; a return address
      [Vretaddr cp] copied from the stack into a block is the stack word
      itself, [WRet c].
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
  | RForeign k : repr_val h (Vforeign k) (fw k)
  | RCode cp b c :
      h !! b = Some (Block abstract_tag [WCode c]) → repr_cp cp c →
      repr_val h (Vcode cp) (WPtr b)
  | RRetaddr cp c : repr_cp cp c → repr_val h (Vretaddr cp) (WRet c).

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
    Hypothesis HForeign : ∀ k, P (Vforeign k) (fw k).
    Hypothesis HCode : ∀ cp b c,
      h !! b = Some (Block abstract_tag [WCode c]) → repr_cp cp c → P (Vcode cp) (WPtr b).
    Hypothesis HRetaddr : ∀ cp c, repr_cp cp c → P (Vretaddr cp) (WRet c).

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
      | RForeign _ k => HForeign k
      | RCode _ cp b c Hb Hc => HCode cp b c Hb Hc
      | RRetaddr _ cp c Hc => HRetaddr cp c Hc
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
    - by constructor.
    - move=> cp b c Hb Hc. apply: RCode; [exact: lookup_weaken Hb Hsub|done].
    - by constructor.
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
End repr.

Arguments repr_val_weaken {_ _ _ _ _ _}.
Arguments repr_vals_weaken {_ _ _ _ _ _}.
Arguments repr_item_weaken {_ _ _ _ _ _}.
Arguments repr_stack_weaken {_ _ _ _ _ _}.
Arguments repr_state_weaken {_ _ _ _ _}.
