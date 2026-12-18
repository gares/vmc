(** * Forward simulation of L2 by L3: the further handlers, collections and
      whole runs

    - [handler_x_refine]: every handler of [handler_x] (Model.v: PUSHACC*,
      PUSHACCMANY, POP, ENVACC*, PUSHENVACC*, PUSH_RETADDR, APPTERM*,
      RESTART, PUSHFIELDS, GETFIELD*, CONST*, PUSHCONST*, CONSTINT,
      PUSHCONSTINT) is matched by the L2 step, as [handler_refine] (Sim.v)
      does for the slice.
    - [step_all_refine]: the same for [step_all] (slice and further
      handlers).
    - [gc_step_refine]: a collection ([gc_step]) is a stuttering step: the
      L3 state after it represents the same L2 state. This is
      [repr_state_restrict] of Repr/GC.v, the logical half of the GC glue.
    - [vm_star_refine], [vm_run_refine]: runs of [vm_step] (handlers and
      collections) are matched by L2 runs, under the hypotheses of Sim.v
      ([prog_acc], [prog_int32], L2 safety). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
From VMC.Repr Require GC.
From VMC.Refine Require Import Repr Sim.
Local Open Scope Z_scope.

Lemma slice_inv sp k n l :
  M.slice sp k n = Some l → l = take n (drop k sp) ∧ length l = n.
Proof. rw /M.slice. case: Nat.eqb_spec => // ? [<-]. by split. Qed.

Lemma nth_val_app_r l1 l2 n : M.nth_val (l1 ++ l2) (length l1 + n) = M.nth_val l2 n.
Proof.
  rw /M.nth_val !nth_error_lookup lookup_app_r; last lia.
  by have -> : (length l1 + n - length l1 = n)%nat by lia.
Qed.

Lemma Forall2_drop_le {A B} {P : A → B → Prop} {l k m n} :
  Forall2 P l (drop m k) → (m ≤ n)%nat → Forall2 P (drop (n - m) l) (drop n k).
Proof.
  move=> H Hle. rw {2}(_ : n = m + (n - m))%nat; last lia.
  rw -drop_drop. exact: Forall2_drop.
Qed.

Section sim_ext.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation repr_cp := (repr_cp acc_pc).
  Local Abbreviation nth_val_repr := (nth_val_repr acc_pc fw).
  Local Abbreviation repr_stack_app := (repr_stack_app acc_pc fw).
  Local Abbreviation code_val_repr := (code_val_repr acc_pc fw).
  Local Abbreviation pc_ok := (pc_ok prog).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Local Abbreviation repr_ext := (repr_ext acc_pc fw).

  (** [Field(v, n)] of a value represented by a pointer is represented by
      field [n] of the block. *)
  Lemma field_repr {m} h v b bl n u :
    repr_val m h v (WPtr b) → h !! b = Some bl → field v n = Some u →
    ∃ w, blk_fields bl !! n = Some w ∧ repr_val m h u w.
  Proof.
    move=> Hv Hb Hu. have Hv' : repr_val m h v (ptr_word b 0) by rw /ptr_word bool_decide_true.
    exact: (field_repr_ptr _ _ _ _ _ _ _ _ _ _ Hv' ltac:(lia) Hb Hu).
  Qed.

  Lemma field_repr' {m} h v b bl n u w :
    repr_val m h v (WPtr b) → h !! b = Some bl → blk_fields bl !! n = Some w →
    field v n = Some u → repr_val m h u w.
  Proof.
    move=> Hv Hb Hw Hu. case: (field_repr _ _ _ _ _ _ Hv Hb Hu) => w' [Hw' ?]. congruence.
  Qed.

  Lemma fields_from_repr {m} h v b bl k n vs :
    repr_val m h v (WPtr b) → h !! b = Some bl → M.fields_from v k n = Some vs →
    Forall2 (repr_val m h) vs (take n (drop k (blk_fields bl))).
  Proof.
    move=> Hv Hb. elim: n k vs => [|n IH] k vs /=; first by case=> <-.
    case Ef: field => [u|] //. case Er: M.fields_from => [us|] // [<-].
    case: (field_repr _ _ _ _ _ _ Hv Hb Ef) => w [Hw Huw].
    rw (drop_S _ _ _ Hw) /=. constructor; [done|exact: IH Er].
  Qed.

  (** The loop of PUSHACCMANY in L2 and L3. *)
  Lemma pushaccmany_fill_repr {m} h f k sp stk sp' :
    Forall2 (repr_item m h) sp stk → M.pushaccmany_fill f k sp = Some sp' →
    Forall2 (repr_item m h) sp' (pushaccmany_fill f k stk).
  Proof.
    move=> Hs. elim: k sp' => [|k IH] sp' /=; first by case=> <-.
    case E: M.pushaccmany_fill => [sp1|] //=. case Ei: nth_error => [it|] // [<-].
    have H1 := IH _ E. move: Ei; rw nth_error_lookup => Ei.
    have [w Hw] : is_Some (pushaccmany_fill f k stk !! f).
    { apply: lookup_lt_is_Some_2. rw -(Forall2_length _ _ _ H1). exact: lookup_lt_Some Ei. }
    rw (list_lookup_total_correct _ _ _ Hw). constructor; last done.
    exact: Forall2_lookup_lr H1 Ei Hw.
  Qed.

  Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw opcode_of_word_number; cbn beta iota zeta; rw ?Z.sub_add.

  Ltac split_mem H :=
    move/list_elem_of_In: H => /= H;
    repeat (destruct H as [H|H]; [injection H as <- <-|]); try contradiction.

  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count
          M.code_val M.block_index field sfield M.fields_from M.pushaccmany_fill Nat.leb Nat.ltb
          Z.leb Z.ltb Z.shiftr Z.land Z.modulo Z.pow].

  Theorem handler_x_refine {m} op σ0 σ' : handler_x prog op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) →
    repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra →
    store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s', o = M.Continue s' ∧ repr_state m σ' s' ∧ st_heap σ' = st_heap σ0.
  Proof.
(* TODO cofix L3: one case per handler as in the old proof; the heap is unchanged, and so is the location map; PROJ and GETFIELD read immutable blocks ([field_repr]; a cell has no [field]) (old proof below) *)
Admitted.
(* OLD PROOF:
    case=> {op σ0 σ'}
      [op n pc stk accu3 env3 x h w Hmem Hw
      |pc stk accu3 env3 x h n w Hn Hn0 Hw
      |pc stk accu3 env3 x h first size w Hfirst Hsize Hf0 Hsz Hlen Hw
      |pc stk accu3 env3 x h n Hn Hn0 Hlen
      |op n pc stk accu3 env3 x h be bl w Hmem -> Hbe Hw
      |pc stk accu3 env3 x h n be bl w Hn Hn0 -> Hbe Hw
      |op n pc stk accu3 env3 x h be bl w Hmem -> Hbe Hw
      |pc stk accu3 env3 x h n be bl w Hn Hn0 -> Hbe Hw
      |pc stk accu3 env3 x h ofs Hofs
      |pc stk accu3 env3 x h nargs slot c Hnargs Hslot Hns Hlen Hc
      |op k pc stk accu3 env3 x h slot c Hmem Hslot Hks Hc
      |pc stk accu3 env3 x h be tag f0 f1 e args -> Hbe
      |pc stk accu3 env3 x h n b bl Hn Hn0 -> Hb Hlen
      |op n pc stk accu3 env3 x h b bl w Hmem -> Hb Hw
      |pc stk accu3 env3 x h n b bl w Hn Hn0 -> Hb Hw
      |op n pc stk accu3 env3 x h Hmem
      |op n pc stk accu3 env3 x h Hmem
      |pc stk accu3 env3 x h n Hn
      |pc stk accu3 env3 x h n Hn]
      pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hstep; subst x.
    (* PUSHACC1..PUSHACC7 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (accu3 :: stk) by constructor.
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
        (case Ev: M.nth_val => [v|] // [<-]; eexists; split; first done;
         split => //=; exact: nth_val_repr Hst' Hw Ev).
    (* PUSHACC *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (accu3 :: stk) by constructor.
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Ev: M.nth_val => [v|] // [<-]; eexists; split; first done.
      split => //=. exact: nth_val_repr Hst' Hw Ev.
    (* PUSHACCMANY *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf.
      rw (fetch_count_of _ _ _ Hfirst); last lia.
      rw (fetch_count_of _ _ _ Hsize); last lia.
      simpl_exec.
      have -> : (1 <=? Z.to_nat size)%nat = true by apply Nat.leb_le; lia.
      simpl_exec.
      case Ef: M.pushaccmany_fill => [sp'|] //. case Ev: M.nth_val => [v|] // [<-].
      have Hst' : Forall2 (repr_item m h) (SVal accu :: sp) (accu3 :: stk) by constructor.
      have {}Hst' := pushaccmany_fill_repr _ _ _ _ _ _ Hst' Ef.
      eexists; split; first done.
      rw /pushaccmany_stk in Hw *. split => //=. exact: nth_val_repr Hst' Hw Ev.
    (* POP *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Ed: M.drop => [sp1|] // [<-]. case: (drop_inv _ _ _ Ed) => -> _.
      eexists; split; first done. split => //=. exact: Forall2_drop.
    (* ENVACC0..ENVACC3 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
        (case Ev: field => [v|] // [<-]; eexists; split; first done;
         split => //=; exact: field_repr' He Hbe Hw Ev).
    (* ENVACC *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      rw Z2Nat.inj_add // in Hw.
      case Ev: field => [v|] // [<-]; eexists; split; first done.
      split => //=. exact: field_repr' He Hbe Hw Ev.
    (* PUSHENVACC0..PUSHENVACC3 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
        (case Ev: field => [v|] // [<-]; eexists; split; first done;
         split => //=; [by constructor|exact: field_repr' He Hbe Hw Ev]).
    (* PUSHENVACC *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      rw Z2Nat.inj_add // in Hw.
      case Ev: field => [v|] // [<-]; eexists; split; first done.
      split => //=; [by constructor|exact: field_repr' He Hbe Hw Ev].
    (* PUSH_RETADDR *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw fetch_operand Hofs; simpl_exec => -[<-].
      eexists; split; first done. split => //=.
      constructor; first by simpl.
      constructor; first done.
      constructor; [by constructor|done].
    (* APPTERM *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf.
      rw (fetch_count_of _ _ _ Hnargs); last lia.
      rw (fetch_count_of _ _ _ Hslot); last lia.
      simpl_exec.
      case En: (Z.to_nat nargs) => [|n] //.
      have -> : (S n <=? Z.to_nat slot)%nat = true by apply Nat.leb_le; lia.
      simpl_exec.
      case Ep: M.pop_vals => [[args sp1]|] //.
      case Ed: M.drop => [sp2|] //. case Ec: M.code_val => [cp|] // [<-].
      case: (pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
      case: (drop_inv _ _ _ Ed) => ? _; subst sp2.
      case: (repr_stack_app _ _ _ _ Hst); rw Hl => Hargs Hsp1.
      eexists; split; first done; split => //=.
      + exact: code_val_repr Hc Ha Ec.
      + apply: Forall2_app; first exact/repr_stack_vals.
        apply: (Forall2_drop_le (n:=Z.to_nat slot) Hsp1). lia.
      + lia.
    (* APPTERM1..APPTERM3 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      have Hk : (1 ≤ k)%nat.
      { move/list_elem_of_In: (Hmem) => /= H.
        repeat (destruct H as [H|H]; [injection H as _ <-; lia|]); contradiction. }
      have Hs0 : 0 ≤ slot by lia.
      split_mem Hmem; move: Hstep; dec Hf; rw (fetch_count_of _ _ _ Hslot Hs0); simpl_exec;
      (rw (_ : (_ <=? Z.to_nat slot)%nat = true); last by apply Nat.leb_le; lia);
      simpl_exec;
      (case Ep: M.pop_vals => [[args sp1]|] //;
       case Ed: M.drop => [sp2|] //; case Ec: M.code_val => [cp|] // [<-];
       case: (pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp;
       case: (drop_inv _ _ _ Ed) => ? _; subst sp2;
       case: (repr_stack_app _ _ _ _ Hst); rw Hl => Hargs Hsp1;
       eexists; split; first done; split => //=;
       [ exact: code_val_repr Hc Ha Ec
       | apply: Forall2_app; first exact/repr_stack_vals;
         apply: (Forall2_drop_le (n:=Z.to_nat slot) Hsp1); lia
       | lia ]).
    (* RESTART *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf; simpl_exec.
      inversion He as [| |? ? ? ? ? ?|cp info env' b' c' ws Hb' Hc' Hfs| |? ? ? ? ?|? ? ?
                      |? ? ? ? ? ? ? ? ? ?|? ? ? ? ?|];
        subst => //=.
      move: Hbe; rw Hb' => -[? ? ? ?]; subst.
      inversion Hfs as [|e2 e3 args2 args3 He2 Hargs]; subst.
      case=> <-. eexists; split; first done; split => //=.
      + apply: Forall2_app; first exact/repr_stack_vals. done.
      + rw (Forall2_length _ _ _ Hargs). lia.
    (* PUSHFIELDS *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Ev: M.fields_from => [vs|] // [<-]. eexists; split; first done.
      split => //=. apply: Forall2_app; last done.
      apply/repr_stack_vals. have := fields_from_repr _ _ _ _ _ _ _ Ha Hb Ev. by rw drop_0.
    (* GETFIELD0, GETFIELD1 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
        (rw (repr_sfield _ _ _ _ _ _ _ Ha); case Ev: field => [v|] // [<-]; eexists; split; first done;
         split => //=; exact: field_repr' Ha Hb Hw Ev).
    (* GETFIELD *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      rw (repr_sfield _ _ _ _ _ _ _ Ha).
      case Ev: field => [v|] // [<-]; eexists; split; first done.
      split => //=. exact: field_repr' Ha Hb Hw Ev.
    (* CONST0..CONST3 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec => -[<-];
        (eexists; split; first done; split => //=; constructor).
    (* PUSHCONST0..PUSHCONST3 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec => -[<-];
        (eexists; split; first done; split => //=; by constructor).
    (* CONSTINT *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw fetch_operand Hn; simpl_exec => -[<-].
      eexists; split; first done. split => //=. constructor.
    (* PUSHCONSTINT *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw fetch_operand Hn; simpl_exec => -[<-].
      eexists; split; first done. split => //=; by constructor.
  Qed.
*)

  (** ** One step, slice and further handlers *)

  Theorem step_all_refine {m} σ σ' s o :
    repr_state m σ s → step_all prog σ σ' → M.step prog gd s = Some o → accu_at prog s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧
             repr_ext m (st_heap σ) m' (st_heap σ').
  Proof.
    case: s => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] [op [Hop [Hh|Hh]]].
    - move=> Hstep Hat.
      apply: (handler_refine prog gd acc_pc fw prog_acc prog_int32 _ _ _ Hh _ _ _ _ _ _ _
                (pc_ok_repr prog acc_pc prog_acc _ _ _ Hpc Hop) Hst Ha He Hx Hs Hstep).
      move=> Eop. subst op.
      have [p Hd] := pc_ok_accumulate _ _ _ (pc_ok_repr _ _ prog_acc _ _ _ Hpc Hop).
      exact: (Hat p Hd).
    - move=> Hstep _.
      case: (handler_x_refine _ _ _ Hh _ _ _ _ _ _ _ (pc_ok_repr _ _ prog_acc _ _ _ Hpc Hop)
               Hst Ha He Hx Hs Hstep) => s' [? [Hr' Eh]].
      exists s', m. split=> //. split=> //. rw Eh. exact: repr_ext_refl.
  Qed.

  Corollary step_all_refine_rel {m} σ σ' s :
    repr_state m σ s → step_all prog σ σ' → (∃ o, M.step_rel prog gd s o) → accu_at prog s →
    ∃ s' m', M.step_rel prog gd s (M.Continue s') ∧ repr_state m' σ' s' ∧
             repr_ext m (st_heap σ) m' (st_heap σ').
  Proof.
    move=> Hr Hs [o /M.step_sound Ho] Hat.
    case: (step_all_refine _ _ _ _ Hr Hs Ho Hat) => s' [m' [? [Hr' He]]]; subst.
    exists s', m'. split=> //. exact: M.step_complete.
  Qed.

  (** ** Collections *)

  (** A collection keeps the representation: the roots of [gc_step] are
      those of Repr/GC.v with no other rooted word. The location map
      loses the cells whose block is collected. *)
  Theorem gc_step_refine {m} σ σ' s :
    repr_state m σ s → gc_step σ σ' → ∃ m', m' ⊆ m ∧ repr_state m' σ' s.
  Proof.
    move=> Hr [[R [Hroots [Hcl Eh]]] Eσ]. exists (GC.restrict_locs R m).
    split; first exact: GC.restrict_locs_subseteq.
    have Hr' : repr_state (GC.restrict_locs R m) (GC.restrict R σ) s.
    { apply: (GC.repr_state_restrict acc_pc fw m σ s [] R Hcl _ Hr) => w b.
      rw /GC.roots app_nil_r. exact: Hroots. }
    by rw Eσ Eh.
  Qed.

  (** ** Runs of the interpreter (handlers and collections) *)

  Theorem vm_star_refine {m} σ σ' s :
    repr_state m σ s → rtc (vm_step prog) σ σ' → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ repr_state m' σ' s'.
  Proof.
    move=> Hr Hrtc. elim: Hrtc m s Hr => {σ σ'} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hsafe Hacc.
    - exists s, m. split=> //. exact: M.star_refl.
    - case: (step_all_refine_rel _ _ _ Hr H12 (Hsafe s (M.star_refl _ _ _))
               (Hacc s (M.star_refl _ _ _))) => s2 [m2 [Hs2 [Hr2 _]]].
      case: (IH m2 s2 Hr2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
        => s3 [m3 [Hs3 Hr3]].
      exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
    - case: (gc_step_refine _ _ _ Hr H12) => m2 [_ Hr2]. exact: IH Hr2 Hsafe Hacc.
  Qed.

  Theorem vm_run_refine {m} σ σ' s r :
    repr_state m σ s → rtc (vm_step prog) σ σ' → final prog σ' r → safe prog gd s →
    accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state m' σ' s' ∧ repr_val m' (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hrtc Hfin Hsafe Hacc.
    case: (vm_star_refine _ _ _ Hr Hrtc Hsafe Hacc) => s' [m' [Hs' Hr']].
    case: (final_refine prog gd acc_pc fw prog_acc _ _ _ Hr' Hfin) => Hh Hv. by exists s', m'.
  Qed.
End sim_ext.
