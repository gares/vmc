(** * The dispatch loop of the verified interpreter (c/src/vm_slice.c,
    [rocq_interprete_slice]): its hypothesis on the L3 run, the
    preconditions of the slice handlers derived from [Model.handler], and the
    lemmas that extend a run by one handler step or a collection. *)
From refinedc.typing Require Import typing.
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelExt ModelSlice ModelClosure Types Rules.
Local Open Scope Z_scope.

(** The state seen by a handler: [pc] past the opcode. *)
Definition fetched (σ : state) : state :=
  St (σ.(st_pc) + 1) σ.(st_stack) σ.(st_accu) σ.(st_env) σ.(st_extra) σ.(st_heap).

(** The opcodes dispatched by the loop to a C handler; the others go to the
    [default] case, which is unreachable by [vm_safe]. *)
Definition loop_ops : list opcode :=
  [ACC0; ACC1; ACC2; ACC3; ACC4; ACC5; ACC6; ACC7; ACC; PUSH;
   PUSHACC1; PUSHACC2; PUSHACC3; PUSHACC4; PUSHACC5; PUSHACC6; PUSHACC7; PUSHACC;
   POP; ENVACC0; ENVACC1; ENVACC2; ENVACC3; ENVACC;
   PUSHENVACC0; PUSHENVACC1; PUSHENVACC2; PUSHENVACC3; PUSHENVACC;
   PUSH_RETADDR; APPLY; APPLY1; APPLY2; APPLY3; APPLY4; APPTERM1; APPTERM2; APPTERM3;
   RETURN; GRAB; CLOSURE; MAKEBLOCK; MAKEBLOCK1; MAKEBLOCK2; MAKEBLOCK3; MAKEBLOCK4;
   SWITCH; GETFIELD0; GETFIELD1; GETFIELD; CONST0; CONST1; CONST2; CONST3;
   PUSHCONST0; PUSHCONST1; PUSHCONST2; PUSHCONST3; PUSHCONSTINT; CONSTINT; ACCUMULATE].

(** Hypothesis of the loop on the run from [σ0] (to be discharged by the
    layers above, cf. [Refine/Sim.v]): every reachable state leaves three
    free stack words (stack capacity, PLAN.md decision 3) and is either final
    or makes a handler step of the loop, within the conditions [c_ok] of the
    C code. *)
Definition vm_safe_def (prog : list Z) (cap : nat) (σ0 : state) : Prop :=
  ∀ σ, rtc (vm_step prog) σ0 σ →
    (length σ.(st_stack) + 3 ≤ cap)%nat ∧
    (final prog σ σ.(st_accu) ∨
     ∃ op σ', op ∈ loop_ops ∧ operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
              handler_all prog op (fetched σ) σ' ∧ c_ok prog op (fetched σ)).
(* Sealed, so that the generic side-condition solvers do not explore it. *)
Definition vm_safe_aux : seal (@vm_safe_def). Proof. by eexists. Qed.
Definition vm_safe := vm_safe_aux.(unseal).
Lemma vm_safe_unseal : @vm_safe = @vm_safe_def.
Proof. exact: vm_safe_aux.(seal_eq). Qed.

(** The hypothesis of the loop as an assertion, so that the dispatch
    functions find the initial state and the bytecode by unification. *)
Section run.
  Context `{!typeG Σ}.
  Definition vm_run (prog : list Z) (cap : nat) (σ0 : state) : iProp Σ := ⌜vm_safe prog cap σ0⌝.

  (* A [fic_A] of its own, so that the search is not confused with the
     searches for other assertions (e.g. [heap_own]). *)
  Definition FindVmRun := {| fic_A := list Z * nat * state; fic_Prop '(p, c, s) := vm_run p c s; |}.
  Global Instance related_to_vm_run A (prog : A → list Z) cap s :
    RelatedTo (λ x : A, vm_run (prog x) (cap x) (s x)) := {| rt_fic := FindVmRun |}.
  Lemma find_in_context_vm_run T :
    find_in_context FindVmRun T :- pattern: prog cap s, vm_run prog cap s; return T (prog, cap, s).
  Proof. iDestruct 1 as (prog cap s) "[Hb HT]". iExists (prog, cap, s). iFrame. Qed.
  Definition find_in_context_vm_run_inst := [instance find_in_context_vm_run with FICSyntactic].
  Global Existing Instance find_in_context_vm_run_inst | 1.
  Lemma subsume_vm_run A M p1 c1 s1 (p2 : A → list Z) c2 s2 T :
    (∃ x, ⌜p1 = p2 x⌝ ∗ ⌜c1 = c2 x⌝ ∗ ⌜s1 = s2 x⌝ ∗ T x)
    ⊢ subsume (vm_run p1 c1 s1) M (λ x, vm_run (p2 x) (c2 x) (s2 x)) T.
  Proof. iIntros "(% & -> & -> & -> & ?) ? !>". iExists _. iFrame. Qed.
  Definition subsume_vm_run_inst := [instance subsume_vm_run].
  Global Existing Instance subsume_vm_run_inst.
End run.
Global Typeclasses Opaque vm_run.

(** [False], as the precondition of the [default] case: an empty inductive,
    so that the generic side-condition solvers leave it to [vm_loop_pre]. *)
Inductive vm_unreachable : Prop := .

(** The opcode numbers of [loop_ops]. *)
Definition loop_numbers : list Z := (λ o, Z.of_nat (opcode_number o)) <$> loop_ops.
Lemma loop_numbers_spec op : op ∈ loop_ops → Z.of_nat (opcode_number op) ∈ loop_numbers.
Proof. move=> H. rw /loop_numbers. exact: (list_elem_of_fmap_2 (λ o, Z.of_nat (opcode_number o))). Qed.
Lemma loop_numbers_eq :
  loop_numbers = ltac:(let l := eval vm_compute in loop_numbers in exact l).
Proof. by vm_compute. Qed.

Lemma opcode_number_inj o1 o2 : opcode_number o1 = opcode_number o2 → o1 = o2.
Proof.
  move=> H. have := opcode_of_number_number o1. rw H opcode_of_number_number. by case.
Qed.

Section loop.
  Context (prog : list Z) (cap : nat) (σ0 : state).

  Lemma safe_cap pc stk a e x h :
    vm_safe prog cap σ0 → rtc (vm_step prog) σ0 (St pc stk a e x h) → (length stk + 3 ≤ cap)%nat.
  Proof. rw vm_safe_unseal => Hs Hr. by case: (Hs _ Hr). Qed.

  (** A reachable state has an opcode at [pc]. *)
  Lemma safe_pc pc stk a e x h :
    vm_safe prog cap σ0 → rtc (vm_step prog) σ0 (St pc stk a e x h) →
    0 ≤ pc ∧ (Z.to_nat pc < length prog)%nat.
  Proof.
    rw vm_safe_unseal => Hs Hr. have [n Hn] : ∃ n, operand prog pc = Some n.
    { case: (Hs _ Hr) => _ [[/= Hf _] |[op' [σ' [_ [/= Ho _]]]]]; eauto. }
    case: (operand_inv _ _ _ Hn) => ? Hl. split; [done|]. exact: lookup_lt_Some Hl.
  Qed.

  (** The opcode at [pc] is [op]: the handler of [op] can run. *)
  Lemma safe_step pc stk a e x h op :
    vm_safe prog cap σ0 → rtc (vm_step prog) σ0 (St pc stk a e x h) →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) → op ≠ STOP →
    ∃ σ', handler_all prog op (St (pc + 1) stk a e x h) σ' ∧ c_ok prog op (St (pc + 1) stk a e x h).
  Proof.
    rw vm_safe_unseal => Hs Hr Hpc Hop Hne. have Hop' := operand_lookup prog _ _ Hpc Hop.
    case: (Hs _ Hr) => _ [[/= Hf _] |[op' [σ' [_ [/= Ho [Hh Hc]]]]]].
    - rw Hop' in Hf. case: Hf => /Nat2Z.inj Heq. exfalso. apply: Hne. exact: opcode_number_inj.
    - rw Hop' in Ho. case: Ho => /Nat2Z.inj Heq. rw (opcode_number_inj _ _ Heq). by exists σ'.
  Qed.

  (** The opcode at [pc] is not one of the loop: unreachable. *)
  Lemma safe_default pc stk a e x h n :
    vm_safe prog cap σ0 → rtc (vm_step prog) σ0 (St pc stk a e x h) →
    0 ≤ pc → prog !! Z.to_nat pc = Some n →
    n ≠ Z.of_nat (opcode_number STOP) →
    (∀ op, op ∈ loop_ops → n ≠ Z.of_nat (opcode_number op)) → False.
  Proof.
    rw vm_safe_unseal => Hs Hr Hpc Hn Hstop Hops. have Hn' := operand_lookup prog _ _ Hpc Hn.
    case: (Hs _ Hr) => _ [[/= Hf _] |[op' [σ' [Hin [/= Ho _]]]]].
    - rw Hn' in Hf. case: Hf => ?. by apply: Hstop.
    - rw Hn' in Ho. case: Ho => ?. by apply: (Hops op').
  Qed.

  (** Extending the run: collections, then a handler step. *)
  Definition with_pc (p : Z) (σ : state) : state :=
    St p σ.(st_stack) σ.(st_accu) σ.(st_env) σ.(st_extra) σ.(st_heap).

  Lemma gc_rtc_pc p σ1 σ2 : rtc gc_step σ1 σ2 → rtc (vm_step prog) (with_pc p σ1) (with_pc p σ2).
  Proof.
    elim=> [σ|σa σb σc [Hc Heq] _ IH]; [done|].
    apply: rtc_l; [|exact: IH]. right. split; [exact Hc|].
    rw Heq. by case: σa {Hc Heq IH}.
  Qed.

  Lemma reach_step pc stk a e x h h1 op σ' :
    rtc (vm_step prog) σ0 (St pc stk a e x h) →
    0 ≤ pc → prog !! Z.to_nat pc = Some (Z.of_nat (opcode_number op)) →
    rtc gc_step (St (pc + 1) stk a e x h) (St (pc + 1) stk a e x h1) →
    handler_all prog op (St (pc + 1) stk a e x h1) σ' →
    rtc (vm_step prog) σ0 σ'.
  Proof.
    move=> Hr Hpc Hop Hgc Hh. have Hop' := operand_lookup prog _ _ Hpc Hop.
    apply: rtc_trans; [exact: Hr|].
    apply: rtc_trans; [exact: (gc_rtc_pc pc _ _ Hgc)|].
    apply: rtc_once. left. by exists op.
  Qed.

  (** A collection after the step (the signal check of [check_stack]). *)
  Lemma reach_collect pc stk a e x h h2 :
    rtc (vm_step prog) σ0 (St pc stk a e x h) → collect (a :: e :: stk) h h2 →
    rtc (vm_step prog) σ0 (St pc stk a e x h2).
  Proof. move=> Hr Hc. apply: rtc_r; [exact: Hr|]. right. by split. Qed.
End loop.

(** ** Preconditions of the slice handlers (the [requires] of their C
    specifications) from the handler relation. *)
Ltac pre_inv0 :=
  match goal with
  | H : handler _ _ _ _ |- _ => inversion H; subst; clear H
  end;
  repeat match goal with
  | H : (_, _) ∈ _ |- _ => mem_inv H
  | H : operand _ _ = Some _ |- _ => apply operand_inv in H; destruct H
  | H : closure_code _ _ = Some _ |- _ =>
      apply closure_code_inv in H; destruct H as (? & ? & ? & ? & ?); subst
  end; simpl in *.

(** Use [c_ok]'s condition on the first operand. *)
Ltac use_cok Hc :=
  match goal with
  | H1 : 0 ≤ ?pc, H2 : ?prog !! Z.to_nat ?pc = Some ?t |- _ =>
      have := Hc t (operand_lookup prog pc t H1 H2)
  end.

Section pre_slice.
  Context (prog : list Z).
  Implicit Types (pc x : Z) (stk : list word) (a e : word) (h : gmap blk block).

  Lemma pre_ACC_n op n pc stk a e x h σ' :
    (op, n) ∈ [(ACC0, 0%nat); (ACC1, 1%nat); (ACC2, 2%nat); (ACC3, 3%nat);
               (ACC4, 4%nat); (ACC5, 5%nat); (ACC6, 6%nat); (ACC7, 7%nat)] →
    handler prog op (St pc stk a e x h) σ' → (n < length stk)%nat.
  Proof. move=> Hop Hh. mem_inv Hop; pre_inv0; by apply: lookup_lt_Some. Qed.

  Lemma pre_ACC pc stk a e x h σ' :
    handler prog ACC (St pc stk a e x h) σ' →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧ (Z.to_nat n < length stk)%nat.
  Proof. move=> Hh. pre_inv0. eexists; split_and!; try done. by apply: lookup_lt_Some. Qed.

  Lemma pre_MAKEBLOCK1 pc stk a e x h σ' :
    handler prog MAKEBLOCK1 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK1 (St pc stk a e x h) →
    ∃ tag, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256.
  Proof.
    move=> Hh Hc. pre_inv0. use_cok Hc => ?. eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_MAKEBLOCK2 pc stk a e x h σ' :
    handler prog MAKEBLOCK2 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK2 (St pc stk a e x h) →
    ∃ tag w1 stk', 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 stk]; [simpl in *; lia|].
    use_cok Hc => ?. do 3 eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_MAKEBLOCK3 pc stk a e x h σ' :
    handler prog MAKEBLOCK3 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK3 (St pc stk a e x h) →
    ∃ tag w1 w2 stk', 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256 ∧ stk = w1 :: w2 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 stk]]; [simpl in *; lia..|].
    use_cok Hc => ?. do 4 eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_MAKEBLOCK4 pc stk a e x h σ' :
    handler prog MAKEBLOCK4 (St pc stk a e x h) σ' → c_ok prog MAKEBLOCK4 (St pc stk a e x h) →
    ∃ tag w1 w2 w3 stk', 0 ≤ pc ∧ prog !! Z.to_nat pc = Some tag ∧ 0 ≤ tag < 256 ∧
      stk = w1 :: w2 :: w3 :: stk'.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 stk]]]; [simpl in *; lia..|].
    use_cok Hc => ?. do 5 eexists; split_and!; try done; lia.
  Qed.

  Lemma pre_APPLY pc stk a e x h σ' :
    handler prog APPLY (St pc stk a e x h) σ' → c_ok prog APPLY (St pc stk a e x h) →
    ∃ n b tg c fs, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 < n ∧
      a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs)).
  Proof.
    move=> Hh Hc. pre_inv0. use_cok Hc => ?. do 5 eexists; split_and!; try done.
  Qed.

  Lemma pre_APPLY1 pc stk a e x h σ' :
    handler prog APPLY1 (St pc stk a e x h) σ' → c_ok prog APPLY1 (St pc stk a e x h) →
    ∃ w1 stk' b tg c fs, stk = w1 :: stk' ∧ a = WPtr b ∧
      h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 stk]; [simpl in *; lia|].
    do 6 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY2 pc stk a e x h σ' :
    handler prog APPLY2 (St pc stk a e x h) σ' → c_ok prog APPLY2 (St pc stk a e x h) →
    ∃ w1 w2 stk' b tg c fs, stk = w1 :: w2 :: stk' ∧ a = WPtr b ∧
      h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 stk]]; [simpl in *; lia..|].
    do 7 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY3 pc stk a e x h σ' :
    handler prog APPLY3 (St pc stk a e x h) σ' → c_ok prog APPLY3 (St pc stk a e x h) →
    ∃ w1 w2 w3 stk' b tg c fs, stk = w1 :: w2 :: w3 :: stk' ∧ a = WPtr b ∧
      h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 stk]]]; [simpl in *; lia..|].
    do 8 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_APPLY4 pc stk a e x h σ' :
    handler prog APPLY4 (St pc stk a e x h) σ' → c_ok prog APPLY4 (St pc stk a e x h) →
    ∃ w1 w2 w3 w4 stk' b tg c fs, stk = w1 :: w2 :: w3 :: w4 :: stk' ∧ a = WPtr b ∧
      h !! b = Some (Block tg (WCode c :: fs)) ∧ 0 ≤ x ≤ tagged_max.
  Proof.
    move=> Hh Hc. pre_inv0. destruct stk as [|w1 [|w2 [|w3 [|w4 stk]]]]; [simpl in *; lia..|].
    do 9 eexists; split_and!; try done; apply Hc.
  Qed.

  Lemma pre_RETURN pc stk a e x h σ' :
    handler prog RETURN (St pc stk a e x h) σ' →
    ∃ n, 0 ≤ pc ∧ prog !! Z.to_nat pc = Some n ∧ 0 ≤ n ∧ (Z.to_nat n ≤ length stk)%nat ∧
      (0 < x → ∃ b tg c fs, a = WPtr b ∧ h !! b = Some (Block tg (WCode c :: fs))) ∧
      (x ≤ 0 → ∃ c e' x' rest, drop (Z.to_nat n) stk = WRet c :: e' :: WInt x' :: rest).
  Proof.
    move=> Hh. pre_inv0.
    - eexists; split_and!; try done; [move=> _; by do 4 eexists|lia].
    - match goal with H : drop _ _ = _ |- _ => have := f_equal length H end.
      rw length_drop /= => ?.
      eexists; split_and!; try done; [lia|lia|move=> _; by do 4 eexists].
  Qed.
End pre_slice.

(** ** Tactics for the side conditions of the loop ([rc::tactics]) *)

(** The opcode of the current case: the context has [prog !! pc = Some k]
    for the literal [k] of the [case] label. *)
Ltac vm_loop_op k :=
  let o := eval vm_compute in (opcode_of_number (Z.to_nat k)) in
  lazymatch o with Some ?op => constr:(op) end.

Ltac vm_prog_eq :=
  repeat match goal with
  | H : vl_prog ?L = vl_prog ?L0, H' : context [vl_prog ?L] |- _ =>
      lazymatch type of H' with vl_prog L = _ => fail | _ => rw H in H' end
  | H : vl_prog ?L = vl_prog ?L0 |- context [vl_prog ?L] => rw H
  end.

Ltac vm_pre_solve Hh Hc :=
  first [ split; [by eexists; exact Hh | exact Hc]
        | match goal with
          | |- _ => eapply pre_ACC_n; [vm_in | exact Hh]
          | |- _ => eapply pre_PUSHACC_n; [vm_in | exact Hh]
          | |- _ => eapply pre_ENVACC_n; [vm_in | exact Hh]
          | |- _ => eapply pre_GETFIELD_n; [vm_in | exact Hh]
          | |- _ => eapply pre_ENVACC; [by left | exact Hh | exact Hc]
          | |- _ => eapply pre_ENVACC; [by right | exact Hh | exact Hc]
          | |- _ => solve [ first [ eapply pre_ACC | eapply pre_RETURN | eapply pre_GETFIELD
                                  | eapply pre_POP | eapply pre_PUSHACC ]; exact Hh ]
          | |- _ => solve [ first [ eapply pre_MAKEBLOCK1 | eapply pre_MAKEBLOCK2 | eapply pre_MAKEBLOCK3
                                  | eapply pre_MAKEBLOCK4 | eapply pre_APPLY | eapply pre_APPLY1
                                  | eapply pre_APPLY2 | eapply pre_APPLY3 | eapply pre_APPLY4
                                  | eapply pre_CONSTINT | eapply pre_PUSHCONSTINT | eapply pre_PUSHACC
                                  | eapply pre_PUSH_RETADDR | eapply pre_APPTERM1 | eapply pre_APPTERM2
                                  | eapply pre_APPTERM3 | eapply pre_GRAB | eapply pre_CLOSURE
                                  | eapply pre_SWITCH ]; [exact Hh | exact Hc] ]
          | |- _ => solve [ eapply pre_ACCUMULATE; exact Hh ]
          end ].

(** A handler relation for another opcode. *)
Ltac vm_absurd Hh :=
  solve [inversion Hh; subst;
         repeat match goal with H : (_, _) ∈ _ |- _ => mem_inv H end].

(** Preconditions of the handler called in a case: from [vm_safe]. The
    kind of side condition is read off its shape. *)
Ltac vm_loop_pre :=
  vm_prog_eq;
  match goal with
  | Hs : vm_safe ?prog ?cap ?σ0, Hr : rtc (vm_step ?prog) ?σ0 (St ?pc ?stk ?a ?e ?x ?h) |- ?G =>
    lazymatch G with
    | (_ ≤ stack_free _ _)%nat =>
        (* capacity *)
        have := safe_cap _ _ _ _ _ _ _ _ _ Hs Hr; rw /stack_free; lia
    | vm_unreachable =>
        (* the default case *)
        exfalso;
        match goal with
        | Hl : prog !! Z.to_nat pc = Some ?y |- _ =>
            let Hpc := fresh "Hpc" in
            destruct (safe_pc _ _ _ _ _ _ _ _ _ Hs Hr) as [Hpc _];
            apply: (safe_default _ _ _ _ _ _ _ _ _ _ Hs Hr Hpc Hl);
            [ simpl; lia
            | let op := fresh "op" in let Hop := fresh "Hop" in let Heq := fresh "Heq" in
              intros op Hop Heq; apply loop_numbers_spec in Hop; rw -Heq loop_numbers_eq in Hop;
              rw ?elem_of_cons elem_of_nil in Hop;
              repeat (destruct Hop as [Hop|Hop]; [subst; lia|]); done ]
        end
    | _ =>
        first
          [ (* capacity, after unfolding *)
            have := safe_cap _ _ _ _ _ _ _ _ _ Hs Hr; rw ?/stack_free; lia
          | (* pc in the bytecode *)
            have [? ?] := safe_pc _ _ _ _ _ _ _ _ _ Hs Hr; lia
          | (* the precondition of the handler *)
            match goal with
            | Hl : prog !! Z.to_nat pc = Some ?k |- _ =>
                let op := vm_loop_op k in
                let Hh := fresh "Hh" in let Hc := fresh "Hc" in let Hpc := fresh "Hpc" in
                destruct (safe_pc _ _ _ _ _ _ _ _ _ Hs Hr) as [Hpc _];
                destruct (safe_step _ _ _ _ _ _ _ _ _ op Hs Hr Hpc Hl ltac:(discriminate)) as [? [Hh Hc]];
                unfold handler_all in Hh; destruct Hh as [Hh|Hh];
                first [vm_absurd Hh | vm_pre_solve Hh Hc]
            end ]
    end
  end.

(** [0 ≤ pc] for the current state. *)
Ltac vm_pc_nonneg :=
  match goal with
  | Hs : vm_safe _ _ _, Hr : rtc _ _ _ |- _ => have [? _] := safe_pc _ _ _ _ _ _ _ _ _ Hs Hr; lia
  end.

(** The loop invariant after a case. *)
Ltac vm_reach_step :=
  match goal with
  | H : handler _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | left; exact H ]
  | H : handler_x _ ?op _ _ |- _ =>
      eapply (reach_step _ _ _ _ _ _ _ _ _ op);
        [eassumption | vm_pc_nonneg | eassumption
        | first [eassumption | (apply: rtc_once; eassumption) | apply: rtc_refl]
        | right; exact H ]
  end.
Ltac vm_loop_post :=
  vm_prog_eq;
  first [ congruence
        | (* STOP: the state before the fetch is final *)
          match goal with
          | |- final _ _ _ => split; [apply: operand_lookup; [vm_pc_nonneg|eassumption] | done]
          end
        | simpl in *;
          first [ done | lia
                | eapply reach_collect; [vm_reach_step | eassumption]
                | vm_reach_step ] ].

(** ** Tactics for the manual proof of the loop (c/src/proofs/vm_slice/loop_proof.v) *)

(** Run Lithium up to the [switch], then split it into one goal per case
    (each goal starts with the trace of its case). *)
Ltac vm_to_cases :=
  repeat (lazymatch goal with |- context [TraceSwitchIntCase] => fail | _ => liRStep end);
  repeat (lazymatch goal with
          | |- environments.envs_entails _ (li_modal _ (li_trace (TraceSwitchIntCase _) _)) => fail
          | |- environments.envs_entails _ (li_modal _ (li_trace TraceSwitchIntDefault _)) => fail
          | _ => liRStep
          end).

(** One case: Lithium, then its side conditions, in one sentence. *)
Ltac vm_case :=
  unshelve (repeat liRStep; liShow);
  [ print_typesystem_goal "rocq_interprete_slice" "#1" | .. ];
  try (unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal;
       try solve_goal; unsolved_sidecond_hook);
  try (by vm_loop_pre); try (by vm_loop_post); try done; try apply: inhabitant;
  print_sidecondition_goal "rocq_interprete_slice".

(** The precondition of the [default] case is solved before the generic
    solvers (which are slow on it) see it. *)
Ltac sidecond_hook ::=
  try (lazymatch goal with |- vm_unreachable => solve [vm_loop_pre] end).
