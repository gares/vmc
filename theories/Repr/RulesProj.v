(** * Automation for PROJ (c/src/vm_force.c: step_PROJ, rocq_proj_accu)

    Loaded by the proofs of vm_force.c (through RulesCoStep.v). It adds lemmas and tactics only
    (no redefinition of the shared tactics): the pure postcondition of
    [rocq_proj_accu] from the collections of [rocq_proj_default]
    ([proj_step], ModelSwitch.v), and the two cases of [step_PROJ] from
    [proj_pre] (ModelY.v) and the result of [rocq_is_accu]. *)
From refinedc.typing Require Import typing.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelSlice ModelExt ModelY ModelSwitch ModelFix Types Rules RulesFix RulesMsb.
Local Open Scope Z_scope.
Set Default Proof Using "Type".

(** The pure postcondition of [rocq_proj_accu]: [proj_step] with its
    premises in the shape of the facts the specifications give. *)
Lemma proj_final prog acc g g' pc stk e x h n bm fm bat t afs h1 h2 ba bc :
  0 ≤ pc → prog !! Z.to_nat pc = Some n → 0 ≤ n →
  h !! bm = Some (Block Closure_tag fm) → fm !! 2%nat = Some (WPtr bat) →
  h !! bat = Some (Block t afs) → t ≠ Atom_cofix_tag → t ≠ Atom_cofixevaluated_tag →
  g' = g →
  collect (WPtr bat :: e :: WPtr bm :: stk ++ ir_list g') h h1 → h1 !! ba = None →
  collect (WPtr ba :: e :: stk ++ ir_list g') (<[ba := Block Atom_proj_tag [WInt n; WPtr bm]]> h1) h2 →
  h2 !! bc = None →
  ∃ h0, rtc (gc_step_full g) (St pc stk (WPtr bm) e x h) (St pc stk (WPtr bm) e x h0) ∧
    handler_y prog acc g PROJ (St pc stk (WPtr bm) e x h0)
      (St (pc + 1) stk (WPtr bc) e x (<[bc := Block Closure_tag [WCode acc; WInt 2; WPtr ba]]> h2)).
Proof.
  move=> Hpc Hn Hn0 Hbm Hat Hbat Hnc Hnce Eg. subst g'.
  apply: (proj_step prog acc g pc stk (WPtr bm) e x h n bm fm (WPtr bat) t) => //.
  - by rw /operand bool_decide_true.
  - by rw /word_tag Hbat.
Qed.

(** [Is_accu] of the block of [accu]: its tag against [Closure_tag]. *)
Lemma is_accu_word_block h b tg fs :
  h !! b = Some (Block tg fs) → is_accu_word h (WPtr b) = Some (bool_decide (tg = Closure_tag)).
Proof. move=> Hb. by rw /is_accu_word Hb. Qed.

(** The postcondition of [rocq_proj_accu] (as [msb_final_tac]). *)
Ltac proj_final_tac :=
  msb_gdp_norm;
  match goal with |- context [gc_step_full ?g] => eapply (proj_final _ _ g g) end;
  first [eassumption | reflexivity].

(** [step_PROJ]: [proj_pre] by the case on [rocq_is_accu]. On an
    accumulator (Lithium has turned the tag into [Closure_tag]), the
    precondition of [rocq_proj_accu]; otherwise the tag is not
    [Closure_tag], the field read is in the block and the step is
    [handler_proj]. *)
Ltac vm_proj_side :=
  match goal with Hp : proj_pre _ _ _ _ |- _ => destruct Hp as [?HPn ?HPa] end;
  first
    [ match goal with HPa : Closure_tag = Closure_tag → _ |- _ =>
        destruct (HPa eq_refl) as (?bat & ?t & ?afs & ? & ? & ? & ? & ?);
        do 6 eexists; split_and!; first [eassumption | reflexivity | lia]
      end
    | match goal with
      | Hb : ?h !! ?b = Some (Block ?tg _), Hacc : _ <$> ?h !! ?b ≠ Some true,
        HPn : ?tg ≠ Closure_tag → _ |- _ =>
          rw Hb in Hacc;
          let Htg := fresh "Htg" in
          (have Htg : tg ≠ Closure_tag by
             (move=> E; apply Hacc; subst tg; simpl; first [reflexivity | rw bool_decide_true]));
          specialize (HPn Htg);
          first [ lia | (apply: handler_proj; eassumption) ]
      end ].
