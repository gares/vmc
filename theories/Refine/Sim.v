(** * Forward simulation of the abstract machine (L2) by the memory-level
      model (L3), first handlers

    Every handler step of Model.v ([step prog]) from a state representing an
    L2 state [s] is matched by the (deterministic) L2 step from [s], provided
    that L2 is not stuck in [s], and the two results are again related.
    L2 is more partial than L3 on purpose: the C code (and L3) does not check
    e.g. that a SWITCH index is in range, that a MAKEBLOCK tag is at most
    [max_block_tag], or that ACC reads a value rather than a return address;
    L2 gets stuck in these cases, which compiled code never reaches. The L2
    safety hypothesis is the place where this is assumed; the L1–L2
    simulation is expected to provide it.

    Hypotheses on the bytecode [prog] (the same list of words at both levels):
    - [prog_acc]: position [acc_pc] holds ACCUMULATE; it stands for the static
      [accumulate] code of rocq_fix_code.c, which L3 does not distinguish from
      compiled code (see [repr_cp]);
    - [prog_int32]: every word is a 32-bit signed integer (as stated by the
      [int i32] array of Repr/Types.v), so that SWITCH reads the same sizes
      at both levels.

    Cofixpoint accumulators: the representation is indexed by a location
    map (Refine/Repr.v), which a step may extend (ACCUMULATE allocating a
    cell of the store); the lemmas take the store invariant
    [store_inv] and give the map after the step, with [repr_ext]: the
    values represented before the step still are. ACCUMULATE needs one
    condition on the L2 state, [accu_env_ok].

    STOP is matched by [final] ([final_refine]). The further handlers of
    Model.v ([handler_x]), [step_all], collections ([gc_step]) and runs of
    [vm_step] are in Refine/SimExt.v. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine.
From VMC.Repr Require Import Model.
From VMC.Refine Require Import Repr.
Local Open Scope Z_scope.

(** ** Facts about the L2 helper functions *)

Lemma nth_error_lookup {A} (l : list A) n : nth_error l n = l !! n.
Proof. by elim: l n => [|x l IH] [|n] //=. Qed.

Lemma fetch_operand c i : M.fetch c i = operand c i.
Proof.
  rw /M.fetch /operand nth_error_lookup.
  case: (Z.ltb_spec i 0) => Hi.
  - by rw bool_decide_false //; lia.
  - by rw bool_decide_true.
Qed.

Lemma opcode_of_word_number op :
  M.opcode_of_word (Z.of_nat (opcode_number op)) = Some op.
Proof.
  rw /M.opcode_of_word. have -> : (Z.of_nat (opcode_number op) <? 0) = false.
  { apply Z.ltb_ge. lia. }
  by rw Nat2Z.id opcode_of_number_number.
Qed.

Lemma opcode_number_inj op1 op2 : opcode_number op1 = opcode_number op2 → op1 = op2.
Proof.
  move=> E. have := opcode_of_number_number op1. rw E opcode_of_number_number. by case.
Qed.

Lemma fetch_count_of c p w :
  operand c p = Some w → 0 ≤ w → M.fetch_count c p = Some (Z.to_nat w).
Proof.
  move=> Hw Hpos. rw /M.fetch_count fetch_operand Hw /=.
  by have -> : (w <? 0) = false by apply Z.ltb_ge.
Qed.

Lemma pop_vals_inv n sp vs sp' :
  M.pop_vals n sp = Some (vs, sp') → sp = map SVal vs ++ sp' ∧ length vs = n.
Proof.
  elim: n sp vs => [|n IH] sp vs; first by case=> <- <-.
  case: sp => [|[v|cp] sp] //.
  change (M.pop_vals (S n) (SVal v :: sp)) with
    (match M.pop_vals n sp with Some (vs, sp) => Some (v :: vs, sp) | None => None end).
  case E: M.pop_vals => [[vs1 sp1]|] // [<- ?]; subst.
  by case: (IH _ _ E) => -> <-.
Qed.

Lemma pop_vals_app vs sp : M.pop_vals (length vs) (map SVal vs ++ sp) = Some (vs, sp).
Proof.
  elim: vs => [|v vs IH] //=.
  change (M.pop_vals (S (length vs)) (SVal v :: map SVal vs ++ sp)) with
    (match M.pop_vals (length vs) (map SVal vs ++ sp) with
     | Some (vs, sp) => Some (v :: vs, sp) | None => None end).
  by rw IH.
Qed.

Lemma pop_frame_inv sp ra e x sp' :
  M.pop_frame sp = Some (ra, e, x, sp') →
  sp = SRetAddr ra :: SVal e :: SVal (Vint (Z.of_nat x)) :: sp'.
Proof.
  rw /M.pop_frame. repeat case_match => //; subst.
  match goal with H : (_ <? 0) = false |- _ => move/Z.ltb_ge: H => ? end.
  case=> <- <- <- <-. by rw Z2Nat.id.
Qed.

Lemma drop_inv n sp sp' : M.drop n sp = Some sp' → sp' = drop n sp ∧ (n ≤ length sp)%nat.
Proof.
  rw /M.drop. case: (Nat.leb_spec n (length sp)) => // ? [<-]. done.
Qed.

(** ACCUMULATE is applied to a cofixpoint accumulator (a cell of the
    store) or to an immutable accumulator whose atom is not a cofixpoint
    atom: an immutable closure whose first field is a cofixpoint atom
    would become a cell ([Values.alloc_accu]) whatever its code pointer
    and info word, which a cell does not record (they are [accumulate]
    and 2, and so they must be in the L3 block: [alloc_accu_repr]). In
    the runs of compiled code a cofixpoint atom is only found in a cell
    (Compile/Sim.v: a cofixpoint applied to arguments is a new cell). *)
Definition accu_env_ok (env : value) : Prop :=
  ∀ cp info fs, env = Vclos cp info fs → ∃ a args, fs = a :: args ∧ is_cofix_atom a = false.

Section sim.
  Context (prog : list Z) (gd : list value) (acc_pc : Z) (fw : nat → word).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation repr_cp := (repr_cp acc_pc).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Local Abbreviation repr_ext := (repr_ext acc_pc fw).

  Lemma operand_int32 i w : operand prog i = Some w → - 2 ^ 31 ≤ w < 2 ^ 31.
  Proof.
    rw /operand. case: bool_decide => // Hw. exact: Forall_lookup_1 prog_int32 Hw.
  Qed.

  (** Splitting a represented stack after [n] values. *)
  Lemma repr_stack_app {m} h vs sp stk :
    Forall2 (repr_item m h) (map SVal vs ++ sp) stk →
    Forall2 (repr_val m h) vs (take (length vs) stk) ∧
    Forall2 (repr_item m h) sp (drop (length vs) stk).
  Proof.
    case/Forall2_app_inv_l => k1 [k2 [H1 [H2 ->]]].
    have Hl : length vs = length k1.
    { rw -(length_map SVal vs). exact: Forall2_length H1. }
    rw Hl take_app_length drop_app_length. split=> //. by apply/repr_stack_vals.
  Qed.

  Lemma repr_frame {m} h ra e x sp c e3 x3 rest :
    Forall2 (repr_item m h) (SRetAddr ra :: SVal e :: SVal (Vint x) :: sp)
      (WRet c :: e3 :: WInt x3 :: rest) →
    repr_cp ra c ∧ repr_val m h e e3 ∧ x3 = x ∧ Forall2 (repr_item m h) sp rest.
  Proof.
    move=> H. inversion_clear H as [|? ? ? ? Hra H1].
    inversion_clear H1 as [|? ? ? ? He H2]. inversion_clear H2 as [|? ? ? ? Hx H3].
    by inversion Hx.
  Qed.

  Lemma code_val_repr {m} σ st v w c cp :
    store_inv m (st_heap σ) st →
    closure_code σ w = Some c → repr_val m (st_heap σ) v w → M.code_val v = Some cp →
    repr_cp cp c.
  Proof.
    move=> Hsi + Hv.
    inversion Hv as [| |? ? ? ? Hb|? ? ? ? ? ? Hb Hc| |? ? ? Hb Hc|? ? Hc|cps env i b cs ws Hb Hcs Hws Hi| |l b Hl];
      subst => //=.
    - rw /closure_code Hb. by move=> [<-] [<-].
    - move=> /closure_code_inv [b' [k [bl [/ptr_word_inj [<- <-] [_ [Hb' Hf]]]]]] Hcp.
      rw Hb in Hb'. case: Hb' => ?; subst bl. rw nth_error_lookup in Hcp.
      have Hl : (i < length cs)%nat by rw -(Forall2_length _ _ _ Hcs); exact: lookup_lt_Some Hcp.
      move: Hf => /=. rw (_ : Z.to_nat (3 * Z.of_nat i) = (3 * i)%nat); first lia.
      rw rec_funs_code //. move=> [<-].
      case: (lookup_lt_is_Some_2 cs i Hl) => c' Hc'. rw (list_lookup_total_correct _ _ _ Hc').
      exact: (Forall2_lookup_lr _ _ _ _ _ _ Hcs Hcp Hc').
    - have [cl [wa [ws [_ [Hb _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hl.
      move: Hb => -> [<-] [<-]. done.
  Qed.

  Lemma nth_val_repr {m} h sp stk n w v :
    Forall2 (repr_item m h) sp stk → stk !! n = Some w → M.nth_val sp n = Some v →
    repr_val m h v w.
  Proof.
    move=> Hst Hw. case: (Forall2_lookup_r _ _ _ _ _ Hst Hw) => i [Hi Hiw].
    rw /M.nth_val nth_error_lookup Hi. by case: i {Hi} Hiw => // v' Hv' [<-].
  Qed.

  Lemma fetch_count_neg c p w : operand c p = Some w → w < 0 → M.fetch_count c p = None.
  Proof.
    move=> Hw Hneg. rw /M.fetch_count fetch_operand Hw /=.
    by have -> : (w <? 0) = true by apply Z.ltb_lt.
  Qed.

  Lemma block_index_idx tag :
    M.block_index tag = if bool_decide (tag = Closure_tag) then 0 else tag.
  Proof. rw /M.block_index. case: (Z.eqb_spec tag closure_tag); case_bool_decide => //. Qed.

  Lemma sizes_mod i w : operand prog i = Some w → 0 ≤ w → w mod 2 ^ 32 = w.
  Proof. move=> /operand_int32 ? ?. apply Z.mod_small. lia. Qed.

  (** The position after the opcode, in both cases of [repr_cp]. *)
  Definition pc_ok (op : opcode) (pc2 : codeptr) (pc : Z) : Prop :=
    (pc2 = Cpos (pc - 1) ∧ operand prog (pc - 1) = Some (Z.of_nat (opcode_number op))) ∨
    (pc2 = Caccumulate ∧ op = ACCUMULATE).

  Ltac dec Hf :=
    rw /M.step; cbn [M.st_pc]; rw /M.decode; cbn beta iota; rw fetch_operand Hf;
    cbn beta iota; rw opcode_of_word_number; cbn beta iota zeta; rw ?Z.sub_add.

  Ltac split_mem H :=
    move/list_elem_of_In: H => /= H;
    repeat (destruct H as [H|H]; [injection H as <- <-|]); try contradiction.

  Local Ltac simpl_exec :=
    cbn -[M.pop_vals M.nth_val M.slice M.drop M.pop_frame M.fetch M.fetch_count alloc_accu closure_words
          M.code_val M.block_index Nat.leb Nat.ltb Z.leb Z.ltb Z.shiftr Z.land
          Z.modulo Z.pow].

  Local Ltac same := eexists _, _; split; first done; split; last exact: repr_ext_refl.
  Local Ltac grow Hsub :=
    eexists _, _; split; first done; split; last (apply: repr_ext_weaken; exact: Hsub).

  Theorem handler_refine {m} op σ0 σ' : handler prog op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) →
    repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra →
    store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    (op = ACCUMULATE → accu_env_ok env) →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧
             repr_ext m (st_heap σ0) m' (st_heap σ').
  Proof.
    case=> {op σ0 σ'}
      [op n pc stk accu3 env3 x h w Hmem Hw
      |pc stk accu3 env3 x h n w Hn Hw Hn0
      |pc stk accu3 env3 x h
      |op n pc stk accu3 env3 x h tag b Hmem Htag Hlen Hb
      |pc stk accu3 env3 x h tag Hsz Htag
      |pc stk accu3 env3 x h wosize tag b Hsz Htag Hpos Hlen Hb
      |pc stk accu3 env3 x h nvars ofs b Hnv Hofs Hnv0 stk' Hlen Hb
      |pc stk accu3 env3 x h n c Hn Hc
      |op k pc stk accu3 env3 x h c Hmem Hlen Hc
      |pc stk accu3 env3 x h req Hreq Hle
      |pc stk accu3 env3 x h req b c e x' rest Hreq Hlt Hx0 Hdrop Hb
      |pc stk accu3 env3 x h n c Hn Hn0 Hlen Hx0 Hc
      |pc stk accu3 env3 x h n c e x' rest Hn Hn0 Hx0 Hdrop
      |pc stk accu3 env3 x h sizes b tag fs idx ofs Hsz Hsz0 -> Hb -> Hofs
      |pc stk accu3 env3 x h sizes tag idx ofs Hsz Hsz0 -> -> Hofs
      |pc stk accu3 env3 x h sizes n ofs Hsz -> Hofs
      |pc stk accu3 env3 x h be benv b c e x' rest -> Hbe Hx0 Hdrop Hb]
      pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hsi Hstep Hacc; subst x.
    (* ACC0..ACC7 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
        (case Ev: M.nth_val => [v|] // [<-]; same;
         split => //=; exact: nth_val_repr Hst Hw Ev).
    (* ACC *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Ev: M.nth_val => [v|] // [<-]; same.
      split => //=. exact: nth_val_repr Hst Hw Ev.
    (* PUSH *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf; simpl_exec => -[<-]; same.
      split => //=. by constructor.
    (* MAKEBLOCK1..MAKEBLOCK4 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      have Hsub : h ⊆ <[b := Block tag (accu3 :: take (n - 1) stk)]> h
        by exact: insert_subseteq.
      split_mem Hmem; move: Hstep; dec Hf; rw fetch_operand Htag; simpl_exec;
      (case: (_ && _) => //; case Ep: M.pop_vals => [[fs sp']|] // [<-];
       case: (pop_vals_inv _ _ _ _ Ep) => ? Hlfs; subst sp;
       case: (repr_stack_app _ _ _ _ Hst); rw Hlfs => Hfs Hsp';
       grow Hsub; split => //=;
       [ exact: repr_stack_weaken Hsub Hsp'
       | apply: RBlock; [exact: lookup_insert_eq
         |constructor; [exact: repr_val_weaken Hsub Ha|exact: repr_vals_weaken Hsub Hfs]
         |exact: store_inv_fresh Hsi Hb]
       | exact: repr_val_weaken Hsub He
       | exact: store_inv_weaken Hsub Hsi ]).
    (* MAKEBLOCK 0 tag *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hsz) //; simpl_exec.
      rw fetch_operand Htag; simpl_exec.
      case: (_ && _) => // -[<-]. same.
      split => //=. exact: RAtom.
    (* MAKEBLOCK wosize tag *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      have Hsub : h ⊆ <[b := Block tag (accu3 :: take (Z.to_nat wosize - 1) stk)]> h
        by exact: insert_subseteq.
      have [k Ek] : ∃ k, Z.to_nat wosize = S k by exists (Z.to_nat wosize - 1)%nat; lia.
      move: Hstep Hsub; dec Hf. rw (fetch_count_of _ _ _ Hsz); first lia.
      rw Ek. have -> : (S k - 1 = k)%nat by lia.
      simpl_exec. rw fetch_operand Htag; simpl_exec.
      case: (_ && _) => //; case Ep: M.pop_vals => [[fs sp']|] // [<-] Hsub.
      case: (pop_vals_inv _ _ _ _ Ep) => ? Hlfs; subst sp.
      case: (repr_stack_app _ _ _ _ Hst); rw Hlfs => Hfs Hsp'.
      grow Hsub; split => //=.
      + exact: repr_stack_weaken Hsub Hsp'.
      + apply: RBlock; [exact: lookup_insert_eq| |exact: store_inv_fresh Hsi Hb].
        constructor; [exact: repr_val_weaken Hsub Ha|exact: repr_vals_weaken Hsub Hfs].
      + exact: repr_val_weaken Hsub He.
      + exact: store_inv_weaken Hsub Hsi.
    (* CLOSURE *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      have Hsub : h ⊆ <[b := Block Closure_tag (WCode (pc + 1 + ofs) :: WInt 2 ::
                                                take (Z.to_nat nvars) stk')]> h
        by exact: insert_subseteq.
      have Hst' : Forall2 (repr_item m h)
                    (if Z.to_nat nvars is O then sp else SVal accu :: sp) stk'.
      { rw /stk'. case: (decide (nvars = 0)) => [->|?].
        - by rw bool_decide_false //; lia.
        - rw bool_decide_true; first lia.
          have [k ->] : ∃ k, Z.to_nat nvars = S k by exists (Z.to_nat nvars - 1)%nat; lia.
          by constructor. }
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hnv Hnv0); simpl_exec.
      rw fetch_operand Hofs; simpl_exec.
      case Ep: M.pop_vals => [[fvs sp']|] // [<-].
      case: (pop_vals_inv _ _ _ _ Ep) => Esp Hl.
      rw Esp in Hst'. case: (repr_stack_app _ _ _ _ Hst'); rw Hl => Hfs Hsp'.
      grow Hsub; split => //=.
      + exact: repr_stack_weaken Hsub Hsp'.
      + apply: RClos; [exact: lookup_insert_eq|done|exact: repr_vals_weaken Hsub Hfs
                      |exact: store_inv_fresh Hsi Hb].
      + exact: repr_val_weaken Hsub He.
      + exact: store_inv_weaken Hsub Hsi.
    (* APPLY *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf.
      case: (Z.leb_spec 0 n) => Hn0; last by rw (fetch_count_neg _ _ _ Hn).
      rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case En: (Z.to_nat n) => [|n'] //.
      case Ec: M.code_val => [cp|] // [<-].
      same; split => //=.
      + exact: (code_val_repr _ _ _ _ _ _ (Hsi : store_inv m (st_heap (St _ _ _ _ _ h)) _) Hc Ha Ec).
      + move: (Z2Nat.id n Hn0). rw En. lia.
    (* APPLY1..APPLY4 *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ Hop] _]; last first.
      { move: Hmem; rw Hop => /list_elem_of_In /=. intuition congruence. }
      split_mem Hmem; move: Hstep; dec Hf; simpl_exec;
      (case Ep: M.pop_vals => [[args sp']|] //; case Ec: M.code_val => [cp|] // [<-];
       case: (pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp;
       case: (repr_stack_app _ _ _ _ Hst); rw Hl => Hargs Hsp';
       same; split => //=;
       [ exact: (code_val_repr _ _ _ _ _ _ (Hsi : store_inv m (st_heap (St _ _ _ _ _ h)) _) Hc Ha Ec)
       | apply: Forall2_app; first exact/repr_stack_vals;
         (constructor; first done); (constructor; first done);
         (constructor; [exact: RInt|done]) ]).
    (* GRAB, enough arguments *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw fetch_operand Hreq /M.grab_instr.
      case: (Z.ltb_spec req 0) => Hr0; simpl_exec.
      + (* GRAB with a negative operand (GRAB -1): [rocq_extra_args] grows *)
        case=> <-. same; split => //=. lia.
      + have -> : (Z.to_nat req <=? extra)%nat = true by apply Nat.leb_le; lia.
        case=> <-. same; split => //=. lia.
    (* GRAB, too few arguments *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      have Hr0 : 0 ≤ req by lia.
      have E1 : Z.to_nat (1 + Z.of_nat extra) = S extra by lia.
      rw E1 in Hdrop Hb *.
      have Hsub : h ⊆ <[b := Block Closure_tag (WCode (pc - 2) :: WInt 2 :: env3 ::
                                                take (S extra) stk)]> h
        by exact: insert_subseteq.
      move: Hstep; dec Hf. rw fetch_operand Hreq /M.grab_instr.
      have -> : (req <? 0) = false by apply Z.ltb_ge.
      simpl_exec.
      have -> : (Z.to_nat req <=? extra)%nat = false by apply Nat.leb_gt; lia.
      case Ep: M.pop_vals => [[args sp1]|] //.
      case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] // [<-].
      case: (pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
      case: (repr_stack_app _ _ _ _ Hst); rw Hl Hdrop (pop_frame_inv _ _ _ _ _ Ef).
      move=> Hargs /repr_frame [Hra [He2 [-> Hsp2]]].
      grow Hsub; split => //=.
      + exact: repr_stack_weaken Hsub Hsp2.
      + apply: RClos; [exact: lookup_insert_eq| | |exact: store_inv_fresh Hsi Hb].
        * rw /=. lia.
        * constructor; [exact: repr_val_weaken Hsub He|exact: repr_vals_weaken Hsub Hargs].
      + exact: repr_val_weaken Hsub He2.
      + exact: store_inv_weaken Hsub Hsi.
    (* RETURN, over-application *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Ed: M.drop => [sp1|] //. case: (drop_inv _ _ _ Ed) => -> _.
      case: extra Hc Hx0 => [|e'] Hc Hx0 /=; first lia.
      case Ec: M.code_val => [cp|] // [<-].
      same; split => //=.
      + exact: (code_val_repr _ _ _ _ _ _ (Hsi : store_inv m (st_heap (St _ _ _ _ _ h)) _) Hc Ha Ec).
      + exact: Forall2_drop.
      + lia.
    (* RETURN to a frame *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      have Ex : extra = 0%nat by lia. subst extra.
      move: Hstep; dec Hf. rw (fetch_count_of _ _ _ Hn Hn0); simpl_exec.
      case Ed: M.drop => [sp1|] //. case: (drop_inv _ _ _ Ed) => -> _.
      case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] // [<-].
      move: (Forall2_drop _ _ _ (Z.to_nat n) Hst).
      rw Hdrop (pop_frame_inv _ _ _ _ _ Ef) => /repr_frame [Hra [He2 [-> Hsp2]]].
      same; by split.
    (* SWITCH on a pointer: a block or a closure *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      rw -Z.add_assoc in Hofs.
      move: Hstep; dec Hf. rw fetch_operand Hsz; simpl_exec.
      rw (sizes_mod _ _ Hsz Hsz0).
      inversion Ha as [| |t fs' b' ws Hb' Hfs Hnc|cp info env' b' c' ws Hb' Hc' Hfs Hnc|k Ek
                      |cp b' c' Hb' Hc' Hnc|cp c' Hc'|? ? ? ? ? ? ? ? ? ? ?|? ? ? ? ? ?|l b' Hl];
        subst; simpl_exec => //.
      + move: Hb; rw Hb' => -[? _]; subst. rw -block_index_idx in Hofs.
        case: (_ && _) => //. rw fetch_operand Hofs; simpl_exec => -[<-].
        same. by split.
      + move: Hb; rw Hb' => -[? _]; subst. rw bool_decide_true // Z.add_0_r in Hofs.
        case: (0 <? _) => //. rw fetch_operand Hofs; simpl_exec => -[<-].
        same. by split.
      + move: Hb; rw Hb' => -[? _]; subst.
        have Ei : (if bool_decide (abstract_tag = Closure_tag) then 0 else abstract_tag) =
                  abstract_tag by vm_compute.
        rw Ei in Hofs. case: (_ <? _) => //. rw fetch_operand Hofs; simpl_exec => -[<-].
        same. by split.
      + have [cl [wa [ws [_ [Hb' _]]]]] := si_cell _ _ _ _ _ Hsi _ _ Hl.
        move: Hb; rw Hb' => -[? _]; subst. rw bool_decide_true // Z.add_0_r in Hofs.
        case: (0 <? _) => //. rw fetch_operand Hofs; simpl_exec => -[<-].
        same. by split.
    (* SWITCH on an atom *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      rw -Z.add_assoc -block_index_idx in Hofs.
      move: Hstep; dec Hf. rw fetch_operand Hsz; simpl_exec.
      rw (sizes_mod _ _ Hsz Hsz0).
      inversion Ha; subst; simpl_exec => //.
      case: (_ && _) => //. rw fetch_operand Hofs; simpl_exec => -[<-].
      same. by split.
    (* SWITCH on an integer *)
    - case: Hpc Hstep => [[-> Hf] Hstep|[_ //]].
      move: Hstep; dec Hf. rw fetch_operand Hsz; simpl_exec.
      inversion Ha; subst; simpl_exec => //.
      case: (_ && _) => //. rw fetch_operand Hofs; simpl_exec => -[<-].
      same. by split.
    (* ACCUMULATE *)
    - have [p Hdec] : ∃ p, M.decode prog pc2 = Some (M.Iaccumulate, p).
      { case: Hpc => [[-> Hf]|[-> _]]; last by exists 0.
        exists (pc - 1 + 1). rw /M.decode; cbn beta iota; rw fetch_operand Hf.
        cbn beta iota. by rw opcode_of_word_number. }
      have E1 : Z.to_nat (Z.of_nat extra + 1) = S extra by lia.
      rw E1 in Hdrop *.
      move: Hstep; rw /M.step; cbn [M.st_pc]; rw Hdec; simpl_exec.
      case Ecw: closure_words => [[[cp info] fs]|] //.
      case Ep: M.pop_vals => [[args sp1]|] //.
      case Ef: M.pop_frame => [[[[ra e2] x2] sp2]|] //.
      case Eal: alloc_accu => [v sto'] [Eo]; subst o.
      have [c0 [ws [Hbe' [Hc0 Hfs]]]] := closure_words_repr _ _ _ _ _ _ _ _ _ _ Hsi He Ecw.
      move: Hbe; rw Hbe' => -[?]; subst benv. rw /=.
      case: (pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
      case: (repr_stack_app _ _ _ _ Hst); rw Hl Hdrop (pop_frame_inv _ _ _ _ _ Ef).
      move=> Hargs /repr_frame [Hra [He2 [-> Hsp2]]].
      have Hall : Forall2 (repr_val m h) (fs ++ args) (ws ++ take (S extra) stk)
        by apply: Forall2_app.
      have Href : ∀ l, v = Vref l → c0 = acc_pc ∧ info = closure_info.
      { move=> l Ev. subst v. move: (Hacc eq_refl) => {}Hacc.
        case: env He Ecw Hacc Eal {Hall} => //=.
        - move=> cp' info' fs' _ [? ? ?] Hacc; subst.
          case: (Hacc _ _ _ eq_refl) => a [args0 [-> Hna]]. by rw /alloc_accu /= Hna.
        - move=> l0 _. case: nth_error => // cl [? ? ?] _ _; subst. by split. }
      have [m' [Hv [Hsi' Hext]]] :=
        alloc_accu_repr _ _ _ _ _ _ _ _ _ _ _ _ _ Hsi Hb Hc0 Hall Eal Href.
      exists (M.mkState ra sp2 v e2 x2 sto'), m'. split; first done. split; last exact Hext.
      split => //=.
      + exact: repr_ext_stack Hext Hsp2.
      + exact: Hext.
  Qed.

  Lemma pc_ok_repr op σ pc2 :
    repr_cp pc2 (st_pc σ) → operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    pc_ok op pc2 (st_pc σ + 1).
  Proof.
    rw /pc_ok Z.add_simpl_r. case: pc2 => [p|] /= -> Hop.
    - by left.
    - right. split=> //. apply: opcode_number_inj. apply: Nat2Z.inj. congruence.
  Qed.

  (** ** One step *)

  (** L2 is deterministic: its step is the function [M.step]. *)
  (** [accu_env_ok] at the instruction of [s], when it is ACCUMULATE. *)
  Definition accu_at (s : M.state) : Prop :=
    ∀ p, M.decode prog (M.st_pc s) = Some (M.Iaccumulate, p) → accu_env_ok (M.st_env s).

  Lemma pc_ok_accumulate pc2 pc : pc_ok ACCUMULATE pc2 pc → ∃ p, M.decode prog pc2 = Some (M.Iaccumulate, p).
  Proof.
    case=> [[-> Hop]|[-> _]]; last by exists 0.
    exists (pc - 1 + 1). rw /M.decode; cbn beta iota; rw fetch_operand Hop; cbn beta iota.
    by rw opcode_of_word_number.
  Qed.

  Theorem step_refine {m} σ σ' s o :
    repr_state m σ s → step prog σ σ' → M.step prog gd s = Some o → accu_at s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧
             repr_ext m (st_heap σ) m' (st_heap σ').
  Proof.
    case: s => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] [op [Hop Hh]].
    move=> Hstep Hat.
    apply: (handler_refine _ _ _ Hh _ _ _ _ _ _ _ (pc_ok_repr _ _ _ Hpc Hop) Hst Ha He Hx Hs Hstep).
    move=> Eop. subst op. have [p Hd] := pc_ok_accumulate _ _ (pc_ok_repr _ _ _ Hpc Hop).
    exact: (Hat p Hd).
  Qed.

  Lemma step_rel_det s o1 o2 : M.step_rel prog gd s o1 → M.step_rel prog gd s o2 → o1 = o2.
  Proof. move=> /M.step_sound H1 /M.step_sound H2. move: H1. by rw H2 => -[]. Qed.

  Corollary step_refine_rel {m} σ σ' s :
    repr_state m σ s → step prog σ σ' → (∃ o, M.step_rel prog gd s o) → accu_at s →
    ∃ s' m', M.step_rel prog gd s (M.Continue s') ∧ repr_state m' σ' s' ∧
             repr_ext m (st_heap σ) m' (st_heap σ').
  Proof.
    move=> Hr Hs [o /M.step_sound Ho] Hat.
    case: (step_refine _ _ _ _ Hr Hs Ho Hat) => s' [m' [? [Hr' He]]]; subst.
    exists s', m'. split=> //. exact: M.step_complete.
  Qed.

  (** STOP: L3 ends the run ([final]), L2 halts with the related value. *)
  Theorem final_refine {m} σ s r :
    repr_state m σ s → final prog σ r →
    M.step_rel prog gd s (M.Halt s) ∧ repr_val m (st_heap σ) (M.st_accu s) r.
  Proof.
    case: s => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] [Hop ->]. split=> //.
    eapply M.SR_stop. case: pc2 Hpc => [p|] /= Hpc.
    - subst. rw /M.decode; cbn beta iota; rw fetch_operand Hop; cbn beta iota.
      by rw opcode_of_word_number.
    - exfalso. move: Hop. by rw Hpc prog_acc.
  Qed.

  (** ** Runs *)

  (** L2 never gets stuck from [s]. *)
  Definition safe (s : M.state) : Prop := ∀ s', M.star prog gd s s' → ∃ o, M.step_rel prog gd s' o.

  (** Every ACCUMULATE of a run from [s] meets [accu_env_ok]. *)
  Definition accu_ok (s : M.state) : Prop := ∀ s', M.star prog gd s s' → accu_at s'.

  Lemma accu_ok_step s s' : accu_ok s → M.step_rel prog gd s (M.Continue s') → accu_ok s'.
  Proof. move=> H Hs s'' Hs'. apply: H. exact: M.star_step Hs Hs'. Qed.

  Lemma safe_step s s' : safe s → M.step_rel prog gd s (M.Continue s') → safe s'.
  Proof. move=> H Hs s'' Hs'. apply: H. exact: M.star_step Hs Hs'. Qed.

  Theorem star_refine {m} σ σ' s :
    repr_state m σ s → rtc (step prog) σ σ' → safe s → accu_ok s →
    ∃ s' m', M.star prog gd s s' ∧ repr_state m' σ' s'.
  Proof.
    move=> Hr Hrtc. elim: Hrtc m s Hr => {σ σ'} [σ|σ1 σ2 σ3 H12 _ IH] m s Hr Hsafe Hacc.
    - exists s, m. split=> //. exact: M.star_refl.
    - case: (step_refine_rel _ _ _ Hr H12 (Hsafe s (M.star_refl _ _ _))
               (Hacc s (M.star_refl _ _ _))) => s2 [m2 [Hs2 [Hr2 _]]].
      case: (IH m2 s2 Hr2 (safe_step _ _ Hsafe Hs2) (accu_ok_step _ _ Hacc Hs2)) => s3 [m3 [Hs3 Hr3]].
      exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
  Qed.

  Theorem run_refine {m} σ σ' s r :
    repr_state m σ s → rtc (step prog) σ σ' → final prog σ' r → safe s → accu_ok s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state m' σ' s' ∧ repr_val m' (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hrtc Hfin Hsafe Hacc.
    case: (star_refine _ _ _ Hr Hrtc Hsafe Hacc) => s' [m' [Hs' Hr']].
    case: (final_refine _ _ _ Hr' Hfin) => Hh Hv. by exists s', m'.
  Qed.
End sim.
