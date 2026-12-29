(** * L3 to L2 for the handlers of primitive integers

    The statements of Refine/SimCofix.v and Refine/SafeCofix.v for the
    machine with primitive integers ([vm_step_pi], Repr/ModelInt63.v):

    - [handler_i_refine]: a step of [handler_i] matches the L2 step of
      [Icheckint63] (Machine/Machine.v): on two immediates [Vint a],
      [Vint b], L2 computes [Vint (prim_exec op a b)] and L3 the word of
      its signed reading ([int63_exec_prim_all], [prim_exec2_exec]); on
      other arguments both call the global value of the constant
      ([SR_checkint63_apply]), as APPLY2 does. [int63_exec_prim] needs
      the range of [Val_long], which L3's [WInt] does not carry: both
      sides only depend on their arguments modulo [2^63]
      ([int63_exec_prim_all]). L2's check is stuck on a foreign argument
      ([exec_checkint63_foreign]): the word of a foreign value may be an
      immediate ([Repr.fgn_ok] allows it: OCaml data such as a constant
      constructor), on which L3 computes; the other cases are
      [handler_i_refine_nf]. The ten other operations ([Icheckint63g]) are
      [handler_i_refine_g]: on words of immediates L2 computes
      [prim_value] of [PrimOps.prim_op_eval], which L3's word functions
      compute ([exec_checkint63g_imm], from
      [Int63Words.int63_exec_g_prim]); a carry or a pair is the fresh
      block of [hi_alloc_g], under the same memory map ([res_wres_block]),
      as for MAKEBLOCK.
    - [progress_pi], [progress_c_ok_i]: L2 → L3 progress of the machine
      with primitive integers and the conditions [c_ok_i] of a check.
    - [step_pi_refine], [vm_star_pi_refine], [vm_run_pi_refine]: the runs
      of [vm_step_pi], as [SimCofix.vm_run_co_refine].
    - [vm_safe_pi_of_l2]: the hypothesis [vm_safe_pi] of a loop with the
      handlers of primitive integers, from L2 safety, with the hypotheses
      of [SafeCofix.vm_safe_co_of_l2] where [l2_co_ok] (which excludes
      the instructions of primitive integers) becomes [l2_pi_ok]. The
      arguments of a check are not return addresses ([c_ok_i]):
      Refine/SimInt63Ret.v, from [l2_noret] in [l2_pi_ok].

    The L1–L2 relation ([Compile/Sim.v], [vr_int]) relates the L1
    immediate [Vint i] (a primitive integer or the tag of a constant
    constructor) to the same L2 immediate [Vint i]; L3's word of it is
    [WInt (imm_of_int i)] ([Repr.repr_val] of a [Vint]). *)
From Stdlib Require Import ssreflect.
From Stdlib Require Import ZArith Lia.
From Stdlib Require Uint63.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values Capacity StackCheck.
From VMC.Machine Require Machine PrimInt.
From VMC.Repr Require Import Model ModelExt ModelCofix ModelInst ModelInt63.
From VMC.Repr Require Types Loop LoopCofix Int63Words.
From VMC.Util Require Import StdppLists.
From VMC.Refine Require Import Repr Sim SimExt SimFix SimSwitch SimCofix Progress Boundary Safe
  SafeCofix SimInt63Ret SimInst.
Local Open Scope Z_scope.

(** The conditions of the handlers of primitive integers that L2 does
    not check ([c_ok_i]): the operand, an index into the global data, is
    non-negative (the compiler emits the slot of the constant); the
    arguments are not return addresses ([l2_noret], Refine/SimInt63Ret.v).
    The ten other operations ([PrimInt.prim_op_of_opcode_g]): the
    operand, and [accu] and the stack arguments are not return addresses
    ([l2_noret_g], for [c_ok_ig]).
    The other instructions keep the conditions of [l2_instr_co]. *)
Definition l2_instr_pi (prog : M.code) (op : opcode) (p : Z) (s : M.state) : Prop :=
  if PrimInt.prim_op_of_opcode op is Some _ then
    (∀ n, operand prog (p + 1) = Some n → 0 ≤ n) ∧ l2_noret s
  else if PrimInt.prim_op_of_opcode_g op is Some pop then
    (∀ n, operand prog (p + 1) = Some n → 0 ≤ n) ∧ l2_noret_g (PrimOps.prim_arity pop - 1) s
  else if op is SUBSTINSTANCE then True
  else l2_instr_co prog op p s.

Definition l2_pi_ok (prog : M.code) (s : M.state) : Prop :=
  ∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    l2_instr_pi prog op p s.

Lemma l2_co_ok_pi prog s : l2_co_ok prog s → l2_pi_ok prog s.
Proof.
  move=> H op p Hp Hop. have := H _ _ Hp Hop. rw /l2_instr_pi. by clear Hop; case: op.
Qed.

(** ** The integers of the immediates

    [int63_exec_prim] (Repr/ModelInt63.v) holds on immediates in the range
    of [Val_long]; both sides only depend on their arguments modulo
    [2^63] ([val_long] on 64 bits, [of_Z] on 63 bits), so it holds on
    every pair: L3's words [WInt n] are not bounded. *)
Definition imm_nrm (a : Z) : Z := (a + 2 ^ 62) mod 2 ^ 63 - 2 ^ 62.

Lemma imm_nrm_range a : tagged_min ≤ imm_nrm a ≤ tagged_max.
Proof.
  rw /imm_nrm /tagged_min /tagged_max.
  have := Z.mod_pos_bound (a + 2 ^ 62) (2 ^ 63) ltac:(lia). lia.
Qed.

Lemma imm_nrm_eq a : ∃ q, imm_nrm a = a + q * 2 ^ 63.
Proof.
  exists (- ((a + 2 ^ 62) / 2 ^ 63)). rw /imm_nrm Z.mod_eq; last lia. lia.
Qed.

Lemma val_long_nrm a : val_long (imm_nrm a) = val_long a.
Proof.
  have [q ->] := imm_nrm_eq a. rw /val_long /w64.
  have -> : 2 * (a + q * 2 ^ 63) + 1 = 2 * a + 1 + q * 2 ^ 64 by lia.
  by rw Z.mod_add.
Qed.

Lemma int_of_imm_nrm a : PrimInt.int_of_imm (imm_nrm a) = PrimInt.int_of_imm a.
Proof.
  rw /PrimInt.int_of_imm. apply: Uint63.to_Z_inj. rw !Uint63.of_Z_spec.
  have [q ->] := imm_nrm_eq a. have -> : Uint63Axioms.wB = 2 ^ 63 by [].
  by rw Z.mod_add.
Qed.

Lemma int63_exec_prim_all op a b : PrimOps.prim_imm2 op = true → int63_exec op a b = PrimInt.prim_exec2 op a b.
Proof.
  move=> Hop.
  have E1 : int63_exec op a b = int63_exec op (imm_nrm a) (imm_nrm b)
    by rw /int63_exec !val_long_nrm.
  have E2 : PrimInt.prim_exec2 op a b = PrimInt.prim_exec2 op (imm_nrm a) (imm_nrm b)
    by rw /PrimInt.prim_exec2 !int_of_imm_nrm.
  rw E1 E2. exact: int63_exec_prim Hop (imm_nrm_range a) (imm_nrm_range b).
Qed.

(** ** Decoding and executing CHECK<OP>INT63 *)

Lemma decode_checkint63 (prog : M.code) op pop p :
  operand prog p = Some (Z.of_nat (opcode_number op)) → PrimInt.prim_op_of_opcode op = Some pop →
  M.decode prog (Cpos p) =
    match M.fetch_count prog (p + 1) with
    | Some n => Some (M.Icheckint63 pop n, p + 1 + 1)
    | None => None
    end.
Proof.
  move=> Hf Hpop. rw /M.decode; cbn beta iota. rw fetch_operand Hf; cbn beta iota.
  rw M.opcode_of_word_number; cbn beta iota zeta.
  case: M.fetch_count => [n|]; case: op Hf Hpop => // _ [<-] //.
Qed.

Lemma decode_checkint63g (prog : M.code) op pop p :
  operand prog p = Some (Z.of_nat (opcode_number op)) → PrimInt.prim_op_of_opcode_g op = Some pop →
  M.decode prog (Cpos p) =
    match M.fetch_count prog (p + 1) with
    | Some n => Some (M.Icheckint63g pop n, p + 1 + 1)
    | None => None
    end.
Proof.
  move=> Hf Hpop. rw /M.decode; cbn beta iota. rw fetch_operand Hf; cbn beta iota.
  rw M.opcode_of_word_number; cbn beta iota zeta.
  case: M.fetch_count => [n|]; case: op Hf Hpop => // _ [<-] //.
Qed.

(** The fallback of the check: not two immediates, no foreign value and
    no saved count ([M.is_opaque]). *)
Lemma exec_checkint63_apply (prog : M.code) gd pop n p pc y sp accu env extra sto :
  (M.is_imm accu && M.is_imm y) = false → (M.is_opaque accu || M.is_opaque y) = false →
  M.exec prog gd (M.Icheckint63 pop n) p (M.mkState pc (SVal y :: sp) accu env extra sto) =
    match nth_error gd n with
    | Some g =>
        match M.code_val g with
        | Some cp => Some (M.Continue (M.mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp)
                                          g g 1 sto))
        | None => None
        end
    | None => None
    end.
Proof.
  move=> H Hf. case: accu H Hf => [a|||||||||||] H Hf; try discriminate Hf;
    case: y H Hf => [b|||||||||||] H Hf; try reflexivity; discriminate.
Qed.

(** A foreign argument or a saved count: the check is stuck. *)
Lemma exec_checkint63_foreign (prog : M.code) gd pop n p pc y sp accu env extra sto :
  (M.is_opaque accu || M.is_opaque y) = true →
  M.exec prog gd (M.Icheckint63 pop n) p (M.mkState pc (SVal y :: sp) accu env extra sto) = None.
Proof.
  case: accu => [a|||||||||||] H; try reflexivity; case: y H => [b|||||||||||] H; try reflexivity;
    discriminate.
Qed.

Section sim_int63.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  Local Abbreviation repr_val := (repr_val acc_pc fw).
  Local Abbreviation repr_item := (repr_item acc_pc fw).
  Local Abbreviation repr_state := (repr_state acc_pc fw).
  Local Abbreviation store_inv := (store_inv acc_pc fw).
  Context {na : nat}.
  Local Abbreviation repr_gd := (repr_gd_n gd acc_pc fw gdp na).

  (** ** The words of the immediates *)

  Lemma repr_val_vint {m} h a w : repr_val m h (Vint a) w → w = WInt (PrimInt.imm_of_int a).
  Proof using Type. move=> H. by inversion H. Qed.

  (** A word [WInt a] represents the immediate [Vint a], a foreign
      value whose word is that immediate ([Repr.fgn_ok] allows it: the
      OCaml data of an atom may be an immediate), or a saved count
      [Vextra n] of a frame, on which L2's check is stuck
      ([M.is_opaque]). *)
  Lemma repr_val_wint {m} h v a :
    repr_val m h v (WInt a) → (∃ i, v = Vint i ∧ a = PrimInt.imm_of_int i) ∨ M.is_opaque v.
  Proof using Type.
    move=> H. inversion H; subst; try by [left; eexists|right].
    all: match goal with E : ptr_word _ _ = WInt _ |- _ => move: E; rw /ptr_word; by case_bool_decide end.
  Qed.

  (** The arguments of a check of the ten other operations: words of
      immediates represent immediates, or a value on which L2 is stuck. *)
  Lemma imm_ints_words {m} h vs ns : Forall2 (repr_val m h) vs (map WInt ns) →
    (∃ xs, M.imm_ints vs = Some xs ∧ ns = map PrimInt.imm_of_int xs) ∨ existsb M.is_opaque vs = true.
  Proof using Type.
    elim: vs ns => [|v vs IH] [|n ns] H; inversion H; subst; first by left; exists [].
    case: (repr_val_wint _ _ _ H3) => [[i [Ev En]]|Ho].
    2: { right. move: Ho. rw /=. by case: (M.is_opaque v). }
    subst v n. case: (IH _ H5) => [[xs [Exs ->]]|Ho]; last by right; rw /= Ho.
    left. exists (i :: xs). split=> //. by rw M.imm_ints_vint Exs.
  Qed.

  Lemma imm_ints_long {m} h vs ws xs : Forall2 (repr_val m h) vs ws → M.imm_ints vs = Some xs →
    forallb is_long ws = true.
  Proof using Type.
    elim: vs ws xs => [|v vs IH] [|w ws] xs H //; inversion H; subst.
    case: v H3 {H} => // i /repr_val_vint ->. rw M.imm_ints_vint /=.
    case E: (M.imm_ints vs) => [ys|] //= _. exact: IH H5 E.
  Qed.

  Lemma imm_ints_words_inv {m} h vs ws xs : Forall2 (repr_val m h) vs ws → M.imm_ints vs = Some xs →
    ws = map WInt (map PrimInt.imm_of_int xs).
  Proof using Type.
    elim: vs ws xs => [|v vs IH] [|w ws] xs H; inversion H; subst; first by case=> <-.
    case: v H3 {H} => // i /repr_val_vint ->. rw M.imm_ints_vint.
    case E: (M.imm_ints vs) => [ys|] // [<-]. by rw /= (IH _ _ H5 E).
  Qed.

  Lemma imm_ints_not_long {m} h vs ws : Forall2 (repr_val m h) vs ws → M.imm_ints vs = None →
    existsb M.is_opaque vs = false → forallb is_long ws = false.
  Proof using Type.
    elim: vs ws => [|v vs IH] [|w ws] H //; inversion H; subst.
    case: w H3 {H} => [a|?|?|?|?|? ?] Hv //=.
    case: (repr_val_wint _ _ _ Hv) => [[i [-> _]]|Ho].
    - rw M.imm_ints_vint /=. case E: (M.imm_ints vs) => [ys|] //= _. exact: IH H5 E.
    - move: Ho => /=. by case: (M.is_opaque v).
  Qed.

  (** The result of an operation: an immediate, or the fresh block. *)
  Lemma res_wres_imm {m} h r n : res_wres r = WRimm n → repr_val m h (M.prim_value r) (WInt n).
  Proof using Type.
    case: r => [i|[]|[]|[]|[]] //= [<-]; try constructor.
    all: exact: (RInt _ _ _ _ _ 0%uint63) || exact: (RInt _ _ _ _ _ 1%uint63) ||
           exact: (RInt _ _ _ _ _ 2%uint63).
  Qed.

  Lemma res_wres_block {m} h r t ns b : res_wres r = WRblock t ns →
    h !! b = Some (Block t (map WInt ns)) → not_cell m b → repr_val m h (M.prim_value r) (WPtr b).
  Proof using Type.
    case: r => [?|[]|[]|[] ?|[? ?]] //= [<- <-] Hb Hc; apply: RBlock Hc; try exact: Hb; try done;
      repeat constructor.
  Qed.

  (** L2's [Icheckint63g] on the words of immediates: the result of the
      operation, which L3's word functions compute
      ([Int63Words.int63_exec_g_prim]). *)
  Lemma exec_checkint63g_imm {m} h pop n p pc sp accu env extra sto a bs rest o :
    PrimOps.prim_imm2 pop = false → length bs = (PrimOps.prim_arity pop - 1)%nat →
    Forall2 (repr_item m h) sp (map WInt bs ++ rest) → repr_val m h accu (WInt a) →
    M.exec prog gd (M.Icheckint63g pop n) p (M.mkState pc sp accu env extra sto) = Some o →
    ∃ sp' r, o = M.Continue (M.mkState (Cpos p) sp' (M.prim_value r) env extra sto) ∧
      Forall2 (repr_item m h) sp' rest ∧ res_wres r = int63_exec_g pop (a :: bs).
  Proof using Type.
    move=> Himm Hlen Hst Ha. rw /M.exec -/M.exec.
    case Ep: M.pop_vals => [[ys sp']|] //.
    case: (M.pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app acc_pc fw _ _ _ _ Hst).
    rw Hl -Hlen -(length_map WInt bs) take_app_length drop_app_length => Hys Hrest.
    have Hall : Forall2 (repr_val m h) (accu :: ys) (map WInt (a :: bs)) by constructor.
    case: (imm_ints_words _ _ _ Hall) => [[xs [Exs Ens]]|Ho].
    2: { case Ei: M.imm_ints => [xs|]; last by rw Ho. by rw (M.imm_ints_opaque _ _ Ei) in Ho. }
    rw Exs. case Er: PrimOps.prim_op_eval => [r|] // [<-].
    exists sp', r. split; first done. split; first done.
    have Hpos := PrimOps.prim_arity_pos pop.
    have := Int63Words.int63_exec_g_prim pop (a :: bs) Himm ltac:(rw /= Hlen; lia).
    rw Ens /prim_exec_g map_map (map_ext _ _ PrimInt.int_of_immK) map_id Er /= => H.
    apply: (f_equal (default (WRimm 0)) (H _)).
    apply/Forall_map/Forall_forall => i _. exact: PrimInt.imm_of_int_range.
  Qed.

  (** [handler_i_refine] when L2's arguments of the check are not foreign
      values nor saved counts. *)
  Lemma handler_i_refine_nf {m} op σ0 σ' : handler_i prog acc_pc gdp op σ0 σ' →
    is_Some (PrimInt.prim_op_of_opcode op) →
    ∀ pc2 sp accu env extra sto o,
    M.is_opaque accu = false → (∀ y sp', sp = SVal y :: sp' → M.is_opaque y = false) →
    pc_ok prog op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) → repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra → repr_gd m (st_heap σ0) → store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using Type.
    case=> {op σ0 σ'}
      [op pop pc stk env3 x h a b rest Hpop ->
      |op pop pc stk accu3 env3 x h n bg gbl g c y3 rest Hpop -> Hnl Hn Hn0 Egd Hbg Hgo Hg Hc
      |op pop pc stk env3 x h a bs rest n Hpop _ _ _
      |op pop pc stk env3 x h a bs rest t ns b Hpop _ _ _ _
      |op pop pc stk accu3 env3 x h n bg gbl g c ys rest Hpop _ _ _ _ _ _ _ _ _ _]
      Hsome pc2 sp accu env extra sto o Hna Hny /= Hpc Hst Ha He Hx Hgd Hs Hstep;
      (* the ten other operations: not [prim_op_of_opcode] *)
      try (exfalso; case: Hsome => ? /PrimInt.prim_op_of_opcode_disj; rw Hpop; done);
      (case: Hpc Hstep => [[-> Hf] Hstep|[_ Eop]]; last by subst op);
      move: Hstep; rw /M.step; cbn [M.st_pc]; rw (decode_checkint63 _ _ _ _ Hf Hpop) Z.sub_add.
    (* two immediates *)
    - case: M.fetch_count => [n|] //; cbn beta iota.
      case: sp Hny Hst => [|[y|ra|xa] sp'] Hny Hst; first by inversion Hst.
      2: { inversion Hst as [|? ? ? ? Hy]. by move: Hy => /= []. }
      2: by [].
      inversion Hst as [|? ? ? ? Hy Hst']; subst.
      case: (repr_val_wint _ _ _ Ha) => [[ia [Ea ->]]|Ea]; last by move: Ea; rw Hna.
      case: (repr_val_wint _ _ _ Hy) => [[iy [Ey ->]]|Ey]; last by move: Ey; rw (Hny _ _ eq_refl).
      subst accu y. cbn -[PrimInt.prim_exec] => -[<-].
      eexists _, m. split; first done. split; last done. split=> //=.
      rw (int63_exec_prim_all _ _ _ (PrimInt.prim_op_of_opcode_imm2 _ _ Hpop)) PrimInt.prim_exec2_exec.
      constructor.
    (* the call of the constant *)
    - subst x. rw (fetch_count_of _ _ _ Hn Hn0); cbn beta iota.
      case: sp Hny Hst => [|[y|ra|xa] sp'] Hny Hst //.
      inversion Hst as [|? ? ? ? Hy Hst']; subst.
      have Hni : (M.is_imm accu && M.is_imm y) = false.
      { clear Hna Hny Hst. case Ia: (M.is_imm accu); case Iy: (M.is_imm y) => //. exfalso. apply: Hnl.
        case: accu Ia Ha => //= a _ /repr_val_vint ->. by case: y Iy Hy => //= b _ /repr_val_vint ->. }
      have Hnfb : (M.is_opaque accu || M.is_opaque y) = false.
      { by rw Hna (Hny _ _ eq_refl). }
      rw exec_checkint63_apply //.
      case Eg: (nth_error gd (Z.to_nat n)) => [g2|] //. case Ec: (M.code_val g2) => [cp|] // [<-].
      case: (Hgd) => Hgd0 _. rw Egd in Hgd0.
      have Hg2 : repr_val m h g2 g by apply: field_repr' Hgd0 Hbg Hg Eg.
      have Hcp := code_val_repr acc_pc fw (St pc (y3 :: rest) accu3 env3 (Z.of_nat extra) h)
                    _ _ _ _ _ Hs Hc Hg2 Ec.
      eexists _, m. split; first done. split; last done. split=> //=.
      do 3 (constructor; first done). constructor; first exact: He.
      constructor; [constructor|exact: Hst'].
  Qed.

  (** The handlers of the ten other operations ([hi_int_g], [hi_alloc_g],
      [hi_apply_g]) refine L2's [Icheckint63g]: the immediate result
      ([Machine.prim_value]), the fresh block of immediates (carry or
      pair) the memory map [m] extends with, or the call of the
      constant with [k = prim_arity pop - 1] extra arguments. *)
  Lemma handler_i_refine_g {m} op σ0 σ' : handler_i prog acc_pc gdp op σ0 σ' →
    PrimInt.prim_op_of_opcode op = None →
    ∀ pc2 sp accu env extra sto o,
    pc_ok prog op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) → repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra → repr_gd m (st_heap σ0) → store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32 gd_tailcall.
    case=> {op σ0 σ'}
      [op pop pc stk env3 x h a b rest Hpop ->
      |op pop pc stk accu3 env3 x h n bg gbl g c y3 rest Hpop -> Hnl Hn Hn0 Egd Hbg Hgo Hg Hc
      |op pop pc stk env3 x h a bs rest n Hpop Hlen -> Hex
      |op pop pc stk env3 x h a bs rest t ns b Hpop Hlen -> Hex Hb
      |op pop pc stk accu3 env3 x h n bg gbl g c ys rest Hpop Hlen -> Hnl Hn Hn0 Egd Hbg Hgo Hg Hc]
      Hnone pc2 sp accu env extra sto o /= Hpc Hst Ha He Hx Hgd Hs Hstep;
      (* the twenty operations of [prim_op_of_opcode] *)
      try by rw Hpop in Hnone.
    all: (case: Hpc Hstep => [[-> Hf] Hstep|[_ Eop]]; last by subst op).
    all: move: Hstep; rw /M.step; cbn [M.st_pc]; rw (decode_checkint63g _ _ _ _ Hf Hpop) Z.sub_add.
    all: have Himm : PrimOps.prim_imm2 pop = false
      by have := PrimInt.prim_op_of_opcode_g_imm2 _ _ Hpop; case: PrimOps.prim_imm2.
    (* an immediate result *)
    - case: M.fetch_count => [n'|] //; cbn beta iota => Hex'.
      have [sp' [r [-> [Hrest Er]]]] :=
        exec_checkint63g_imm _ _ _ _ _ _ _ _ _ _ _ _ _ _ Himm Hlen Hst Ha Hex'.
      eexists _, m. split; first done. split; last done. split=> //=.
      apply: res_wres_imm. by rw Er.
    (* a fresh block, as MAKEBLOCK *)
    - case: M.fetch_count => [n'|] //; cbn beta iota => Hex'.
      have [sp' [r [-> [Hrest Er]]]] :=
        exec_checkint63g_imm _ _ _ _ _ _ _ _ _ _ _ _ _ _ Himm Hlen Hst Ha Hex'.
      have Hsub : h ⊆ <[b := Block t (map WInt ns)]> h by exact: insert_subseteq.
      eexists _, m. split; first done. split; last exact: repr_gd_weaken Hsub Hgd. split=> //=.
      + exact: repr_stack_weaken Hsub Hrest.
      + apply: res_wres_block; [by rw Er|exact: lookup_insert_eq|exact: store_inv_fresh Hs Hb].
      + exact: repr_val_weaken Hsub He.
      + exact: store_inv_weaken Hsub Hs.
    (* the call of the constant *)
    - subst x. rw (fetch_count_of _ _ _ Hn Hn0); cbn beta iota. rw /M.exec -/M.exec.
      case Ep: M.pop_vals => [[ys2 sp']|] //.
      case: (M.pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
      case: (repr_stack_app acc_pc fw _ _ _ _ Hst).
      rw Hl -Hlen take_app_length drop_app_length => Hys Hrest.
      have Hall : Forall2 (repr_val m h) (accu :: ys2) (accu3 :: ys) by constructor.
      case Ei: M.imm_ints => [xs|].
      { exfalso. apply: Hnl. by move: (imm_ints_long _ _ _ _ Hall Ei) => /= ->. }
      case Eo: existsb => //.
      case Eg: (nth_error gd (Z.to_nat n)) => [g2|] //. case Ec: (M.code_val g2) => [cp|] // [<-].
      case: (Hgd) => Hgd0 _. rw Egd in Hgd0.
      have Hg2 : repr_val m h g2 g by apply: field_repr' Hgd0 Hbg Hg Eg.
      have Hcp := code_val_repr acc_pc fw (St pc (ys ++ rest) accu3 env3 (Z.of_nat extra) h)
                    _ _ _ _ _ Hs Hc Hg2 Ec.
      eexists _, m. split; first done. split; last done. split=> //=.
      constructor; first done. apply: Forall2_app; first by apply/repr_stack_vals.
      constructor; first by constructor. constructor; first exact: He.
      constructor; [constructor|exact: Hrest].
  Qed.

  Theorem handler_i_refine {m} op σ0 σ' : handler_i prog acc_pc gdp op σ0 σ' →
    ∀ pc2 sp accu env extra sto o,
    pc_ok prog op pc2 (st_pc σ0) →
    Forall2 (repr_item m (st_heap σ0)) sp (st_stack σ0) →
    repr_val m (st_heap σ0) accu (st_accu σ0) → repr_val m (st_heap σ0) env (st_env σ0) →
    st_extra σ0 = Z.of_nat extra → repr_gd m (st_heap σ0) → store_inv m (st_heap σ0) sto →
    M.step prog gd (M.mkState pc2 sp accu env extra sto) = Some o →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> H. case Hpop: (PrimInt.prim_op_of_opcode op) => [pop|];
      last exact: handler_i_refine_g H Hpop.
    move=> pc2 sp accu env extra sto o.
    have [Hk|[Hna Hny]] : (M.is_opaque accu = true ∨ ∃ y sp', sp = SVal y :: sp' ∧ M.is_opaque y = true) ∨
                        (M.is_opaque accu = false ∧ ∀ y sp', sp = SVal y :: sp' → M.is_opaque y = false).
    { case Ea: (M.is_opaque accu); first by left; left.
      case: sp => [|[y|?|?] sp']; try by right; split=> // ? ? [].
      case Ey: (M.is_opaque y); first by left; right; exists y, sp'.
      by right; split=> // ? ? [<- _]. }
    - (* L2's [Icheckint63] is stuck on a foreign argument or a saved count *)
      move=> Hpc _ _ _ _ _ _.
      case: Hpc => [[-> Hf]|[_ Eop]]; last by subst op.
      rw /M.step; cbn [M.st_pc]; rw (decode_checkint63 _ _ _ _ Hf Hpop) Z.sub_add.
      case: M.fetch_count => [n'|] //; cbn beta iota.
      case: Hk => [Ha|[y [sp' [-> Hy]]]]; last by rw exec_checkint63_foreign // Hy Bool.orb_true_r.
      case: sp => [|[y|ra|?] sp'']; cbn beta iota => //.
      by rw exec_checkint63_foreign // Ha.
    - exact: handler_i_refine_nf H (ex_intro _ _ Hpop) _ _ _ _ _ _ _ Hna Hny.
  Qed.

  Theorem step_pi_refine {m} σ σ' s o :
    repr_state m σ s → repr_gd m (st_heap σ) → step_pi prog acc_pc gdp σ σ' → no_adopt prog σ →
    M.step prog gd s = Some o → accu_at prog s →
    ∃ s' m', o = M.Continue s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd [op [Hop [Hh|[Hh|Hh]]]] Hna Hstep Hat.
    - exact: (step_co_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hr Hgd
                (ex_intro _ op (conj Hop Hh)) Hna Hstep Hat).
    - case: s Hr Hstep {Hat} => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] Hstep.
      exact: (handler_i_refine _ _ _ Hh _ _ _ _ _ _ _ (pc_ok_repr prog acc_pc prog_acc _ _ _ Hpc Hop)
                Hst Ha He Hx Hgd Hs Hstep).
    - case: s Hr Hstep {Hat} => pc2 sp accu env extra sto [/= Hpc Hst Ha He Hx Hs] Hstep.
      exact: (handler_u_refine prog gd acc_pc fw gdp prog_acc prog_int32 _ _ _ Hh _ _ _ _ _ _ _
                (pc_ok_repr prog acc_pc prog_acc _ _ _ Hpc Hop) Hst Ha He Hx Hgd Hs Hstep).
  Qed.

  Corollary step_pi_refine_rel {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → step_pi prog acc_pc gdp σ σ' → no_adopt prog σ →
    (∃ o, M.step_rel prog gd s o) → accu_at prog s →
    ∃ s' m', M.step_rel prog gd s (M.Continue s') ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hs Hna [o /M.step_sound Ho] Hat.
    case: (step_pi_refine _ _ _ _ Hr Hgd Hs Hna Ho Hat) => s' [m' [? Hr']]; subst.
    exists s', m'. split=> //. exact: M.step_complete.
  Qed.

  Theorem vm_star_pi_refine {m} σ σ' s :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_pi prog acc_pc gdp) σ σ' →
    adopt_free prog (vm_step_pi prog acc_pc gdp) σ → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ repr_state m' σ' s' ∧ repr_gd m' (st_heap σ').
  Proof.
    move=> Hr Hgd Hrtc.
    elim: Hrtc m s Hr Hgd => {σ σ'} [σ|σ1 σ2 σ3 [H12|H12] _ IH] m s Hr Hgd Hna Hsafe Hacc.
    - exists s, m. split=> //. exact: M.star_refl.
    - have Hna' := adopt_free_step _ _ _ _ (or_introl H12) Hna.
      case: (step_pi_refine_rel _ _ _ Hr Hgd H12 (adopt_free_here _ _ _ Hna) (Hsafe s (M.star_refl _ _ _))
               (Hacc s (M.star_refl _ _ _)))
        => s2 [m2 [Hs2 [Hr2 Hgd2]]].
      case: (IH m2 s2 Hr2 Hgd2 Hna' (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
        => s3 [m3 [Hs3 Hr3]].
      exists s3, m3. split=> //. exact: M.star_step Hs2 Hs3.
    - have Hna' := adopt_free_step _ _ _ _ (or_intror H12) Hna.
      case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd H12) => m2 [_ [Hr2 Hgd2]].
      exact: IH Hr2 Hgd2 Hna' Hsafe Hacc.
  Qed.

  Theorem vm_run_pi_refine {m} σ σ' s r :
    repr_state m σ s → repr_gd m (st_heap σ) → rtc (vm_step_pi prog acc_pc gdp) σ σ' →
    adopt_free prog (vm_step_pi prog acc_pc gdp) σ → final prog σ' r → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
          repr_state m' σ' s' ∧ repr_val m' (st_heap σ') (M.st_accu s') r.
  Proof.
    move=> Hr Hgd Hrtc Hna Hfin Hsafe Hacc.
    case: (vm_star_pi_refine _ _ _ Hr Hgd Hrtc Hna Hsafe Hacc) => s' [m' [Hs' [Hr' _]]].
    case: (final_refine prog gd acc_pc fw prog_acc _ _ _ Hr' Hfin) => Hh Hv. by exists s', m'.
  Qed.

  (** ** Progress *)

  (** Whether the instruction of an L2 state is a check. *)
  Lemma l2_check_dec s :
    (∃ op pop p, M.st_pc s = Cpos p ∧ operand prog p = Some (Z.of_nat (opcode_number op)) ∧
                 PrimInt.prim_op_of_opcode op = Some pop) ∨
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
             PrimInt.prim_op_of_opcode op = None).
  Proof using Type.
    case: (M.st_pc s) => [p|]; last by right.
    case Ew: (operand prog p) => [w|]; last by right=> op p' [<-]; rw Ew.
    case Eo: (M.opcode_of_word w) => [op|]; last first.
    { right=> op' p' [<-]. rw Ew => -[E]. by rw E M.opcode_of_word_number in Eo. }
    have Ew' := M.opcode_of_word_number_inv _ _ Eo. subst w.
    case Ep: (PrimInt.prim_op_of_opcode op) => [pop|].
    - left. by exists op, pop, p.
    - right=> op' p' [<-]. rw Ew => -[/Nat2Z.inj E]. by rw -(opcode_number_inj _ _ E).
  Qed.

  (** The same for the ten other operations. *)
  Lemma l2_check_dec_g s :
    (∃ op pop p, M.st_pc s = Cpos p ∧ operand prog p = Some (Z.of_nat (opcode_number op)) ∧
                 PrimInt.prim_op_of_opcode_g op = Some pop) ∨
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
             PrimInt.prim_op_of_opcode_g op = None).
  Proof using Type.
    case: (M.st_pc s) => [p|]; last by right.
    case Ew: (operand prog p) => [w|]; last by right=> op p' [<-]; rw Ew.
    case Eo: (M.opcode_of_word w) => [op|]; last first.
    { right=> op' p' [<-]. rw Ew => -[E]. by rw E M.opcode_of_word_number in Eo. }
    have Ew' := M.opcode_of_word_number_inv _ _ Eo. subst w.
    case Ep: (PrimInt.prim_op_of_opcode_g op) => [pop|].
    - left. by exists op, pop, p.
    - right=> op' p' [<-]. rw Ew => -[/Nat2Z.inj E]. by rw -(opcode_number_inj _ _ E).
  Qed.

  Lemma exec_checkint63_cont pop n p s o :
    M.exec prog gd (M.Icheckint63 pop n) p s = Some o → ∃ s', o = M.Continue s'.
  Proof using Type.
    case: s => pc [|[y|?|?] sp] accu env extra sto //= H.
    destruct accu; destruct y; move: H => /=;
      first [by case: (nth_error gd n) => [g|] //; case: (M.code_val g) => [c|] // [<-]; eexists
            |by move=> [<-]; eexists].
  Qed.

  Lemma imm_long {m} h v w : repr_val m h v w → M.is_imm v = true → is_long w = true.
  Proof using Type. case: v => //= a /repr_val_vint -> _. done. Qed.

  Lemma l2_instr_pi_co op p s :
    PrimInt.prim_op_of_opcode op = None → PrimInt.prim_op_of_opcode_g op = None →
    op ≠ SUBSTINSTANCE → l2_instr_pi prog op p s → l2_instr_co prog op p s.
  Proof using Type. rw /l2_instr_pi => -> ->. by case: op. Qed.

  (** Whether the instruction at [pc] is SUBSTINSTANCE. *)
  Lemma l2_inst_dec s :
    (∃ p, M.st_pc s = Cpos p ∧ operand prog p = Some (Z.of_nat (opcode_number SUBSTINSTANCE))) ∨
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
             op ≠ SUBSTINSTANCE).
  Proof using Type.
    case: (M.st_pc s) => [p|]; last by right.
    case E: (operand prog p) => [w|]; last by right=> op p' [<-]; rw E.
    case: (Z.eq_dec w (Z.of_nat (opcode_number SUBSTINSTANCE))) => Hw.
    - left. exists p. by subst w.
    - right=> op p' [<-] E'. rw E in E'. case: E' => Ew Eop. subst op. exact: Hw Ew.
  Qed.

  (** The stack of a check: L2's [SVal y :: sp'], L3's [w :: rest]. *)
  Lemma check_args {m} h sp stk accu a :
    Forall2 (repr_item m h) sp stk → repr_val m h accu a →
    ∀ y sp', sp = SVal y :: sp' →
    ∃ w rest, stk = w :: rest ∧ repr_val m h y w ∧ Forall2 (repr_item m h) sp' rest ∧
      ((∃ a' b', a = WInt a' ∧ w = WInt b') ∨
       ((M.is_imm accu && M.is_imm y) = false ∧ ¬ (is_long a ∧ is_long w))).
  Proof using Type.
    move=> Hst Ha y sp' Esp. subst sp.
    inversion Hst as [|? w ? rest Hy Hst']; subst.
    exists w, rest. do 3 (split; first done).
    case: a Ha => [a'|ba|ta|ca|ca|ba ka] Ha; case: w Hy {Hst} => [b'|bw|tw|cw|cw|bw kw] Hy; try by left; exists a', b'.
    all: right; split; last by case.
    all: case Ia: (M.is_imm accu); case Iy: (M.is_imm y) => //.
    all: have := imm_long _ _ _ Ha Ia; have := imm_long _ _ _ Hy Iy; done.
  Qed.

  (** [progress_pi] at one of the ten other operations: [hi_int_g],
      [hi_alloc_g] (a fresh block) or [hi_apply_g]. *)
  Lemma progress_pi_g {m} σ s o op pop p :
    repr_state m σ s → repr_gd m (st_heap σ) →
    M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
    PrimInt.prim_op_of_opcode_g op = Some pop →
    l2_instr_pi prog op p s →
    M.step prog gd s = Some o →
    ∃ s' op σ', o = M.Continue s' ∧ operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
      handler_pi prog acc_pc gdp op (Loop.fetched σ) σ'.
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Epc Hf Hpop _ Hstep.
    case: σ Hr Hgd => pc stk a e x h Hr Hgd.
    case: s Hr Hstep Epc => pc2 sp accu env extra sto Hr Hstep /= Epc. subst pc2.
    case: (Hr) => /= Hpc Hst Ha He Hx Hs. subst pc x.
    move: Hstep. rw /M.step; cbn [M.st_pc]. rw (decode_checkint63g _ _ _ _ Hf Hpop).
    case En: (M.fetch_count prog (p + 1)) => [n|] //; cbn beta iota. rw /M.exec -/M.exec.
    case Ep: M.pop_vals => [[ys sp']|] //.
    case: (M.pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app acc_pc fw _ _ _ _ Hst). rw Hl => Hys Hrest.
    have Hall : Forall2 (repr_val m h) (accu :: ys) (a :: take (PrimOps.prim_arity pop - 1) stk)
      by constructor.
    have Hlw := Forall2_length _ _ _ Hys. rw Hl in Hlw.
    case Ei: M.imm_ints => [xs|].
    (* immediates: [hi_int_g] or [hi_alloc_g] on a fresh block *)
    - case Er: PrimOps.prim_op_eval => [r|] // [<-].
      have Ew := imm_ints_words_inv _ _ _ _ Hall Ei.
      case: xs Ew {Ei Er} => [|i xs] // [Ea Ews]. subst a.
      set bs := map PrimInt.imm_of_int xs.
      have Hstk : stk = map WInt bs ++ drop (PrimOps.prim_arity pop - 1) stk by rw -Ews take_drop.
      have Hlb : length bs = (PrimOps.prim_arity pop - 1)%nat by rw -(length_map WInt) -Ews -Hlw.
      case Ew: (int63_exec_g pop (PrimInt.imm_of_int i :: bs)) => [n'|t ns].
      + eexists _, op, _. split; first done. split; first exact Hf. right; left.
        exact: hi_int_g Hpop Hlb Hstk Ew.
      + have [b Hb] := fresh_key h.
        eexists _, op, _. split; first done. split; first exact Hf. right; left.
        exact: hi_alloc_g Hpop Hlb Hstk Ew Hb.
    (* the call of the constant: [hi_apply_g] *)
    - case Eo: existsb => //.
      case Eg: (nth_error gd n) => [g|] //. case Ec: (M.code_val g) => [cp|] // [<-].
      have Hnl := imm_ints_not_long _ _ _ Hall Ei Eo.
      case: (Hgd) => Hgd0 _.
      have Hg : field (Vblock default_tag gd) n = Some g by [].
      case: (field_inv acc_pc fw _ _ _ _ _ Hgd0 Hg ltac:(by move=> ???))
        => bg [gbl [wf [Egdp [Hbg [Hwf Hrw]]]]].
      have [c Hc] : ∃ c, ∀ pc stk a e x, closure_code (St pc stk a e x h) wf = Some c
        by eapply code_val_inv'; eassumption.
      eexists _, op, _. split; first done. split; first exact Hf. right; left.
      apply: (hi_apply_g _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat n) bg gbl wf c
                (take (PrimOps.prim_arity pop - 1) stk) (drop (PrimOps.prim_arity pop - 1) stk) Hpop).
      + by rw -Hlw.
      + by rw take_drop.
      + move: Hnl => /= ->. exact: id.
      + exact: fetch_count_inv En.
      + lia.
      + exact: Egdp.
      + exact: Hbg.
      + exact: (repr_block_ordinary _ _ _ _ _ _ _ _ _ Hgd0 ltac:(by rw Egdp) Hbg).
      + by rw Nat2Z.id.
      + exact: Hc.
  Qed.

  Theorem progress_pi {m} σ s o :
    repr_state m σ s → repr_gd m (st_heap σ) →
    (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
       l2_instr_n prog gd na op p s ∧ l2_instr_pi prog op p s) →
    M.step prog gd s = Some o →
    match o with
    | M.Halt _ => final prog σ (st_accu σ)
    | M.Continue _ =>
        ∃ op σ', operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) ∧
          handler_pi prog acc_pc gdp op (Loop.fetched σ) σ'
    end.
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Hl Hstep.
    case: (l2_inst_dec s) => [[p [Epc Hf]]|Hnu].
    { have [s' [σ' [-> Hh]]] := progress_u prog gd acc_pc fw gdp prog_acc prog_int32 _ _ _ _ Hr Hgd Epc Hf Hstep.
      exists SUBSTINSTANCE, σ'. split; last by right; right.
      by have := rs_pc _ _ _ _ Hr; rw Epc /= => ->. }
    case: (l2_check_dec_g s) => [[op [pop [p [Epc [Hf Hpop]]]]]|Hng].
    { have [s' [op' [σ' [-> [Hop Hh]]]]] :=
        progress_pi_g _ _ _ _ _ _ Hr Hgd Epc Hf Hpop (proj2 (Hl _ _ Epc Hf)) Hstep.
      by exists op', σ'. }
    case: (l2_check_dec s) => [[op [pop [p [Epc [Hf Hpop]]]]]|Hn]; last first.
    { have Hp := progress_co prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd
                   (λ op p E1 E2, conj (proj1 (Hl op p E1 E2))
                      (l2_instr_pi_co _ _ _ (Hn op p E1 E2) (Hng op p E1 E2) (Hnu op p E1 E2)
                         (proj2 (Hl op p E1 E2)))) Hstep.
      destruct o as [s'|s']; last exact: Hp.
      case: Hp => op [σ' [Hop Hh]]. exists op, σ'. split; [exact Hop|left; exact Hh]. }
    case: σ Hr Hgd => pc stk a e x h Hr Hgd.
    clear Hng Hnu.
    case: s Hr Hl Hstep Epc => pc2 sp accu env extra sto Hr Hl Hstep /= Epc. subst pc2.
    case: (Hr) => /= Hpc Hst Ha He Hx Hs. subst pc x.
    move: Hstep. rw /M.step; cbn [M.st_pc]. rw (decode_checkint63 _ _ _ _ Hf Hpop).
    case En: (M.fetch_count prog (p + 1)) => [n|] //; cbn beta iota.
    case: sp Hst Hr Hl => [|[y|ra|?] sp'] Hst Hr Hl; [by cbn| |by cbn|by cbn].
    move=> Hex. have [s' ?] := exec_checkint63_cont _ _ _ _ _ Hex. subst o.
    have [w [rest [? [Hy [Hst' [[a' [b' [? ?]]]|[Hni Hnl]]]]]]] :=
      check_args _ _ _ _ _ Hst Ha _ _ eq_refl; subst stk.
    - subst a w. eexists op, _. split; first exact Hf. right; left.
      by apply: hi_int; first exact: Hpop.
    - case Ff: (M.is_opaque accu || M.is_opaque y).
      { move: Hex. by rw exec_checkint63_foreign. }
      move: Hex. rw exec_checkint63_apply //.
      case Eg: (nth_error gd n) => [g|] //. case Ec: (M.code_val g) => [cp|] // _.
      case: (Hgd) => Hgd0 _.
      have Hg : field (Vblock default_tag gd) n = Some g by [].
      case: (field_inv acc_pc fw _ _ _ _ _ Hgd0 Hg ltac:(by move=> ???))
        => bg [gbl [wf [Egdp [Hbg [Hwf Hrw]]]]].
      have [c Hc] : ∃ c, ∀ pc stk a e x, closure_code (St pc stk a e x h) wf = Some c
        by eapply code_val_inv'; eassumption.
      eexists op, _. split; first exact Hf. right; left.
      apply: (hi_apply _ _ _ _ _ _ _ _ _ _ _ (Z.of_nat n) bg gbl wf c w rest Hpop eq_refl Hnl).
      + exact: fetch_count_inv En.
      + lia.
      + exact: Egdp.
      + exact: Hbg.
      + exact: (repr_block_ordinary _ _ _ _ _ _ _ _ _ Hgd0 ltac:(by rw Egdp) Hbg).
      + by rw Nat2Z.id.
      + exact: Hc.
  Qed.

  (** The conditions of the C code on a check. *)
  Lemma progress_c_ok_i {m} σ s s' op pop :
    repr_state m σ s → operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    PrimInt.prim_op_of_opcode op = Some pop → l2_extra s → l2_noret s →
    M.step prog gd s = Some (M.Continue s') → c_ok_pi prog op (Loop.fetched σ).
  Proof using prog_acc prog_int32.
    case: σ => pc stk a e x h. case: s => pc2 sp accu env extra sto.
    move=> [/= Hpc Hst Ha He Hx Hs] Hop Hpop Hex [/= Hna Hny] Hstep. subst x.
    move: Hex; rw /l2_extra /= => Hex.
    split; first by case: op Hop Hpop => // _ _; split.
    split; last by move=> pg /=; rw (PrimInt.prim_op_of_opcode_disj _ _ Hpop).
    move=> _ /=.
    case: pc2 Hpc Hstep => [p|] /= Hpc Hstep; subst pc; last first.
    { move: Hop. rw prog_acc => -[E].
      have Eop : op = ACCUMULATE by apply: opcode_number_inj; apply: Nat2Z.inj; rw E.
      by subst op. }
    move: Hstep. rw /M.step; cbn [M.st_pc]. rw (decode_checkint63 _ _ _ _ Hop Hpop).
    case En: (M.fetch_count prog (p + 1)) => [n|] //; cbn beta iota.
    case: sp Hst Hny => [|[y|ra|?] sp'] Hst Hny; [by cbn| |by cbn|by cbn]. move=> Hexe.
    have Hnf : (M.is_opaque accu || M.is_opaque y) = false.
    { case Ff: (M.is_opaque accu || M.is_opaque y) => //. move: Hexe. by rw exec_checkint63_foreign. }
    have [Hra Hry] := check_args_not_ret acc_pc fw _ _ _ _ _ _ Ha Hst Hnf Hna Hny.
    have Hn := fetch_count_inv _ _ _ En.
    split; first (exists (Z.of_nat n); split; [done|]).
    { have := operand_int32 prog prog_int32 _ _ Hn. lia. }
    split; first lia.
    split; last by split.
    move=> E. subst stk. by inversion Hst.
  Qed.

  (** The conditions of the C code on one of the ten other operations. *)
  Lemma progress_c_ok_ig {m} σ s s' op pop :
    repr_state m σ s → operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
    PrimInt.prim_op_of_opcode_g op = Some pop → l2_extra s →
    l2_noret_g (PrimOps.prim_arity pop - 1) s →
    M.step prog gd s = Some (M.Continue s') → c_ok_pi prog op (Loop.fetched σ).
  Proof using prog_acc prog_int32.
    case: σ => pc stk a e x h. case: s => pc2 sp accu env extra sto.
    move=> [/= Hpc Hst Ha He Hx Hs] Hop Hpop Hex [/= Hna Hny] Hstep. subst x.
    move: Hex; rw /l2_extra /= => Hex.
    split; first by case: op Hop Hpop => // _ _; split.
    split; first by move=> [? E]; rw (PrimInt.prim_op_of_opcode_disj _ _ E) in Hpop.
    move=> pop' /=. rw Hpop => -[<-].
    case: pc2 Hpc Hstep => [p|] /= Hpc Hstep; subst pc; last first.
    { move: Hop. rw prog_acc => -[E].
      have Eop : op = ACCUMULATE by apply: opcode_number_inj; apply: Nat2Z.inj; rw E.
      by subst op. }
    move: Hstep. rw /M.step; cbn [M.st_pc]. rw (decode_checkint63g _ _ _ _ Hop Hpop).
    case En: (M.fetch_count prog (p + 1)) => [n|] //; cbn beta iota. rw /M.exec -/M.exec.
    case Ep: M.pop_vals => [[ys sp']|] //.
    case: (M.pop_vals_inv _ _ _ _ Ep) => ? Hl; subst sp.
    case: (repr_stack_app acc_pc fw _ _ _ _ Hst). rw Hl => Hys Hrest.
    move=> Hexe.
    (* no foreign value: the step is not stuck *)
    have Hnf : existsb M.is_opaque (accu :: ys) = false.
    { case Ei: M.imm_ints Hexe => [xs|]; first by move=> _; exact: M.imm_ints_opaque Ei.
      by case: existsb. }
    have Hn := fetch_count_inv _ _ _ En.
    split; first (exists (Z.of_nat n); split; [done|]).
    { have := operand_int32 prog prog_int32 _ _ Hn. lia. }
    split; first lia.
    move: Hnf => /= /orb_false_iff [Hoa Hoys].
    split.
    { have := Forall2_length _ _ _ Hys. rw length_take Hl. lia. }
    split.
    { apply: repr_val_not_ret Ha Hna _. move=> k E. by subst. }
    apply: vals_not_ret Hys Hoys _. move=> cp Hin. apply: (Hny cp).
    rw -Hl -(length_map SVal ys) take_app_length. exact: in_map Hin.
  Qed.

  (** ** The ghost capacity *)

  Lemma cap_run_pi_refine {m} x y s :
    rtc (cap_step_pi prog acc_pc gdp) x y → adopt_free prog (vm_step_pi prog acc_pc gdp) x.1 →
    repr_state m x.1 s → repr_gd m (st_heap x.1) → safe prog gd s → accu_ok prog gd s →
    ∃ s' m', cstar prog gd s x.2 s' y.2 ∧ repr_state m' y.1 s' ∧ repr_gd m' (st_heap y.1).
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hrtc. elim: Hrtc m s => {x y} [[σ c]|x y z Hxy _ IH] m s Hna Hr Hgd Hsafe Hacc.
    - exists s, m. split; [exact: cstar_refl|done].
    - have Hna' := adopt_free_step _ _ _ _ (cap_step_pi_vm_step _ _ _ _ _ Hxy) Hna.
      case: Hxy IH Hr Hgd Hna Hna' => [σ σ' op c Hop Hh|σ σ' c Hgc] IH /= Hr Hgd Hna Hna'.
      + have Hsf : step_pi prog acc_pc gdp σ σ' := ex_intro _ op (conj Hop Hh).
        case: (step_pi_refine_rel _ _ _ Hr Hgd Hsf (adopt_free_here _ _ _ Hna) (Hsafe s (M.star_refl _ _ _))
                 (Hacc s (M.star_refl _ _ _)))
          => s2 [m2 [Hs2 [Hr2 Hgd2]]].
        case: (IH m2 s2 Hna' Hr2 Hgd2 (safe_step _ _ _ _ Hsafe Hs2) (accu_ok_step _ _ _ _ Hacc Hs2))
          => s3 [m3 [Hcs [Hr3 Hgd3]]].
        exists s3, m3. split=> //. apply: (cstar_step _ _ _ _ s2) => //; first exact: M.step_sound.
        have E : l2_bump prog s s2 c =
                 check_bump op (default 0 (operand prog (st_pc σ + 1))) (length (st_stack σ))
                   (length (st_stack σ')) c.
        { have Hst := M.step_sound _ _ _ _ Hs2. move: Hst. rw /M.step /l2_bump.
          case Hd: M.decode => [[i p]|] // _.
          rw (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr)) (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr2)).
          exact: (proj1 (decode_repr prog acc_pc prog_acc _ _ _ _ _ _ _ _ (rs_pc _ _ _ _ Hr) Hop Hd)). }
        by rw E.
      + case: (gc_step_full_refine gd acc_pc fw gdp _ _ _ Hr Hgd Hgc) => m2 [_ [Hr2 Hgd2]].
        exact: IH Hna' Hr2 Hgd2 Hsafe Hacc.
  Qed.

  (** The opcode of a handler step is one of the loop. *)
  Lemma handler_pi_op op σ σ' : handler_pi prog acc_pc gdp op σ σ' → op ∈ loop_ops_pi.
  Proof using Type.
    rw /loop_ops_pi. case=> [Hh|[Hi|Hu]]; apply/elem_of_app.
    3: { right. apply/elem_of_app. right. rw (handler_u_op _ _ _ _ _ Hu). exact: list_elem_of_here. }
    - left. case: Hh => [Hf|Hz].
      + apply/elem_of_app. left. exact: Loop.handler_full_op Hf.
      + rw /LoopCofix.loop_ops_co /Loop.loop_ops. apply/elem_of_app.
        inversion Hz; subst;
          first [solve [left; repeat (first [apply list_elem_of_here | apply list_elem_of_further])]
                |solve [right; repeat (first [apply list_elem_of_here | apply list_elem_of_further])]].
    - right. apply/elem_of_app. left. rw /int63_ops.
      have Hs : is_Some (PrimInt.prim_op_of_opcode op) ∨ is_Some (PrimInt.prim_op_of_opcode_g op)
        by case: Hi => *; [left|left|right|right|right]; eexists; eassumption.
      case: op Hs {Hi} => Hs; try (exfalso; case: Hs => -[? E]; discriminate E);
        repeat (first [apply list_elem_of_here | apply list_elem_of_further]).
  Qed.

  (** ** The hypothesis of a loop with the handlers of primitive integers *)

  Theorem vm_safe_pi_of_l2 {m} cap σ0 s0 :
    repr_state m σ0 s0 → repr_gd m (st_heap σ0) → adopt_free prog (vm_step_pi prog acc_pc gdp) σ0 →
    safe prog gd s0 → stack_ok prog gd = true → inv (need_table prog) s0 cap →
    (∀ s, M.star prog gd s0 s → l2_ok_n prog gd na s) →
    (∀ s s', M.star prog gd s0 s → M.step_rel prog gd s (M.Continue s') → l2_pending s) →
    (∀ s, M.star prog gd s0 s → l2_pi_ok prog s) →
    accu_ok prog gd s0 →
    vm_safe_pi prog acc_pc gdp cap σ0.
  Proof using prog_acc prog_int32 gd_tailcall.
    rw vm_safe_pi_unseal /vm_safe_pi_def.
    move=> Hr Hgd Hna Hsafe Hstk Hinit Hok Hpend Hcok Hacc σ c Hrun Hb.
    have Hnaσ : no_adopt prog σ.
    { apply: Hna. exact: (rtc_congruence fst _ _ _ (cap_step_pi_vm_step prog acc_pc gdp) Hrun). }
    case: (cap_run_pi_refine (σ0, cap) (σ, c) s0 Hrun Hna Hr Hgd Hsafe Hacc) => /= s [ms [Hcs [Hrs Hgds]]].
    have Hs := cstar_star _ _ _ _ _ _ Hcs.
    have [Hcap Hpost] := stack_cap_run prog gd s0 cap s c Hstk Hinit (λ t Ht, proj1 (Hok t Ht)) Hcs.
    case: (Hok _ Hs) => _ Hl. have Hco := Hcok _ Hs.
    have [o /M.step_sound Ho] := Hsafe _ Hs.
    have Hlen := Forall2_length _ _ _ (rs_stack _ _ _ _ Hrs).
    split; first by clear -Hcap Hlen; move: Hcap; rw /margin; lia.
    (* the L2 step of a handler step *)
    have Href : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
        ∀ σ'', handler_pi prog acc_pc gdp op (Loop.fetched σ) σ'' →
        ∃ s'' m'', o = M.Continue s'' ∧ repr_state m'' σ'' s''.
    { move=> op Hop σ'' Hh.
      have Hsf : step_pi prog acc_pc gdp σ σ'' := ex_intro _ op (conj Hop Hh).
      case: (step_pi_refine _ _ _ _ Hrs Hgds Hsf Hnaσ Ho (Hacc _ Hs)) => s'' [m'' [Eo [Hr'' _]]].
      by exists s'', m''. }
    (* the capacity after the handler *)
    have Hnext : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) → op ≠ RESTART →
        ∀ σ'', handler_pi prog acc_pc gdp op (Loop.fetched σ) σ'' →
        ¬ grows op σ σ'' → (length σ''.(st_stack) + 6 ≤ c)%nat.
    { move=> op Hop Hne σ'' Hh Hnf.
      case: (Href _ Hop _ Hh) => s'' [m'' [Eo Hr'']]. subst o.
      move: Ho. rw /M.step. case Hd: M.decode => [[i p]|] // Hex.
      have Hi : i ≠ M.Irestart.
      { move=> Ei. apply: Hne.
        exact: (proj1 (proj2 (decode_repr prog acc_pc prog_acc _ _ _ _ _ 0%nat 0%nat 0%nat
                                (rs_pc _ _ _ _ Hrs) Hop Hd)) Ei). }
      have Hfc : is_force i (length (M.st_sp s)) (length (M.st_sp s'')) = false.
      { case Ef: is_force => //. exfalso. apply: Hnf. left. split.
        - exact: (proj2 (proj2 (decode_repr prog acc_pc prog_acc _ _ _ _ _ _ _ 0%nat
                                  (rs_pc _ _ _ _ Hrs) Hop Hd)) Ef).
        - rw -Hlen -(Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')).
          move: Ef. rw /is_force. case: i {Hd Hex Hi} => //= *; by apply/Nat.ltb_lt. }
      have := Hpost _ _ _ Hd Hex Hi Hfc. rw (Forall2_length _ _ _ (rs_stack _ _ _ _ Hr'')) /margin. lia. }
    (* the pc after the handler: the next L2 state is safe *)
    have Hpcn : ∀ op, operand prog (st_pc σ) = Some (Z.of_nat (opcode_number op)) →
        ∀ σ'', handler_pi prog acc_pc gdp op (Loop.fetched σ) σ'' →
        0 ≤ st_pc σ'' ∧ (Z.to_nat (st_pc σ'') < length prog)%nat.
    { move=> op Hop σ'' Hh.
      case: (Href _ Hop _ Hh) => s'' [m'' [Eo Hr'']]. subst o.
      have Hs'' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                 (M.star_refl _ _ _)).
      case: (Hsafe _ Hs'') => o'' /M.step_sound. rw /M.step.
      have := rs_pc _ _ _ _ Hr''. case: (M.st_pc s'') => [q|] /= -> Hd.
      - move: Hd. rw /M.decode /M.fetch. case: Z.ltb_spec => Hq //=.
        case E: nth_error => [w|] //= _. split; first lia. apply/nth_error_Some. by rw E.
      - case: (operand_inv _ _ _ prog_acc) => ? Hla. split; [done|exact: lookup_lt_Some Hla]. }
    have Hprog := progress_pi _ _ _ Hrs Hgds (λ op p E1 E2, conj (Hl op p E1 E2) (Hco op p E1 E2)) Ho.
    clear Href Hnaσ.
    case: o Ho Hprog => s' Ho /=; last by left.
    have Hpd := Hpend _ _ Hs (M.step_complete _ _ _ _ Ho).
    move=> [op [σ' [Hop Hh]]]. right. exists op, σ'.
    split; first exact: handler_pi_op Hh.
    split; first exact Hop. split; first exact Hh.
    have Hpc := rs_pc _ _ _ _ Hrs.
    split; last split; last (split; [exact: Hnext Hop | exact: Hpcn Hop]).
    - have Hnx : ∃ o', M.step prog gd s' = Some o'.
      { have Hs' := M.star_trans _ _ _ _ _ Hs (M.star_step _ _ _ _ _ (M.step_complete _ _ _ _ Ho)
                                                  (M.star_refl _ _ _)).
        case: (Hsafe _ Hs') => o' /M.step_sound Ho'. by exists o'. }
      case Epc: (M.st_pc s) Hpc => [p|] /= Hpc; last first.
      { have Eop : op = ACCUMULATE.
        { move: Hop. rw Hpc prog_acc => -[E]. apply: opcode_number_inj. apply: Nat2Z.inj. by rw E. }
        subst op. split; first by split. split; [by move=> [? E] | by move=> ? E]. }
      have Hx : l2_extra s.
      { have := Hpd _ Epc. have := Types.stack_max_tagged. rw /l2_extra. move: Hcap Hb. rw /margin. lia. }
      case Epop: (PrimInt.prim_op_of_opcode op) => [pop|].
      + apply: (progress_c_ok_i _ _ _ _ _ Hrs Hop Epop Hx _ Ho).
        have := Hco op _ Epc. rw -Hpc => /(_ Hop). rw /l2_instr_pi Epop. by case.
      + case Epg: (PrimInt.prim_op_of_opcode_g op) => [pg|].
        { apply: (progress_c_ok_ig _ _ _ _ _ Hrs Hop Epg Hx _ Ho).
          have := Hco op _ Epc. rw -Hpc => /(_ Hop). rw /l2_instr_pi Epop Epg. by case. }
        case: (Nat.eq_dec (opcode_number op) (opcode_number SUBSTINSTANCE)) => Eu.
        { rw (opcode_number_inj _ _ Eu). exact: c_ok_pi_inst. }
        have Hu : op ≠ SUBSTINSTANCE by move=> E; apply: Eu; rw E.
        split; last (split; [by move=> [? E]; rw Epop in E | by move=> ? E; rw Epg in E]).
        apply: (progress_c_ok_co prog gd acc_pc fw prog_acc prog_int32 _ _ _ _ Hrs Hop _ Hx Ho Hnx).
        move=> p' Hp'. have ? : p' = p by congruence. subst p'. rw Hpc in Hop.
        split; [exact: Hl _ _ Epc Hop | exact: l2_instr_pi_co _ _ _ Epop Epg Hu (Hco _ _ Epc Hop)].
    - move=> ? nf Hnf. subst op.
      case Epc: (M.st_pc s) Hpc => [p|] /= Hpc; last first.
      { move: Hop. rw Hpc prog_acc => -[E].
        vm_compute in E. discriminate E. }
      move: Ho. rw /M.step. case Hd: M.decode => [[i p']|] // _.
      have [nvars [start [typlbls [lbls [Ei Hll]]]]] :
        ∃ nvars start typlbls lbls, i = M.Iclosurecofix nvars start typlbls lbls ∧
          length lbls = Z.to_nat nf.
      { move: Hd. rw Epc /M.decode; cbn beta iota. rw fetch_operand -Hpc Hop; cbn beta iota.
        rw M.opcode_of_word_number; cbn beta iota zeta.
        case Enf: M.fetch_count => [nfn|] //; cbn beta iota zeta.
        case: M.fetch_count => [nvn|] //; cbn beta iota zeta.
        case: M.fetch_count => [stn|] //; cbn beta iota zeta.
        case: M.fetch_labels => [typl|] //; cbn beta iota zeta.
        case El2: M.fetch_labels => [lbls|] //; cbn beta iota zeta.
        move=> [<- _]. eexists _, _, _, _. split; first reflexivity.
        have [-> _] := fetch_labels_lbls _ _ _ _ _ El2. rw length_fmap length_seq.
        have := fetch_count_inv _ _ _ Enf. rw Hnf => -[->]. by rw Nat2Z.id. }
      subst i.
      have := stack_cap_closurecofix prog gd s0 cap s c _ _ _ _ _ Hstk Hinit
                (λ t Ht, proj1 (Hok t Ht)) Hcs Hd.
      rw Hll Hlen /margin. lia.
  Qed.
End sim_int63.
