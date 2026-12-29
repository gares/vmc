(** * Loading: the initial memory state exists, and so does its run

    The theorems of this directory start from an L3 state that represents
    an L2 state ([repr_state], [repr_gd]) and from a run of the L3 machine.
    This file builds both, for a concrete program:

    - [load_mem] computes, for global data and a closure environment that
      are plain values ([plain]: no cofixpoint cell, sensible infix
      indices), a heap, the roots [rocq_global_data] and [rocq_atom_tbl]
      and an L3 state; [load_state] proves that this state represents the
      initial L2 state, with no cell ([no_cells]). Each value is laid out in
      new blocks ([alloc_val]); nothing is shared, which the representation
      relation does not see. The atom table comes first, so that its blocks
      do not depend on the program;
    - [l3_run_of_l2]: if L2 halts from a represented state, the L3 machine
      with primitive arrays ([ModelParrayStep.vm_step_pa]) has a run to a
      [final] state that represents the halting one, given the adoption
      invariant along its runs ([ModelParrayStep.adopt_inv]). L2 is
      deterministic, each of its steps is matched by an L3 handler step
      ([SafeParray.progress_pa]), and that step leads to a state that
      represents the next L2 state ([SimParray.step_pa_refine]).
      This needs neither the ghost stack capacity of [vm_safe_pa] nor its
      bound [stack_max]: the L3 machine has an unbounded stack. The run
      built here has no collection;
    - [run_check]: runs L2 and decides, at every state of the run, the
      conditions that the two lemmas above ask for and that L2 does not
      check ([l2_instr], [SafeParray.l2_instr_pa], [accu_at]); it refuses
      the instructions of primitive integers. At a call of an operation on
      arrays it checks the tested arguments ([ccall_okb]); the L3 step of
      the call may return any word that the specification of the callback
      allows (a fresh handle), and [SimParray.step_pa_refine] relates it
      to the L2 result;
    - [load_mem_run]: the whole, from two computations, [load_check] and
      [run_check], given the adoption invariant on the runs of the loaded
      state; [load_run] is the same for some loaded state of code without
      literals. Test/LoadTest.v applies it to compiled programs whose
      global data hold a fixpoint; Main/VmRan.v puts it in the shape of
      the hypotheses of the top theorem.

    The foreign words [fw k] of the values that are loaded are integers
    here: OCaml data that the VM never inspects, for which no block is
    needed. The other foreign words are free (Main/VmCheck.v gives names to
    the blocks [RelKey n] of the atom table). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap relations.
From VMC.Machine Require Import Opcodes Values.
From VMC.Machine Require Machine CodeBound Dyn.
From VMC.Machine Require Import PrimArray.
From VMC.Spec Require Import ArrOps.
From VMC.Repr Require Import Model ModelCofix ModelInt63 ParrayWords.
From VMC.Repr Require Loop.
From VMC.Util Require Import StdppLists.
From VMC.Repr Require Import ModelParrayStep.
From VMC.Refine Require Import Repr Sim SimSwitch SimCofix Progress SafeCofix SimInt63 SimParray SafeParray Exec.
Local Open Scope Z_scope.

(** ** Values that can be laid out in a heap without cells *)

Section load.
  Context (acc_pc : Z) (fw : nat → word).

  (** Every value but the cofixpoint cells [Vref] (their blocks are given by
      a store), the pointers [Vinfix cps env i] past the last function of
      the block or into a block of [2 ^ 31] functions or more, the OCaml data whose word is not an integer, and the blocks of a tag [parray_tag] or more (a loaded block must be an ordinary block of the memory model, [ordinary_block]). *)
  Fixpoint plain (v : value) : bool :=
    match v with
    | Vblock t fs => (t <? parray_tag) && forallb plain fs
    | Vclos _ _ env => forallb plain env
    | Vinfix cps env i => (i <? length cps)%nat && (Z.of_nat (length cps) <? 2 ^ 31) && forallb plain env
    | Vforeign k => match fw k with WInt _ => true | _ => false end
    | Vref _ => false
    | Vint _ | Vcode _ | Vretaddr _ | Vcodes _ | Vextra _ => true
    | Varray es d => forallb plain es && plain d
    | Vcamlprim _ => true
    end.

  Lemma plain_rel_atoms N : forallb plain (map rel_atom (seq 0 N)) = true.
  Proof using Type. by elim: (seq 0 N). Qed.

  (** ** The layout *)

  Definition cp_word (cp : codeptr) : Z := match cp with Cpos p => p | Caccumulate => acc_pc end.

  (** [f] on each value of a list, from left to right. *)
  Definition alloc_list (f : value → gmap blk block → gmap blk block * word) :=
    fix go (vs : list value) (h : gmap blk block) : gmap blk block * list word :=
      match vs with
      | [] => (h, [])
      | v :: vs => let '(h1, w) := f v h in let '(h2, ws) := go vs h1 in (h2, w :: ws)
      end.

  (** The heap [h] with the value [v] laid out in new blocks, and the word
      of [v]. *)
  Fixpoint alloc_val (v : value) (h : gmap blk block) : gmap blk block * word :=
    match v with
    | Vint n => (h, WInt (imm_of_int n))
    | Vblock t fs =>
        let r := alloc_list alloc_val fs h in
        (<[next r.1 := Block t r.2]> r.1, WPtr (next r.1))
    | Vclos cp info env =>
        let r := alloc_list alloc_val env h in
        (<[next r.1 := Block Closure_tag (WCode (cp_word cp) :: WInt (imm_of_int (int_of_imm info)) :: r.2)]> r.1,
         WPtr (next r.1))
    | Vcode cp => (<[next h := Block abstract_tag [WCode (cp_word cp)]]> h, WPtr (next h))
    | Vretaddr cp => (h, WRet (cp_word cp))
    | Vforeign k => (h, fw k)
    | Vinfix cps env i =>
        let r := alloc_list alloc_val env h in
        (<[next r.1 := Block Closure_tag (rec_funs (cp_word <$> cps) ++ r.2)]> r.1,
         ptr_word (next r.1) (3 * Z.of_nat i))
    | Vcodes cps => (<[next h := Block abstract_tag (WCode <$> (cp_word <$> cps))]> h, WPtr (next h))
    | Vref _ => (h, WInt 0)
    | Vextra n => (h, WInt (Z.of_nat n))
    (* an array of the global data, a constant of the program: the block
       of [parray_tag] that the memory model reads as a handle (the C side
       reads it as [parray_at]: an assumption on the global data that the
       OCaml side hands to the VM) *)
    | Varray es d =>
        let r := alloc_list alloc_val es h in
        let '(h2, wd) := alloc_val d r.1 in
        (<[next h2 := Block parray_tag (wd :: r.2)]> h2, WPtr (next h2))
    (* the closure of [Vmvalues.parray_*], a block of [camlprim_tag] *)
    | Vcamlprim op => (<[next h := Block camlprim_tag [WInt (Z.of_nat (arr_index op))]]> h, WPtr (next h))
    end.

  Local Abbreviation repr_val := (repr_val acc_pc fw no_cells).

  Definition allocs (v : value) : Prop :=
    ∀ h, h ⊆ (alloc_val v h).1 ∧ repr_val (alloc_val v h).1 v (alloc_val v h).2.

  Lemma alloc_list_ok vs : Forall allocs vs →
    ∀ h, h ⊆ (alloc_list alloc_val vs h).1 ∧
      Forall2 (repr_val (alloc_list alloc_val vs h).1) vs (alloc_list alloc_val vs h).2.
  Proof using Type.
    elim=> {vs} [|v vs Hv _ IH] h //=.
    case: (alloc_val v h) (Hv h) => h1 w /= [H1 Hw].
    case: (alloc_list _ vs h1) (IH h1) => h2 ws /= [H2 Hws].
    split; first by transitivity h1.
    constructor=> //. exact: repr_val_weaken H2 Hw.
  Qed.

  Lemma allocs_fields vs : list_all value (λ v, plain v = true → allocs v) vs →
    forallb plain vs = true → Forall allocs vs.
  Proof using Type.
    elim=> {vs} [|v Hv vs _ IH] /=; first by constructor.
    move/andb_prop=> [/Hv H /IH Hs]. by constructor.
  Qed.

  Lemma repr_cp_word cp : repr_cp acc_pc cp (cp_word cp).
  Proof using Type. by case: cp. Qed.

  Lemma repr_cp_words cps : Forall2 (repr_cp acc_pc) cps (cp_word <$> cps).
  Proof using Type. elim: cps => [|cp cps IH] /=; constructor=> //. exact: repr_cp_word. Qed.

  Lemma next_subseteq h bl : h ⊆ <[next h := bl]> h.
  Proof using Type. apply: insert_subseteq. exact: next_fresh. Qed.

  Lemma alloc_val_ok v : plain v = true → allocs v.
  Proof using Type.
    (* the words of the fields, and the new block on top of them *)
    have Hl vs : list_all value (λ v, plain v = true → allocs v) vs → forallb plain vs = true →
      ∀ h bl, h ⊆ <[next (alloc_list alloc_val vs h).1 := bl]> (alloc_list alloc_val vs h).1 ∧
        Forall2 (repr_val (<[next (alloc_list alloc_val vs h).1 := bl]> (alloc_list alloc_val vs h).1))
          vs (alloc_list alloc_val vs h).2.
    { move=> H Hp h bl. have [Hs Hws] := alloc_list_ok _ (allocs_fields _ H Hp) h.
      have Hn := next_subseteq (alloc_list alloc_val vs h).1 bl.
      split; first by transitivity (alloc_list alloc_val vs h).1. exact: repr_vals_weaken Hn Hws. }
    elim/value_ind: v => [n|t fs IH|cp info env IH|cp|cp|k|cps env IH i|cps|l|n|es IHes d IHd|op] /= Hp h.
    - split=> //. exact: RInt.
    - move: Hp => /andb_prop [/Z.ltb_lt Ht Hp].
      have [Hs Hws] := Hl _ IH Hp h (Block t (alloc_list alloc_val fs h).2). split=> //.
      apply: RBlock; [exact: lookup_insert_eq|exact: Ht|exact: Hws|exact: not_cell_empty].
    - have [Hs Hws] := Hl _ IH Hp h
        (Block Closure_tag (WCode (cp_word cp) :: WInt (imm_of_int (int_of_imm info)) ::
           (alloc_list alloc_val env h).2)). split=> //.
      apply: RClos; [exact: lookup_insert_eq|exact: repr_cp_word|exact: Hws|exact: not_cell_empty].
    - split; first exact: next_subseteq.
      apply: RCode; [exact: lookup_insert_eq|exact: repr_cp_word|exact: not_cell_empty].
    - split=> //. apply: RRetaddr. exact: repr_cp_word.
    - split=> //. apply: RForeign. by case: (fw k) Hp.
    - move: Hp => /andb_prop [/andb_prop [/Nat.ltb_lt Hi /Z.ltb_lt Hlen] Henv].
      have [Hs Hws] := Hl _ IH Henv h
        (Block Closure_tag (rec_funs (cp_word <$> cps) ++ (alloc_list alloc_val env h).2)). split=> //.
      apply: RInfix; [exact: lookup_insert_eq|exact: repr_cp_words|exact: Hws|exact: Hi|exact: Hlen|exact: not_cell_empty].
    - split; first exact: next_subseteq.
      apply: RCodes; [exact: lookup_insert_eq|exact: repr_cp_words|exact: not_cell_empty].
    - done.
    - split=> //. exact: RExtra.
    - move: Hp => /andb_prop [Hpe Hpd].
      have [Hs1 Hws] := alloc_list_ok _ (allocs_fields _ IHes Hpe) h.
      case E: (alloc_val d (alloc_list alloc_val es h).1) (IHd Hpd (alloc_list alloc_val es h).1)
        => [h2 wd] /= [Hs2 Hwd].
      rw E /=.
      have Hn := next_subseteq h2 (Block parray_tag (wd :: (alloc_list alloc_val es h).2)).
      split; first by etransitivity; [exact: Hs1|etransitivity; [exact: Hs2|exact: Hn]].
      apply: RArray; [exact: lookup_insert_eq| |exact: repr_val_weaken Hn Hwd|exact: not_cell_empty].
      apply: repr_vals_weaken Hn _. exact: repr_vals_weaken Hs2 Hws.
    - split; first exact: next_subseteq.
      apply: RCamlprim; [exact: lookup_insert_eq|exact: not_cell_empty].
  Qed.

  (** [rocq_atom_tbl] with [N] entries ([repr_atbl] says that there is
      some number of entries). MAKEACCU [n], which only the re-entries of
      the conversion test run, needs [n < N]. *)
  Definition atbl_size (gdp : iroots) (N : nat) (h : gmap blk block) : Prop :=
    repr_val h (Vblock default_tag (map rel_atom (seq 0 N))) (ir_atoms gdp).

  (** The initial state for the global data [gd], an atom table of [N]
      entries and the closure environment [envv]: position 0, an empty
      stack. The atom table is the first value laid out: the entry [n] is
      the block [2 n + 2] and its payload [RelKey n] the block [2 n + 1]. *)
  Definition load_mem (gd : list value) (N : nat) (envv : value) : iroots * state :=
    let '(h1, wa) := alloc_val (Vblock default_tag (map rel_atom (seq 0 N))) ∅ in
    let '(h2, wg) := alloc_val (Vblock default_tag gd) h1 in
    let '(h3, we) := alloc_val envv h2 in
    (IRoots wg wa, St 0 [] (WInt 0) we 0 h3).

  Theorem load_state gd N envv gdp σ0 :
    forallb plain gd = true → plain envv = true → load_mem gd N envv = (gdp, σ0) →
    repr_state acc_pc fw no_cells σ0 (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) ∧
    repr_gd gd acc_pc fw gdp no_cells (st_heap σ0) ∧ atbl_size gdp N (st_heap σ0).
  Proof using Type.
    move=> Hgd He. rw /load_mem.
    case E1: (alloc_val _ ∅) => [h1 wa]. case E2: (alloc_val _ h1) => [h2 wg].
    case E3: (alloc_val _ h2) => [h3 we] [<- <-].
    have [] := alloc_val_ok (Vblock default_tag (map rel_atom (seq 0 N))) (plain_rel_atoms N) ∅.
    rw {}E1 => /= H1 Ha.
    have [] := alloc_val_ok (Vblock default_tag gd) Hgd h1. rw {}E2 => /= H2 Hg.
    have [] := alloc_val_ok envv He h2. rw {}E3 => /= H3 Hwe.
    have {}Ha : repr_val h3 (Vblock default_tag (map rel_atom (seq 0 N))) wa.
    { apply: repr_val_weaken Ha. by transitivity h2. }
    split; last by split=> //; split; [exact: repr_val_weaken Hg|exists N; split; [lia|]].
    by split=> //=; constructor.
  Qed.
End load.

(** ** The run *)

(** The conditions of [progress_pa] and [step_pa_refine] on an L2 state
    that L2 does not check. *)
Definition run_side (prog : M.code) (gd : list value) (s : M.state) : Prop :=
  (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
     l2_instr prog gd op p s) ∧
  (∀ op p, M.st_pc s = Cpos p → operand prog p = Some (Z.of_nat (opcode_number op)) →
     l2_instr_pa prog op p s) ∧
  accu_at prog s.

Section run.
  Context (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (gdp : iroots).
  Hypothesis prog_acc : operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)).
  Hypothesis prog_int32 : Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog.
  Hypothesis gd_tailcall : ∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k).

  (** The L3 run of a halting L2 run, on the machine with arrays, along
      which the adoption invariant holds ([Hinv]). For compiled code the
      premise on the states of the run is [Safe.l2_ok], [SafeParray.l2_pa_ok]
      and [Sim.accu_ok]; on a concrete program [run_check] below decides
      it. *)
  Theorem l3_run_of_l2 {m} σ0 s0 s' :
    repr_state acc_pc fw m σ0 s0 → repr_gd gd acc_pc fw gdp m (st_heap σ0) →
    M.star prog gd s0 s' → M.step_rel prog gd s' (M.Halt s') →
    (∀ s, M.star prog gd s0 s → run_side prog gd s) →
    (∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ) →
    ∃ σ1 r m', rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ1 ∧ final prog σ1 r ∧
      repr_val acc_pc fw m' (st_heap σ1) (M.st_accu s') r ∧
      repr_state acc_pc fw m' σ1 s' ∧ repr_gd gd acc_pc fw gdp m' (st_heap σ1).
  Proof using prog_acc prog_int32 gd_tailcall.
    move=> Hr Hgd Hst Hhalt.
    elim: Hst m σ0 Hr Hgd Hhalt => {s0 s'} [s|s1 s2 s3 H12 _ IH] m σ Hr Hgd Hhalt Hok Hinv.
    - have [Hl [Hco _]] := Hok s (M.star_refl _ _ _).
      exists σ, (st_accu σ), m. split; first exact: rtc_refl.
      split; last by split; [exact: rs_accu Hr|].
      exact: (progress_pa prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd
                (Hinv _ (rtc_refl _ _)) (λ op p E1 E2, conj (Hl op p E1 E2) (Hco op p E1 E2))
                (M.step_sound _ _ _ _ Hhalt)).
    - have [Hl [Hco Hat]] := Hok s1 (M.star_refl _ _ _).
      have Hstep := M.step_sound _ _ _ _ H12.
      have [op [σ' [Hop Hh]]] :=
        progress_pa prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ Hr Hgd
          (Hinv _ (rtc_refl _ _)) (λ op p E1 E2, conj (Hl op p E1 E2) (Hco op p E1 E2)) Hstep.
      have Hs : step_pa prog (M.clit prog) acc_pc gdp σ σ' := ex_intro _ op (conj Hop Hh).
      have [t [m2 [[?] [Hr2 Hgd2]]]] :=
        step_pa_refine prog gd acc_pc fw gdp prog_acc prog_int32 gd_tailcall _ _ _ _ Hr Hgd Hs Hstep Hat.
      subst t.
      have Hss : vm_step_pa prog (M.clit prog) acc_pc gdp σ σ' by left.
      have [σ1 [r [m' [Hrun H]]]] :=
        IH m2 σ' Hr2 Hgd2 Hhalt (λ t Ht, Hok t (M.star_step _ _ _ _ _ H12 Ht))
          (λ σ'' H, Hinv σ'' (rtc_l _ _ _ _ Hss H)).
      exists σ1, r, m'. split=> //. exact: rtc_l Hrun.
  Qed.
End run.

(** ** Deciding the conditions on a run *)

(** The test on an operand, when it is there. *)
Definition opb (prog : M.code) (q : Z) (f : Z → bool) : bool :=
  match M.fetch prog q with Some w => f w | None => true end.

Definition in_code (prog : M.code) (q : Z) : bool :=
  (0 <=? q) && (q <=? Z.of_nat (length prog)).

Definition not_infix (v : value) : bool := match v with Vinfix _ _ _ => false | _ => true end.
Definition not_static (v : value) : bool := match v with Vblock _ [] => false | _ => true end.
Definition byte_tag (v : value) : bool :=
  match tag_of v with Some t => (0 <=? t) && (t <? 256) | None => true end.
Definition atom_okb (s : M.state) : bool :=
  match sfield (M.st_store s) (M.st_accu s) 2 with
  | Some atom => not_static atom && not_infix atom && byte_tag atom
  | None => true
  end.

(** The recursive argument of GRABREC. *)
Definition rec_argb (v : value) : bool :=
  match v with
  | Vint _ | Vclos _ _ _ => true
  | Vblock t (_ :: _) => (0 <=? t) && (t <? 256)
  | _ => false
  end.

(** Decides [l2_instr] and [l2_instr_co], in two parts: [l2_statb]
    depends on the code and the position [p] of the opcode [op] only,
    [l2_dynb] and [l2_codynb] on the state, and on the code through the
    operand [arg] at [p + 1] only. *)
Definition l2_statb (prog : M.code) (gd : list value) (op : opcode) (p : Z) : bool :=
  let pc := p + 1 in
  match op with
  | SWITCH | CONSTINT | PUSHCONSTINT | ENSURESTACKCAPACITY => opb prog pc (λ n, 0 <=? n)
  | PUSHFIELDS | PUSHACC => opb prog pc (λ n, 1 <=? n)
  | GRAB => 2 <=? pc
  | CLOSURE => opb prog pc (λ nv, opb prog (pc + 1) (λ ofs,
      (2 + nv <? 2 ^ 31) && in_code prog (pc + 1 + ofs)))
  | PUSH_RETADDR => opb prog pc (λ ofs, in_code prog (pc + ofs))
  | ENVACC | PUSHENVACC => opb prog pc (λ n, 2 + n <? 2 ^ 31)
  | PUSHACCMANY => opb prog pc (λ fi, opb prog (pc + 1) (λ sz, fi + sz <=? 2 ^ 31))
  | PUSHENVACCMANY => opb prog pc (λ fi, opb prog (pc + 1) (λ sz, fi + sz + 2 <=? 2 ^ 31))
  | MAKESWITCHBLOCK =>
      opb prog pc (λ tofs, opb prog (pc + 1) (λ sofs, opb prog (pc + 3) (λ sz,
        in_code prog (pc + tofs) && in_code prog (pc + 1 + sofs) && (sz + 5 <=? 2 ^ 31)))) &&
      match M.fetch_count prog (pc + 2) with
      | Some an => match nth_error gd an with Some a => not_infix a | None => true end
      | None => true
      end
  | CLOSUREREC =>
      opb prog pc (λ nf, opb prog (pc + 1) (λ nv,
        (nf * 3 + nv <? 2 ^ 31) &&
        forallb (λ j, in_code prog (lbl_at prog (pc + 3) j) && in_code prog (lbl_at prog (pc + 3 + nf) j))
          (seq 0 (Z.to_nat nf))))
  | GRABREC =>
      (2 <=? pc) && (pc + 2 <=? Z.of_nat (length prog)) && opb prog pc (λ rp, rp + 3 <? 2 ^ 31)
  | OFFSETCLOSURE | PUSHOFFSETCLOSURE => opb prog pc (λ n, 3 * n <? 2 ^ 31)
  | MAKEACCU => false
  | CLOSURECOFIX =>
      opb prog pc (λ nf, opb prog (pc + 1) (λ nv,
        (nf + nv + 3 <? 2 ^ 31) &&
        forallb (λ j, in_code prog (lbl_at prog (pc + 3) j) && in_code prog (lbl_at prog (pc + 3 + nf) j))
          (seq 0 (Z.to_nat nf))))
  | CHECKADDINT63 | CHECKSUBINT63 | CHECKMULINT63 | CHECKDIVINT63 | CHECKMODINT63 | CHECKDIVSINT63
  | CHECKMODSINT63 | CHECKLXORINT63 | CHECKLORINT63 | CHECKLANDINT63 | CHECKLSLINT63 | CHECKLSRINT63
  | CHECKASRINT63 | CHECKEQINT63 | CHECKLTINT63 | CHECKLEINT63 | CHECKLTSINT63 | CHECKLESINT63
  | CHECKCOMPAREINT63 | CHECKCOMPARESINT63 | CHECKADDCINT63 | CHECKSUBCINT63 | CHECKADDCARRYCINT63
  | CHECKSUBCARRYCINT63 | CHECKMULCINT63 | CHECKDIVEUCLINT63 | CHECKDIV21INT63 | CHECKHEAD0INT63
  | CHECKTAIL0INT63 | CHECKADDMULDIVINT63 => false
  | _ => true
  end.

Definition l2_dynb (op : opcode) (arg : option Z) (s : M.state) : bool :=
  match op with
  | SWITCH => not_static (M.st_accu s)
  | PUSHFIELDS | GETFIELD0 | GETFIELD1 | GETFIELD => not_infix (M.st_accu s)
  | RESTART =>
      match M.st_env s with
      | Vclos _ _ fvs => Z.of_nat (length fvs) + 2 <=? 2 ^ 31
      | _ => true
      end
  | MAKESWITCHBLOCK => atom_okb s && not_infix (M.st_accu s)
  | GRABREC =>
      match field (M.st_env s) 1 with
      | Some (Vint ofs) => (- 2 ^ 31 + 2 <=? imm_of_int ofs) && (imm_of_int ofs <? 2 ^ 31)
      | _ => true
      end &&
      match arg with
      | Some rp =>
          if (0 <=? rp) && (rp <=? Z.of_nat (M.st_extra s)) then
            match M.nth_val (M.st_sp s) (Z.to_nat rp) with Some v => rec_argb v | None => true end
          else true
      | None => true
      end
  | PROJ =>
      (if M.is_accu (M.st_accu s) then atom_okb s else true) &&
      not_infix (M.st_accu s) && byte_tag (M.st_accu s)
  | _ => true
  end.

Lemma opb_ok (prog : M.code) q f n : opb prog q f = true → operand prog q = Some n → f n = true.
Proof. rw /opb fetch_operand. by move=> + E; rw E. Qed.

Lemma in_code_ok (prog : M.code) q : in_code prog q = true → 0 ≤ q ≤ Z.of_nat (length prog).
Proof. by rw /in_code => /andb_prop [/Z.leb_le ? /Z.leb_le ?]. Qed.

Lemma not_infix_ok v : not_infix v = true → ∀ cps env i, v ≠ Vinfix cps env i.
Proof. by case: v. Qed.

Lemma not_static_ok v : not_static v = true → ∀ t, v ≠ Vblock t [].
Proof. by case: v => // t [|]. Qed.

Lemma byte_tag_ok v : byte_tag v = true → ∀ t, tag_of v = Some t → 0 ≤ t < 256.
Proof. rw /byte_tag => + t E. by rw E => /andb_prop [/Z.leb_le ? /Z.ltb_lt ?]. Qed.

Lemma atom_okb_ok s : atom_okb s = true →
  ∀ atom, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
    (∀ t, atom ≠ Vblock t []) ∧ (∀ cps env i, atom ≠ Vinfix cps env i) ∧
    ∀ t, tag_of atom = Some t → 0 ≤ t < 256.
Proof.
  rw /atom_okb => + atom E. rw E => /andb_prop [/andb_prop [H1 H2] H3].
  split; [exact: not_static_ok|split; [exact: not_infix_ok|exact: byte_tag_ok]].
Qed.

Lemma l2_instrb_ok (prog : M.code) gd op p s :
  l2_statb prog gd op p = true → l2_dynb op (M.fetch prog (p + 1)) s = true →
  l2_instr prog gd op p s.
Proof.
  (* an operand known by [E] in a test [H] *)
  have Hop q f n : operand prog q = Some n → opb prog q f = true → f n = true.
  { move=> E H. exact: opb_ok H E. }
  case: op => //=; rw /l2_statb /l2_dynb; cbv zeta.
  all: try by move=> H _ n /Hop /(_ H) /Z.leb_le.
  all: try by move=> H _ n /Hop /(_ H) /Z.ltb_lt.
  all: try by move=> H _ n /Hop /(_ H) /in_code_ok.
  all: try by move=> _; exact: not_infix_ok.
  all: try by move/Z.leb_le.
  all: try by move=> H _ a b /Hop Ea /Hop Eb; move: (Ea _ H) => /Eb /Z.leb_le.
  - (* RESTART *) by move=> _ + cp info fvs E; rw E => /Z.leb_le.
  - (* GRABREC *)
    move=> /andb_prop [/andb_prop [/Z.leb_le H1 /Z.leb_le H2] H3] /andb_prop [H4 H5].
    split; [done|split; [done|split; [by move=> rp /Hop /(_ H3) /Z.ltb_lt|split]]].
    + move=> ofs E. move: H4. by rw E => /andb_prop [/Z.leb_le ? /Z.ltb_lt ?].
    + move=> rp v E /Z.leb_le E1 /Z.leb_le E2 E3. move: H5. rw fetch_operand E E1 E2 E3 /=.
      case: v {E3} => [n|t [|f fs]|cp info env|?|?|?|? ? ?|?|?|?|? ?|?] //=.
      * move=> _. left. by exists n.
      * move=> /andb_prop [/Z.leb_le ? /Z.ltb_lt ?]. right. left. by exists t, f, fs.
      * move=> _. right. right. by exists cp, info, env.
  - (* CLOSURE *)
    move=> H _ nv ofs /Hop /(_ H) H' /Hop /(_ H').
    by move/andb_prop => [/Z.ltb_lt ? /in_code_ok].
  - (* CLOSUREREC *)
    move=> H _ nf nv st /Hop /(_ H) H' /Hop /(_ H') /andb_prop [/Z.ltb_lt ? Hj] _. split=> // j Hlt.
    move/forallb_forall: Hj => /(_ j) Hj.
    have /Hj /andb_prop [/in_code_ok ? /in_code_ok ?] : List.In j (seq 0 (Z.to_nat nf))
      by apply/in_seq; lia.
    by split.
  - (* SWITCH *)
    move=> H Ha. split; last exact: not_static_ok. by move=> n /Hop /(_ H) /Z.leb_le.
  - (* PUSHFIELDS *)
    move=> H Ha. split; last exact: not_infix_ok. by move=> n /Hop /(_ H) /Z.leb_le.
  - (* PROJ *)
    move=> _ /andb_prop [/andb_prop [H Hi] Ht].
    split; [|split; [exact: not_infix_ok|exact: byte_tag_ok]].
    move=> E. move: H. rw E. exact: atom_okb_ok.
  - (* MAKESWITCHBLOCK *)
    move=> /andb_prop [H Hn] /andb_prop [Ha Hi].
    split; [|split; [exact: atom_okb_ok|split; [exact: not_infix_ok|]]].
    + move=> tofs sofs sz /Hop /(_ H) H1 /Hop /(_ H1) H2 /Hop /(_ H2).
      by move/andb_prop => [/andb_prop [/in_code_ok ? /in_code_ok ?] /Z.leb_le ?].
    + move=> an E a Ea. move: Hn. rw E Ea. exact: not_infix_ok.
Qed.

(** The arguments of a forced cofixpoint accumulator ([l2_instr_co]). *)
Definition co_argsb (s : M.state) : bool :=
  match sfield (M.st_store s) (M.st_accu s) 2 with
  | Some atom =>
      match tag_of atom with
      | Some t =>
          if t =? atom_cofix_tag then
            match accu_args (M.st_store s) (M.st_accu s) with
            | Some args => Z.of_nat (length args) <=? 2 ^ 31 - 2
            | None => true
            end
          else true
      | None => true
      end
  | None => true
  end.

Definition l2_codynb (op : opcode) (s : M.state) : bool :=
  match op with MAKESWITCHBLOCK | PROJ => co_argsb s | _ => true end.

Lemma co_argsb_ok s : co_argsb s = true →
  ∀ atom args, sfield (M.st_store s) (M.st_accu s) 2 = Some atom →
    tag_of atom = Some atom_cofix_tag → accu_args (M.st_store s) (M.st_accu s) = Some args →
    Z.of_nat (length args) ≤ 2 ^ 31 - 2.
Proof. rw /co_argsb => + atom args E Et Ea. rw E Et Z.eqb_refl Ea. by move/Z.leb_le. Qed.

Lemma l2_instr_cob_ok (prog : M.code) gd op p s : op ≠ SUBSTINSTANCE → camlcall_of_opcode op = None →
  l2_statb prog gd op p = true → l2_codynb op s = true → l2_instr_co prog op p s.
Proof.
  rw /l2_statb /l2_codynb /l2_instr_co; cbv zeta. case: op => //=; move=> _ _.
  all: try by move=> _; exact: co_argsb_ok.
  (* CLOSURECOFIX *)
  move=> H _ nf nv st Enf Env _.
  have /= H1 := opb_ok _ _ _ _ H Enf. have /= /andb_prop [/Z.ltb_lt ? Hj] := opb_ok _ _ _ _ H1 Env.
  split=> // j Hlt.
  move/forallb_forall: Hj => /(_ j) Hj.
  have /Hj /andb_prop [/in_code_ok ? /in_code_ok ?] : List.In j (seq 0 (Z.to_nat nf))
    by apply/in_seq; lia.
  by split.
Qed.

(** Decides [Dyn.ccall_tst]. *)
Definition ccall_tstb (v : value) : bool :=
  match v with
  | Vint _ | Vclos _ _ _ | Vref _ | Varray _ _ | Vinfix _ _ O => true
  | Vblock t (_ :: _) => (0 <=? t) && (t <? 256)
  | _ => false
  end.

(** Decides [SafeParray.ccall_ok]. *)
Definition ccall_okb (k : camlcall) (s : M.state) : bool :=
  match M.pop_vals (camlcall_nargs k - 1) (M.st_sp s) with
  | Some (ys, _) => forallb ccall_tstb (take (camlcall_ntested k) (M.st_accu s :: ys))
  | None => true
  end.

Definition l2_pab (op : opcode) (s : M.state) : bool :=
  if camlcall_of_opcode op is Some k then ccall_okb k s else true.

Lemma ccall_tstb_ok v : ccall_tstb v = true → Dyn.ccall_tst v.
Proof.
  case: v => //= [t [|f fs]|? ? [|]] //. by move=> /andb_prop [/Z.leb_le ? /Z.ltb_lt ?].
Qed.

Lemma ccall_okb_ok k s : ccall_okb k s = true → ccall_ok k s.
Proof.
  rw /ccall_okb => + ys sp' E. rw E => /forallb_forall H.
  apply/Forall_forall => v /list_elem_of_In Hv. exact: ccall_tstb_ok (H v Hv).
Qed.

Lemma l2_instr_pib_ok (prog : M.code) gd op p s : camlcall_of_opcode op = None →
  l2_statb prog gd op p = true → l2_codynb op s = true → l2_instr_pi prog op p s.
Proof.
  case: op => Hk Hs Hd; try by apply: (l2_instr_cob_ok _ _ _ _ s _ Hk Hs Hd).
  all: by move: Hs.
Qed.

(** Decides [Dyn.accu_env_ok]. *)
Definition accu_envb (env : value) : bool :=
  match env with
  | Vclos _ _ [] => false
  | Vclos _ _ (a :: _) => negb (is_cofix_atom a)
  | _ => true
  end.

Lemma accu_envb_ok env : accu_envb env = true → Dyn.accu_env_ok env.
Proof.
  move=> H cp info fs Ee. move: H. rw Ee.
  case: fs {Ee} => [|a args] // /Bool.negb_true_iff H. by exists a, args.
Qed.

(** ** Running L2 with its code decoded once

    [M.step] reads its code in a list and decodes an instruction each time
    it runs it, which takes most of the time of a run in a code of some
    thousand words. The run below finds the instructions in a table. *)

(** An instruction that passes [l2_statb]: its opcode, its first operand
    and what [M.decode] returns. *)
Record entry : Type := Entry {
  en_op : opcode;
  en_arg : option Z;
  en_instr : M.instr;
  en_next : Z }.

Definition entry_at (prog : M.code) (gd : list value) (p : Z) : option entry :=
  match M.fetch prog p with
  | Some w =>
      match M.opcode_of_word w, M.decode prog (Cpos p) with
      | Some op, Some (i, q) =>
          if l2_statb prog gd op p then Some (Entry op (M.fetch prog (p + 1)) i q) else None
      | _, _ => None
      end
  | None => None
  end.

(** [entry_at] reads the list [prog] once for each word, from its head.
    The table below is computed from a [gmap] of the words instead:
    [entry_with] is [entry_at] with the five ways it reads [prog] as
    arguments (a word, the labels of a block of fixpoints in [M.decode] and
    in [l2_statb], the length, the literal table). It is made from [entry_at], so that the
    decoder is not written twice. *)
Definition entry_with : (Z → option Z) → (Z → nat → nat → option (list Z)) → (Z → nat → Z) → Z →
    (Z → bool) → list value → Z → option entry :=
  ltac:(let t := eval cbv beta delta [entry_at M.decode l2_statb opb in_code M.fetch_count] in
          (entry_at (M.mkCode [] [])) in
        let t := eval pattern (M.fetch (M.mkCode [] [])), (M.fetch_labels (M.mkCode [] [])),
          (lbl_at (M.cwords (M.mkCode [] []))), (Z.of_nat (length (M.cwords (M.mkCode [] [])))),
          (M.is_lit (M.mkCode [] [])) in t in
        match t with ?f _ _ _ _ _ => exact f end).

Lemma entry_at_with (prog : M.code) :
  entry_at prog = entry_with (M.fetch prog) (M.fetch_labels prog) (lbl_at prog) (Z.of_nat (length prog))
    (M.is_lit prog).
Proof. reflexivity. Qed.

Lemma entry_with_ext F F' FL FL' LB LB' len IL gd p :
  (∀ q, F q = F' q) → (∀ q i n, FL q i n = FL' q i n) → (∀ q j, LB q j = LB' q j) →
  entry_with F FL LB len IL gd p = entry_with F' FL' LB' len IL gd p.
Proof.
  move=> HF HL HB. rw /entry_with HF. case: (F' p) => // w. case: M.opcode_of_word => // op.
  (* the test on the labels of CLOSUREREC, under a binder *)
  have Hj q1 q2 l :
    forallb (λ j, (0 <=? LB q1 j) && (LB q1 j <=? len) && ((0 <=? LB q2 j) && (LB q2 j <=? len))) l =
    forallb (λ j, (0 <=? LB' q1 j) && (LB' q1 j <=? len) && ((0 <=? LB' q2 j) && (LB' q2 j <=? len))) l.
  { elim: l => //= j l ->. by rw !HB. }
  case: op => //=.
  all: repeat first [progress rw ?HF ?HL ?Hj | case: (F' _) => // ? | case: (FL' _ _ _) => // ? |
                     case: (_ <? 0) => // ].
Qed.

(** The words of the code by position, and the readers on them. *)
Fixpoint code_map (prog : list Z) (p : Z) : gmap Z Z :=
  match prog with
  | [] => ∅
  | w :: prog => <[p := w]> (code_map prog (p + 1))
  end.

Lemma code_map_ok (prog : list Z) p q :
  code_map prog p !! q = if q <? p then None else nth_error prog (Z.to_nat (q - p)).
Proof.
  elim: prog p => [|w prog IH] p /=.
  { rw lookup_empty. case: Z.ltb => //. by case: Z.to_nat. }
  case: (decide (p = q)) => [->|N].
  { by rw lookup_insert_eq Z.ltb_irrefl Z.sub_diag. }
  rw lookup_insert_ne // IH. case: (Z.ltb_spec q p) => H; case: Z.ltb_spec => H' //; try lia.
  by have -> : Z.to_nat (q - p) = S (Z.to_nat (q - (p + 1))) by lia.
Qed.

Definition fetch_in (W : gmap Z Z) (q : Z) : option Z := W !! q.
Fixpoint fetch_labels_in (W : gmap Z Z) (org : Z) (i n : nat) : option (list Z) :=
  match n with
  | O => Some []
  | S n =>
      match W !! (org + Z.of_nat i) with
      | Some ofs => match fetch_labels_in W org (S i) n with
                    | Some ls => Some ((org + ofs) :: ls)
                    | None => None
                    end
      | None => None
      end
  end.
Definition lbl_in (W : gmap Z Z) (p : Z) (j : nat) : Z :=
  p + match W !! Z.max 0 (p + Z.of_nat j) with Some w => w | None => inhabitant end.

Lemma fetch_in_ok (prog : M.code) q : M.fetch prog q = fetch_in (code_map prog 0) q.
Proof. by rw /fetch_in code_map_ok Z.sub_0_r. Qed.

Lemma fetch_labels_in_ok (prog : M.code) org i n :
  M.fetch_labels prog org i n = fetch_labels_in (code_map prog 0) org i n.
Proof. elim: n i => [|n IH] i //=. by rw fetch_in_ok /fetch_in IH. Qed.

Lemma lbl_in_ok (prog : M.code) p j : lbl_at prog p j = lbl_in (code_map prog 0) p j.
Proof.
  rw /lbl_at /lbl_in code_map_ok Z.sub_0_r. case: Z.ltb_spec => H; first lia.
  have -> : Z.to_nat (Z.max 0 (p + Z.of_nat j)) = Z.to_nat (p + Z.of_nat j) by lia.
  rw list_lookup_total_alt -nth_error_lookup. by case: nth_error.
Qed.

(** The entries of all the positions of the code. Some are not
    instructions: they are harmless, the run does not go there. *)
Fixpoint table_from (e : Z → option entry) (n : nat) (p : Z) : gmap Z entry :=
  match n with
  | O => ∅
  | S n => match e p with
           | Some x => <[p := x]> (table_from e n (p + 1))
           | None => table_from e n (p + 1)
           end
  end.

Definition code_table (prog : M.code) (gd : list value) : gmap Z entry :=
  let W := code_map prog 0 in
  let len := length prog in
  let zlen := Z.of_nat len in
  table_from (entry_with (fetch_in W) (fetch_labels_in W) (lbl_in W) zlen (M.is_lit prog) gd) len 0.

Lemma table_from_ok e n p q x : table_from e n p !! q = Some x → e q = Some x.
Proof.
  elim: n p => [|n IH] p /=; first by rw lookup_empty.
  case E: (e p) => [y|]; last exact: IH.
  case: (decide (p = q)) => [<-|N]; first by rw lookup_insert_eq E.
  rw lookup_insert_ne //. exact: IH.
Qed.

Lemma code_table_ok (prog : M.code) gd p e : code_table prog gd !! p = Some e → entry_at prog gd p = Some e.
Proof.
  move=> /table_from_ok <-. rw entry_at_with. apply: entry_with_ext.
  - exact: fetch_in_ok.
  - exact: fetch_labels_in_ok.
  - exact: lbl_in_ok.
Qed.

(** One step, checking [run_side]. *)
Definition step_check (T : gmap Z entry) (prog : M.code) (gd : list value) (s : M.state)
    : option M.outcome :=
  match M.st_pc s with
  | Cpos p =>
      match T !! p with
      | Some e =>
          if l2_dynb (en_op e) (en_arg e) s && l2_codynb (en_op e) s && l2_pab (en_op e) s &&
             match en_instr e with M.Iaccumulate => accu_envb (M.st_env s) | _ => true end
          then M.exec prog gd (en_instr e) (en_next e) s else None
      | None => None
      end
  | Caccumulate =>
      if accu_envb (M.st_env s) then M.exec prog gd M.Iaccumulate 0 s else None
  end.

Lemma step_check_ok (prog : M.code) gd s o : step_check (code_table prog gd) prog gd s = Some o →
  run_side prog gd s ∧ M.step prog gd s = Some o.
Proof.
  rw /step_check /run_side /accu_at /M.step. case Epc: (M.st_pc s) => [p|]; last first.
  { case Ha: accu_envb => // Hx. split; last exact: Hx.
    split=> //. split=> // p _. exact: accu_envb_ok. }
  case Ee: lookup => [e|] //. move: (code_table_ok _ _ _ _ Ee) => {Ee}.
  rw /entry_at. case Ef: M.fetch => [w|] //. case Eo: M.opcode_of_word => [op|] //.
  case Ed: M.decode => [[i q]|] //. case Es: l2_statb => // -[<-] /=.
  case Hd: l2_dynb => //=. case Hcd: l2_codynb => //=. case Hpa: l2_pab => //=.
  case Ha: (match i with M.Iaccumulate => _ | _ => _ end) => // ->.
  have Eop op' p' : Cpos p = Cpos p' → operand prog p' = Some (Z.of_nat (opcode_number op')) →
      op' = op ∧ p' = p.
  { move=> [<-] Hop. split=> //.
    move: Ef Eo. rw fetch_operand Hop => -[<-]. by rw M.opcode_of_word_number => -[]. }
  split=> //. split; [|split].
  - move=> op' p' /Eop H /H [-> ->]. exact: l2_instrb_ok.
  - move=> op' p' /Eop H /H [-> ->]. rw /l2_instr_pa.
    move: Hpa. rw /l2_pab. case Ek: (camlcall_of_opcode op) => [k|] Hk; first exact: ccall_okb_ok.
    exact: l2_instr_pib_ok.
  - move=> q' [Ei _]. subst i. exact: accu_envb_ok.
Qed.

Fixpoint run_table (fuel : nat) (T : gmap Z entry) (prog : M.code) (gd : list value) (s : M.state)
    : option M.state :=
  match fuel with
  | O => None
  | S fuel =>
      match step_check T prog gd s with
      | Some (M.Continue s1) => run_table fuel T prog gd s1
      | Some (M.Halt s1) => Some s1
      | None => None
      end
  end.

(** Runs L2 from [s] to the instruction STOP, in at most [fuel] steps,
    checking [run_side] at every state: the halting state. *)
Definition run_check (fuel : nat) (prog : M.code) (gd : list value) (s : M.state) : option M.state :=
  run_table fuel (code_table prog gd) prog gd s.

Lemma run_check_ok fuel (prog : M.code) gd s s' : run_check fuel prog gd s = Some s' →
  M.star prog gd s s' ∧ M.step_rel prog gd s' (M.Halt s') ∧
  ∀ t, M.star prog gd s t → run_side prog gd t.
Proof.
  rw /run_check. elim: fuel s => [|fuel IH] s //=.
  case Hc: step_check => [o|] //. have [Hside Hs] := step_check_ok _ _ _ _ Hc.
  case: o Hs {Hc} => s1 Hs H.
  - have [Hst [Hh Hall]] := IH _ H. have Hr := M.step_complete _ _ _ _ Hs.
    split; first exact: M.star_step Hr Hst. split=> // t Ht.
    case: Ht Hs Hside Hall => [?|? s2 ? H2 H3] Hs Hside Hall; first exact: Hside.
    move: Hs. rw (M.step_sound _ _ _ _ H2) => -[E]. subst s1. exact: Hall.
  - case: H => ?. subst s1.
    have H1 : M.run 1 prog gd s = Some (M.Halt s') by rw /= Hs.
    have [Hst Hh] := M.run_halt _ _ _ _ _ H1. split=> //. split=> // t Ht.
    case: Ht Hs Hside => [?|? s2 ? H2 H3] Hs Hside; first exact: Hside.
    by move: Hs; rw (M.step_sound _ _ _ _ H2).
Qed.

(** When its checks pass, [run_check] answers as [M.run]. *)
Lemma run_check_run fuel (prog : M.code) gd s s' :
  run_check fuel prog gd s = Some s' → M.run fuel prog gd s = Some (M.Halt s').
Proof.
  rw /run_check. elim: fuel s => [|fuel IH] s //=.
  case Hc: step_check => [o|] //. have [_ ->] := step_check_ok _ _ _ _ Hc.
  by case: o {Hc} => s1; [exact: IH|case=> ->].
Qed.

(** ** The whole *)

(** The program, its global data and its environment: the position of
    ACCUMULATE, int32 code words, no foreign field 1 in the global data
    (SimSwitch.v, [gd_tailcall]), plain values for the foreign words [fw]. *)
Definition load_check (fw : nat → word) (prog : M.code) (gd : list value) (acc_pc : Z) (envv : value)
    : bool :=
  match M.fetch prog acc_pc with
  | Some w => w =? Z.of_nat (opcode_number ACCUMULATE)
  | None => false
  end &&
  forallb (λ w, (- 2 ^ 31 <=? w) && (w <? 2 ^ 31)) prog &&
  forallb (λ a, match field a 1 with Some (Vforeign _) => false | _ => true end) gd &&
  forallb (plain fw) gd && plain fw envv.

Lemma load_check_ok fw (prog : M.code) gd acc_pc envv : load_check fw prog gd acc_pc envv = true →
  operand prog acc_pc = Some (Z.of_nat (opcode_number ACCUMULATE)) ∧
  Forall (λ w, - 2 ^ 31 ≤ w < 2 ^ 31) prog ∧
  (∀ i a k, nth_error gd i = Some a → field a 1 ≠ Some (Vforeign k)) ∧
  forallb (plain fw) gd = true ∧ plain fw envv = true.
Proof.
  rw /load_check fetch_operand => /andb_prop [/andb_prop [/andb_prop [/andb_prop [Ha Hi] Ht] Hg] He].
  split; [|split; [|split; [|by split]]].
  - move: Ha. by case: operand => // w /Z.eqb_eq ->.
  - apply/Forall_forall => w /list_elem_of_In Hw.
    by move/forallb_forall: Hi => /(_ _ Hw) /andb_prop [/Z.leb_le ? /Z.ltb_lt ?].
  - move=> i a k /(@nth_error_In _ _ _ _) Hin E.
    move/forallb_forall: Ht => Ht. by have := Ht _ Hin; rw E.
Qed.

(** The memory side of [Top.vm_ran] with the empty snapshot
    ([World.snap0]): [vr_load] (its first two conjuncts, on [envv], are
    not about the memory), [vr_run] and [vr_final], from two computations.
    The run starts in the state [σ0] of [load_mem], with an atom table of
    length [N]. The result word represents the accumulator of the halting
    L2 state; the final state is represented too, for the re-entries. *)
Theorem load_mem_run (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (N : nat)
    (envv : value) (fuel : nat) (s' : M.state) (gdp : iroots) (σ0 : state) :
  load_check fw prog gd acc_pc envv = true →
  run_check fuel prog gd (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) = Some s' →
  load_mem acc_pc fw gd N envv = (gdp, σ0) →
  (∀ σ, rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ → adopt_inv prog (M.clit prog) gdp σ) →
  ∃ σ1 r m',
    (repr_state acc_pc fw no_cells σ0 (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) ∧
     repr_gd gd acc_pc fw gdp no_cells (st_heap σ0) ∧ atbl_size acc_pc fw gdp N (st_heap σ0)) ∧
    rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ1 ∧ final prog σ1 r ∧
    repr_val acc_pc fw m' (st_heap σ1) (M.st_accu s') r ∧
    repr_state acc_pc fw m' σ1 s' ∧ repr_gd gd acc_pc fw gdp m' (st_heap σ1).
Proof.
  move=> /load_check_ok [Hacc [Hi [Ht [Hg He]]]] /run_check_ok [Hst [Hh Hside]] E Hinv.
  have [Hr [Hgd HN]] := load_state acc_pc fw gd N envv gdp σ0 Hg He E.
  have [σ1 [r [m' H]]] :=
    l3_run_of_l2 prog gd acc_pc fw gdp Hacc Hi Ht _ _ _ Hr Hgd Hst Hh Hside Hinv.
  by exists σ1, r, m'.
Qed.

(** Without literals, the adoption invariant holds of every state. *)
Lemma adopt_inv_nolit (prog : M.code) gdp σ : M.clit prog = [] → adopt_inv prog (M.clit prog) gdp σ.
Proof using. move=> E [_ [H _]]. move: H. rw E. by move/elem_of_nil. Qed.

(** The same, with the loaded state not named, for code without literals. *)
Corollary load_run (prog : M.code) (gd : list value) (acc_pc : Z) (fw : nat → word) (N : nat)
    (envv : value) (fuel : nat) (s' : M.state) :
  M.clit prog = [] →
  load_check fw prog gd acc_pc envv = true →
  run_check fuel prog gd (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) = Some s' →
  ∃ gdp σ0 σ1 r m',
    (repr_state acc_pc fw no_cells σ0 (M.mkState (Cpos 0) [] (Vint 0) envv 0 []) ∧
     repr_gd gd acc_pc fw gdp no_cells (st_heap σ0) ∧ atbl_size acc_pc fw gdp N (st_heap σ0)) ∧
    rtc (vm_step_pa prog (M.clit prog) acc_pc gdp) σ0 σ1 ∧ final prog σ1 r ∧
    repr_val acc_pc fw m' (st_heap σ1) (M.st_accu s') r ∧
    repr_state acc_pc fw m' σ1 s' ∧ repr_gd gd acc_pc fw gdp m' (st_heap σ1).
Proof.
  move=> Hlit Hl Hr. case E: (load_mem acc_pc fw gd N envv) => [gdp σ0].
  by exists gdp, σ0; exact: load_mem_run Hl Hr E (λ σ _, adopt_inv_nolit prog gdp σ Hlit).
Qed.
