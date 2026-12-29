(** * Stack capacity of L2 runs: a static analysis of the bytecode

    The C interpreter needs free words below [sp] at every instruction (six
    of them, [margin]: MAKESWITCHBLOCK pushes four words and allocates with
    the two words of [Setup_for_gc]), plus what the instruction pushes. It
    keeps them by the stack checks of Machine/Capacity.v: a ghost capacity
    [c] that only the checks raise ([instr_bump], the instruction version of
    [check_bump]). This file proves that L2 runs of bytecode accepted by a
    static check ([stack_ok]) keep [length sp + margin ≤ c], and
    [length sp' + margin ≤ c] for the state [sp'] after each instruction
    before its check (APPLY(n), APPTERM(n): the check follows the handler).

    ** The need table

    [T : table] gives for a code position [p] two numbers of words
    ([need T p = Some (rn, rz)]): a state at [Cpos p] must have
    [rn + margin] free words if [rocq_extra_args] is not zero, [rz + margin]
    if it is ([pick]). The distinction matters for RETURN (below): the
    branches of a non-tail match end with RETURN after PUSH_RETADDR, which
    sets [rocq_extra_args] to zero. [need_ok] checks [T] locally at each
    position: the needs cover what the instruction pushes plus the needs of
    its successors, at their stack height and for their
    [rocq_extra_args], as follows.
    - Straight-line instructions: [r ≥ r' + d] for the next position, [d]
      the number of words pushed (negative for pops).
    - Stack checks (APPLY(n), APPTERM(n), RESTART, ENSURESTACKCAPACITY): the
      check makes [256] (resp. [256 + n]) words free; the next position
      (for APPLY(n)/APPTERM(n): the code of the applied closure, see below)
      must need at most [entry_max = 250] (resp. [250 + n]) words.
    - Calls: a return address pushed at height [h] (PUSH_RETADDR, APPLY1..4)
      returns to its label at height [h], so the position needs the need of
      the label: frames are kept in the invariant ([frames_ok]) with the
      capacity they need when popped (RETURN, GRAB, ACCUMULATE).
    - Closures: a closure code pointer (CLOSURE's label, the RESTART before
      a GRAB) is an entry: its need is at most [entry_max]. APPLY(n) and
      APPTERM(n) enter it after a check; RETURN with extra arguments enters
      the closure in [accu] without a check, so RETURN n needs
      [entry_max - n] words (it pops [n]) when [rocq_extra_args] is not
      zero; when it is zero, RETURN pops a frame.
    - Fixpoints (none of their handlers checks the stack,
      rocq_interp.c:766-952): CLOSUREREC pops its free variables like
      CLOSURE (its transient words, [accu] and the type vector, are within
      [margin]) and the labels of its bodies are entries; OFFSETCLOSURE is
      straight-line, PUSHOFFSETCLOSURE pushes one word. GRABREC [n]
      continues at [p' + 1] (skipping the RESTART at [p']) with the same
      stack and [rocq_extra_args]; with too few arguments it returns like
      GRAB, with a closure of the RESTART at [p' - 3] (an entry; not
      checked for [n = 0], when this case cannot happen); with an
      accumulator as recursive argument it returns like ACCUMULATE, with a
      closure of the RESTART at [p'] (an entry).
    - Array calls (CHECKCAMLCALL1 to 3_1): pop their stack arguments, with one
      free word for [env]; the fallback label is a branch at the same height.
    - Array literals ([Imkparray]): straight-line, they push nothing.

    [need_table] computes a table by backward sweeps over the code (a
    position's needs from those of its successors, mostly after it in the
    compiler's layout) and [stack_ok] checks it; the soundness theorem
    ([stack_cap_run]) only uses the check ([table_ok]).

    ** Values

    Closures applied by APPLY(n), APPTERM(n) and RETURN are entries: every
    closure value in the state (registers, stack, global data, fields,
    recursively) has an entry or [accumulate] as code ([v_ok]); every code
    pointer of a block of mutually recursive closures ([Vinfix]) is an
    entry, since OFFSETCLOSURE and GRABREC move the pointer to any of them.
    The closures the machine builds are CLOSURE's and CLOSUREREC's (labels
    checked), GRAB's and GRABREC's (the RESTART before or after it,
    checked) and accumulators. The type vector of CLOSUREREC ([Vcodes]) is
    never applied: its code pointers need not be entries.

    ** A dynamic condition

    PUSHACCMANY copies stack words: its loop copies the words
    [sp[first + 1 - size] .. sp[first - 1]] (and [accu]), which in
    compiled code are stack variables (values). L2 does not require them to
    be values; a copied return address would be a frame at a new height.
    [pam_ok] requires them to be values, a condition on reachable states
    like those of [Refine/Progress.v]'s [l2_instr] (Machine/Dyn.v, proved
    for compiled code by the simulation). The words above them,
    [sp[0 .. first - size]], may hold a return frame: in the branch of a
    non-tail match, the variables of the enclosing code lie below the frame
    of PUSH_RETADDR.

    ** Cofixpoints

    - CLOSURECOFIX pops its free variables like CLOSURE, and the labels of
      its bodies are entries; before that it pushes [accu], the type
      vector and one accumulator for each cofixpoint
      (rocq_interp.c:916-972): [nfuncs + 2] words, which the position must
      have free (vmbytegen.ml counts them: [set_max_stack_size cenv
      (sz + fv.size + ndef + 2)]); [stack_cap_closurecofix] states that
      they are free.
    - SETFIELD pops one word.
    - MAKESWITCHBLOCK and PROJ on a cofixpoint accumulator that is not
      evaluated call the closure of its body: they push a return frame
      (three words, within [margin]), then, after [CHECK_STACK(nargs +
      1)], the [nargs] arguments of the accumulator and the accumulator,
      and end with the stack check of APPLY ([goto check_stack],
      rocq_interp.c:1158-1175, 1280-1303): the capacity is raised as for
      APPLY ([instr_bump], when the stack has grown) and the closure, an
      entry, is entered after a check. The frame returns to the SWITCH of
      the match ([swlbl]), resp. to the PROJ instruction itself, at the
      height and with the [rocq_extra_args] of the instruction: the
      position of MAKESWITCHBLOCK needs the need of [swlbl]. An evaluated
      cofixpoint continues at [swlbl], resp. stays on the PROJ.
    - The values in the cells of the store are checked as the others
      ([inv_store]); a cofixpoint accumulator ([Vref]) is applied through
      [accumulate]. *)
From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import ZArith List Lia.
From VMC.Spec Require Import PrimOps.
From VMC.Machine Require Import Opcodes Values Machine Capacity PrimArray.
From VMC.Util Require Import ListsStd.
Import ListNotations.

Open Scope Z_scope.

(** ** The need table *)

Definition margin : nat := 6.
Definition entry_max : nat := (stack_threshold - margin)%nat.

(** The needs of a position: with [rocq_extra_args] not zero, and zero. *)
Definition needs : Type := nat * nat.
Definition table : Type := list (option needs).

Definition need (T : table) (p : Z) : option needs :=
  if p <? 0 then None else nth (Z.to_nat p) T None.

Definition pick (r : needs) (x : nat) : nat := if x is O then r.2 else r.1.

(** [q] (with the same [rocq_extra_args]) needs at most [r - d] words. *)
Definition succ_le (T : table) (q d : Z) (r : needs) : bool :=
  if need T q is Some (n', z') then (Z.of_nat n' + d <=? Z.of_nat r.1) && (Z.of_nat z' + d <=? Z.of_nat r.2)
  else false.

(** [q], with [rocq_extra_args] zero, needs at most [r - d] words. *)
Definition succ_le0 (T : table) (q d : Z) (r : needs) : bool :=
  if need T q is Some (_, z') then (Z.of_nat z' + d <=? Z.of_nat r.1) && (Z.of_nat z' + d <=? Z.of_nat r.2)
  else false.

(** [q], with any [rocq_extra_args], needs at most [m] words. *)
Definition need_le (T : table) (q : Z) (m : Z) : bool :=
  if need T q is Some (n', z') then (Z.of_nat n' <=? m) && (Z.of_nat z' <=? m) else false.

(** [q] is an entry. *)
Definition entry_ok (T : table) (q : Z) : bool := need_le T q (Z.of_nat entry_max).

(** The targets of a SWITCH table of [nc + nb] entries at [p]. *)
Definition switch_ok (c : code) (T : table) (p nc nb : Z) (r : needs) : bool :=
  let k := nc + nb in
  (0 <=? nc) && (0 <=? nb) && (k <=? Z.of_nat (length c)) &&
  forallb (fun j => if fetch c (p + Z.of_nat j) is Some ofs then succ_le T (p + ofs) 0 r else true)
    (seq 0 (Z.to_nat k)).

Definition need_ok (c : code) (T : table) (p : Z) : bool :=
  match need T p with
  | None => true
  | Some r =>
    match decode c (Cpos p) with
    | None => true
    | Some (i, p') =>
      match i with
      | Iacc _ | Ienvacc _ | Igetfield _ | Iconst _ | Igetglobal _
      | Iproj _ | Isubstinstance _ =>
          succ_le T p' 0 r
      | Imakeswitchblock _ swlbl _ _ => succ_le T p' 0 r && succ_le T swlbl 0 r
      | Ipush | Ipushacc _ | Ipushenvacc _ | Ipushconst _ | Ipushgetglobal _ => succ_le T p' 1 r
      | Ipushaccmany _ n | Ipushenvaccmany _ n | Ipushfields n => succ_le T p' (Z.of_nat n) r
      | Ipop n => succ_le T p' (- Z.of_nat n) r
      | Imakeblock n _ => succ_le T p' (- Z.of_nat (n - 1)) r
      | Iclosure n lbl => succ_le T p' (- Z.of_nat (n - 1)) r && entry_ok T lbl
      | Ipush_retaddr ra => succ_le0 T p' 3 r && succ_le T ra 0 r
      | Iapply _ | Iappterm _ _ | Iaccumulate | Imakeaccu _ | Istop => true
      | Iapply_short n => (3 <=? r.1)%nat && (3 <=? r.2)%nat && succ_le T p' (- Z.of_nat n) r
      | Ireturn n => Z.of_nat entry_max <=? Z.of_nat r.1 + Z.of_nat n
      | Irestart => entry_ok T p'
      | Igrab n =>
          need_le T p' (Z.of_nat r.1) &&
          (if n is O then (if need T p' is Some (_, z') then (z' <=? r.2)%nat else false) else true) &&
          entry_ok T (p' - 3)
      | Igrabneg _ => need_le T p' (Z.of_nat (Nat.min r.1 r.2))
      | Iswitch nc nb => switch_ok c T p' nc nb r
      | Iensurestackcapacity n => (0 <=? n) && need_le T p' (n + Z.of_nat entry_max)
      | Ibranch lbl => succ_le T lbl 0 r
      | Iclosurerec nvars _ _ lbls => succ_le T p' (- Z.of_nat (nvars - 1)) r && forallb (entry_ok T) lbls
      | Igrabrec n =>
          succ_le T (p' + 1) 0 r &&
          (if n is O then true else entry_ok T (p' - 3)) &&
          entry_ok T p'
      | Ioffsetclosure _ => succ_le T p' 0 r
      | Ipushoffsetclosure _ => succ_le T p' 1 r
      | Iclosurecofix nvars _ _ lbls =>
          (length lbls + 2 <=? r.1)%nat && (length lbls + 2 <=? r.2)%nat &&
          succ_le T p' (- Z.of_nat (nvars - 1)) r && forallb (entry_ok T) lbls
      | Isetfield _ => succ_le T p' (- 1) r
      (* CHECK<OP>INT63: pops its second argument when it computes; else
         pushes [accu] and a return frame (for [p'], where both arguments
         are popped) and enters the closure of the constant after the
         check of APPLY2 *)
      | Icheckint63 _ _ => (4 <=? r.1)%nat && (4 <=? r.2)%nat && succ_le T p' (- 1) r
      (* the other operations: pop their [prim_arity op - 1] stack
         arguments, or call the constant as APPLY1 / APPLY2 / APPLY3 *)
      | Icheckint63g op _ =>
          (4 <=? r.1)%nat && (4 <=? r.2)%nat && succ_le T p' (- Z.of_nat (prim_arity op - 1)) r
      | Imkparray => succ_le T p' 0 r
      (* CHECKCAMLCALL: pops its [camlcall_nargs k - 1] stack arguments
         and calls OCaml, after saving [env] on the stack; or jumps *)
      | Icamlcall k lbl _ =>
          (1 <=? r.1)%nat && (1 <=? r.2)%nat &&
          succ_le T p' (- Z.of_nat (camlcall_nargs k - 1)) r && succ_le T lbl 0 r
      end
    end
  end.

Definition table_ok (c : code) (T : table) : bool :=
  forallb (fun k => need_ok c T (Z.of_nat k)) (seq 0 (length T)).

(** ** Computing the table: one backward sweep *)

Definition omax (a b : option needs) : option needs :=
  match a, b with Some (n, z), Some (n', z') => Some (Nat.max n n', Nat.max z z') | _, _ => None end.

Section sweep.
  Context (c : code) (Tq : Z -> option needs).

  Definition sl (q d : Z) : option needs :=
    if Tq q is Some (n', z') then Some (Z.to_nat (Z.of_nat n' + d), Z.to_nat (Z.of_nat z' + d)) else None.

  Definition sl0 (q d : Z) : option needs :=
    if Tq q is Some (_, z') then Some (Z.to_nat (Z.of_nat z' + d), Z.to_nat (Z.of_nat z' + d)) else None.

  Definition le_m (q m : Z) : bool :=
    if Tq q is Some (n', z') then (Z.of_nat n' <=? m) && (Z.of_nat z' <=? m) else false.

  Definition sw_need (p nc nb : Z) : option needs :=
    let k := nc + nb in
    if (0 <=? nc) && (0 <=? nb) && (k <=? Z.of_nat (length c)) then
      fold_left (fun acc j => omax acc (if fetch c (p + Z.of_nat j) is Some ofs then sl (p + ofs) 0 else Some (0, 0)%nat))
        (seq 0 (Z.to_nat k)) (Some (0, 0)%nat)
    else None.

  (** The least needs of position [p] given the needs [Tq] of the later
      positions. *)
  Definition need_at (p : Z) : option needs :=
    match decode c (Cpos p) with
    | None => Some (0, 0)%nat
    | Some (i, p') =>
      match i with
      | Iacc _ | Ienvacc _ | Igetfield _ | Iconst _ | Igetglobal _
      | Iproj _ | Isubstinstance _ => sl p' 0
      | Imakeswitchblock _ swlbl _ _ => omax (sl p' 0) (sl swlbl 0)
      | Ipush | Ipushacc _ | Ipushenvacc _ | Ipushconst _ | Ipushgetglobal _ => sl p' 1
      | Ipushaccmany _ n | Ipushenvaccmany _ n | Ipushfields n => sl p' (Z.of_nat n)
      | Ipop n => sl p' (- Z.of_nat n)
      | Imakeblock n _ => sl p' (- Z.of_nat (n - 1))
      | Iclosure n lbl => if le_m lbl (Z.of_nat entry_max) then sl p' (- Z.of_nat (n - 1)) else None
      | Ipush_retaddr ra => omax (sl0 p' 3) (sl ra 0)
      | Iapply _ | Iappterm _ _ | Iaccumulate | Imakeaccu _ | Istop => Some (0, 0)%nat
      | Iapply_short n => omax (Some (3, 3)%nat) (sl p' (- Z.of_nat n))
      | Ireturn n => Some (Z.to_nat (Z.of_nat entry_max - Z.of_nat n), 0%nat)
      | Irestart => if le_m p' (Z.of_nat entry_max) then Some (0, 0)%nat else None
      | Igrab n =>
          (* the closure built when arguments are missing points to the
             RESTART before the GRAB, an entry when [p'] is one *)
          if (if fetch c (p' - 3) is Some w then w =? Z.of_nat (opcode_number RESTART) else false)
             && le_m p' (Z.of_nat entry_max)
          then (if Tq p' is Some (n', z') then Some (Nat.max n' z', if n is O then z' else 0%nat) else None)
          else None
      | Igrabneg _ =>
          (* [rocq_extra_args] grows: [p'] is reached with extra arguments *)
          if Tq p' is Some (n', z') then Some (Nat.max n' z', Nat.max n' z') else None
      | Iswitch nc nb => sw_need p' nc nb
      | Iensurestackcapacity n =>
          if (0 <=? n) && le_m p' (n + Z.of_nat entry_max) then Some (0, 0)%nat else None
      | Ibranch lbl => sl lbl 0
      | Iclosurerec nvars _ _ lbls =>
          if forallb (fun l => le_m l (Z.of_nat entry_max)) lbls then sl p' (- Z.of_nat (nvars - 1)) else None
      | Igrabrec n =>
          (* the closure built when arguments are missing points to the
             RESTART before the GRABREC, an entry when the GRABREC is one,
             i.e. when [p' + 1] is one; the closure built for an
             accumulator points to the RESTART at [p'] *)
          if (if n is O then true
              else (if fetch c (p' - 3) is Some w then w =? Z.of_nat (opcode_number RESTART) else false)
                   && le_m (p' + 1) (Z.of_nat entry_max))
             && le_m p' (Z.of_nat entry_max)
          then sl (p' + 1) 0
          else None
      | Ioffsetclosure _ => sl p' 0
      | Ipushoffsetclosure _ => sl p' 1
      | Iclosurecofix nvars _ _ lbls =>
          if forallb (fun l => le_m l (Z.of_nat entry_max)) lbls
          then omax (Some (length lbls + 2, length lbls + 2)%nat) (sl p' (- Z.of_nat (nvars - 1)))
          else None
      | Isetfield _ => sl p' (- 1)
      | Icheckint63 _ _ => omax (Some (4, 4)%nat) (sl p' (- 1))
      | Icheckint63g op _ => omax (Some (4, 4)%nat) (sl p' (- Z.of_nat (prim_arity op - 1)))
      | Imkparray => sl p' 0
      | Icamlcall k lbl _ =>
          omax (Some (1, 1)%nat) (omax (sl p' (- Z.of_nat (camlcall_nargs k - 1))) (sl lbl 0))
      end
    end.
End sweep.

(** [acc] holds the needs of positions [k], [k+1], ... computed by this
    pass; [prev] the table of the previous pass, for the positions up to
    [k] (the targets of backward jumps: the nested switch on the extended
    tags of more than 245 constructors jumps back to its branches). *)
Fixpoint sweep (c : code) (prev : table) (k : nat) (acc : table) : table :=
  match k with
  | O => acc
  | S k' =>
      let p := Z.of_nat k' in
      let Tq q := if p <? q then nth (Z.to_nat (q - p - 1)) acc None else need prev q in
      sweep c prev k' (need_at c Tq p :: acc)
  end.

Definition eqb_needs (a b : option needs) : bool :=
  match a, b with
  | Some (n, z), Some (n', z') => (n =? n')%nat && (z =? z')%nat
  | None, None => true
  | _, _ => false
  end.

(** Passes until the table is stable (at most [fuel]). *)
Fixpoint sweeps (c : code) (fuel : nat) (prev : table) : table :=
  match fuel with
  | O => prev
  | S fuel =>
      let T := sweep c prev (length c) [] in
      if forallb (fun ab => eqb_needs ab.1 ab.2) (combine T prev) then T else sweeps c fuel T
  end.

(** The first pass reads the needs of the targets of backward jumps as
    [(0, 0)], the least needs, and the following passes grow them: the
    table of a cycle (MAKESWITCHBLOCK and the SWITCH it returns to when it
    forces a cofixpoint) is its least fixed point. *)
Definition need_table (c : code) : table := sweeps c 8 (repeat (Some (0, 0)%nat) (length c)).

(** ** Values *)

Section values.
  Context (T : table).

  Definition code_ok (cp : codeptr) : bool :=
    match cp with Cpos e => entry_ok T e | Caccumulate => true end.

  Fixpoint v_ok (v : value) : bool :=
    match v with
    | Vblock _ fs => forallb v_ok fs
    | Vclos cp _ fs => code_ok cp && forallb v_ok fs
    | Vinfix cps fs _ => forallb code_ok cps && forallb v_ok fs
    | Varray es d => forallb v_ok es && v_ok d
    | _ => true
    end.

  Definition item_ok (it : stack_item) : bool :=
    match it with SVal v => v_ok v | SRetAddr _ | SExtra _ => true end.

  (** The values of a cell of the store. *)
  Definition cell_ok (cl : cell) : bool :=
    v_ok (cell_atom cl) && forallb v_ok (cell_args cl).
End values.

(** The static check: the table, the global data, and the entry at
    position 0 (the interpreter starts with [CHECK_STACK(0)]). *)
Definition stack_ok (c : code) (gd : list value) : bool :=
  let T := need_table c in table_ok c T && forallb (v_ok T) gd && entry_ok T 0.

(** ** The ghost run *)

(** [check_bump] on decoded instructions. *)
Definition instr_bump (i : instr) (n n' c : nat) : nat :=
  match i with
  | Iapply _ | Iapply_short _ | Iappterm _ _ | Irestart => Nat.max c (n' + stack_threshold)
  | Iensurestackcapacity sz => Nat.max c (n + Z.to_nat sz + stack_threshold)
  | Imakeswitchblock _ _ _ _ | Iproj _ =>
      (* forcing a cofixpoint (the only case where the stack grows): the
         check of APPLY *)
      if (n <? n')%nat then Nat.max c (n' + stack_threshold) else c
  | Icheckint63 _ _ | Icheckint63g _ _ =>
      (* the call of the constant (the stack grows): the check of APPLY<k> *)
      if (n <? n')%nat then Nat.max c (n' + stack_threshold) else c
  | _ => c
  end.

(** The instruction forces a cofixpoint: MAKESWITCHBLOCK or PROJ, with a
    stack that grows from [n] to [n'] words. Its check comes before the
    arguments are pushed ([CHECK_STACK(nargs + 1)]), as RESTART's. *)
Definition is_force (i : instr) (n n' : nat) : bool :=
  match i with
  | Imakeswitchblock _ _ _ _ | Iproj _ => (n <? n')%nat
  | _ => false
  end.

Definition l2_bump (c : code) (s s' : state) (cap : nat) : nat :=
  match decode c (st_pc s) with
  | Some (i, _) => instr_bump i (length (st_sp s)) (length (st_sp s')) cap
  | None => cap
  end.

(** A step of L2 with the ghost capacity. *)
Definition cstep (c : code) (gd : list value) (x y : state * nat) : Prop :=
  step c gd x.1 = Some (Continue y.1) /\ y.2 = l2_bump c x.1 y.1 x.2.

(** PUSHACCMANY copies values (see the header): the words its loop
    copies, [sp[first + 1 - size] .. sp[first - 1]] (and [accu]). *)
Definition pam_ok (c : code) (s : state) : Prop :=
  forall first size p, decode c (st_pc s) = Some (Ipushaccmany first size, p) ->
    Forall (fun it => exists v, it = SVal v) (skipn (first + 1 - size) (firstn first (st_sp s))).

(** ** The invariant *)

(** Control at [ra] with [h] words on the stack and [rocq_extra_args]
    equal to [x] has the free words it needs. *)
Definition ret_ok (T : table) (ra : codeptr) (h x c : nat) : Prop :=
  match ra with
  | Cpos q => exists r, need T q = Some r /\ (h + pick r x + margin <= c)%nat
  | Caccumulate => (h + margin <= c)%nat
  end.
Arguments ret_ok : simpl never.

(** The [rocq_extra_args] saved in a frame, given the words below its
    return address. *)
Definition saved_extra (sp : stack) : nat :=
  match sp with _ :: SExtra x :: _ => x | _ => 0%nat end.

(** Every return address of the stack, when popped with its frame. *)
Fixpoint frames_ok (T : table) (sp : stack) (c : nat) : Prop :=
  match sp with
  | [] => True
  | SVal _ :: sp | SExtra _ :: sp => frames_ok T sp c
  | SRetAddr ra :: sp => ret_ok T ra (length sp - 2) (saved_extra sp) c /\ frames_ok T sp c
  end.

Record inv (T : table) (s : state) (c : nat) : Prop := {
  inv_pc : ret_ok T (st_pc s) (length (st_sp s)) (st_extra s) c;
  inv_frames : frames_ok T (st_sp s) c;
  inv_accu : v_ok T (st_accu s);
  inv_env : v_ok T (st_env s);
  inv_stack : forallb (item_ok T) (st_sp s);
  inv_store : forallb (cell_ok T) (st_store s);
}.

(** ** Lemmas on the table *)

Section lemmas.
Context (T : table).

Lemma table_ok_need c q r : table_ok c T -> need T q = Some r -> need_ok c T q.
Proof.
rw /table_ok /need => /forallb_forall H. case: Z.ltb_spec => // Hq Hn.
have Hl : (Z.to_nat q < length T)%nat.
{ case: (Nat.lt_ge_cases (Z.to_nat q) (length T)) => // Hge. by rw nth_overflow in Hn. }
have := H (Z.to_nat q). rw Z2Nat.id //. apply. apply/in_seq. lia.
Qed.

Lemma pick_le (r r' : needs) d :
  (Z.of_nat r'.1 + d <= Z.of_nat r.1) -> (Z.of_nat r'.2 + d <= Z.of_nat r.2) ->
  forall x, Z.of_nat (pick r' x) + d <= Z.of_nat (pick r x).
Proof. by move=> H1 H2 [|x]. Qed.

Lemma succ_le_ret q d r h h' x c :
  succ_le T q d r -> Z.of_nat h' = Z.of_nat h + d -> (h + pick r x + margin <= c)%nat ->
  ret_ok T (Cpos q) h' x c.
Proof.
rw /succ_le /=. case E: (need T q) => [[n' z']|] // /andP [/Z.leb_le H1 /Z.leb_le H2] Hh Hc.
exists (n', z'). split=> //. move: (pick_le r (n', z') d H1 H2 x) Hc Hh. rw /margin. case: x => [|x] /=; lia.
Qed.

Lemma succ_le0_ret q d r h h' x c :
  succ_le0 T q d r -> Z.of_nat h' = Z.of_nat h + d -> (h + pick r x + margin <= c)%nat ->
  ret_ok T (Cpos q) h' 0 c.
Proof.
rw /succ_le0 /=. case E: (need T q) => [[n' z']|] // /andP [/Z.leb_le H1 /Z.leb_le H2] Hh Hc.
exists (n', z'). split=> //=. move: Hc Hh. rw /margin. case: x => [|x] /=; lia.
Qed.

Lemma need_le_ret q m h x c :
  need_le T q m -> Z.of_nat h + m + Z.of_nat margin <= Z.of_nat c -> ret_ok T (Cpos q) h x c.
Proof.
rw /need_le /=. case E: (need T q) => [[n' z']|] // /andP [/Z.leb_le H1 /Z.leb_le H2] Hc.
exists (n', z'). split=> //. rw /margin in Hc *. case: x => /= [|x]; lia.
Qed.

(** An entry, after a check. *)
Lemma code_ok_ret cp h x c : code_ok T cp -> (h + stack_threshold <= c)%nat -> ret_ok T cp h x c.
Proof.
case: cp => [e|] He Hc; last by move: Hc; rw /ret_ok /margin /stack_threshold; lia.
apply: (need_le_ret _ _ _ _ _ He). move: Hc. rw /entry_max /margin /stack_threshold. lia.
Qed.

Lemma ret_ok_mono ra h x c c' : ret_ok T ra h x c -> (c <= c')%nat -> ret_ok T ra h x c'.
Proof. rw /ret_ok. case: ra => [q [r [Hr Hc]]|] => [Hc'|Hc Hc']; [exists r; split=> //|]; lia. Qed.

Lemma frames_ok_mono sp c c' : frames_ok T sp c -> (c <= c')%nat -> frames_ok T sp c'.
Proof.
elim: sp => [|[v|ra|xx] sp IH] //= [H1 H2] Hc.
split; [exact: ret_ok_mono H1 Hc | exact: IH].
Qed.

Lemma frames_ok_vals vs sp c : frames_ok T (map SVal vs ++ sp) c <-> frames_ok T sp c.
Proof. by elim: vs. Qed.

Lemma frames_ok_skipn n sp c : frames_ok T sp c -> frames_ok T (skipn n sp) c.
Proof.
elim: n sp => [|n IH] [|[v|ra|xx] sp] //= H; apply: IH => //. by case: H.
Qed.

Lemma frames_ok_frame ra e x sp c :
  frames_ok T (frame ra e x ++ sp) c <-> ret_ok T ra (length sp) x c /\ frames_ok T sp c.
Proof. rw /frame /=. have -> : (length sp - 0 = length sp)%nat by lia. done. Qed.

Lemma items_ok_vals vs sp : forallb (item_ok T) (map SVal vs ++ sp) = forallb (v_ok T) vs && forallb (item_ok T) sp.
Proof. elim: vs => //= v vs ->. by rw andbA. Qed.

Lemma items_ok_skipn n sp : forallb (item_ok T) sp -> forallb (item_ok T) (skipn n sp).
Proof. elim: n sp => [|n IH] [|it sp] //= /andP [_ H]. exact: IH. Qed.

Lemma items_ok_frame ra e x sp :
  forallb (item_ok T) (frame ra e x ++ sp) = v_ok T e && forallb (item_ok T) sp.
Proof. done. Qed.

Lemma nth_val_ok sp n v : forallb (item_ok T) sp -> nth_val sp n = Some v -> v_ok T v.
Proof.
rw /nth_val => /forallb_forall H. case E: nth_error => [[w| |]|] // [<-].
exact: (H _ (nth_error_In _ _ E)).
Qed.

Lemma field_ok v n w : v_ok T v -> field v n = Some w -> v_ok T w.
Proof.
case: v => //= [t fs|cp info fs|cps fs j] H.
- move=> E. exact: (proj1 (forallb_forall _ _) H _ (nth_error_In _ _ E)).
- case: n => [|[|n]] //= => [[<-]//|E]. move: H => /andP [_ /forallb_forall H].
  exact: (H _ (nth_error_In _ _ E)).
- rw /rec_field. case: ifP => _; first by case: ifP => // _ [<-].
  move: H => /andP [_ /forallb_forall H] E. exact: (H _ (nth_error_In _ _ E)).
Qed.

(** OFFSETCLOSURE and GRABREC move a pointer inside its block. *)
Lemma offset_closure_ok v ofs w : v_ok T v -> offset_closure v ofs = Some w -> v_ok T w.
Proof.
rw /offset_closure. case: ifP => _; first by case: v => //= > H [<-].
case: v => //= cps fs i H. case: ifP => // _ [<-]. done.
Qed.

Lemma fields_from_ok v k n vs : v_ok T v -> fields_from v k n = Some vs -> forallb (v_ok T) vs.
Proof.
move=> Hv. elim: n k vs => [|n IH] k vs /=; first by case=> <-.
case E: field => [w|] //. case E': fields_from => [ws|] // [<-] /=.
rw (field_ok _ _ _ Hv E). exact: IH E'.
Qed.

Lemma ret_ok_cap ra h x c : ret_ok T ra h x c -> (h + margin <= c)%nat.
Proof. rw /ret_ok. case: ra => [q [r [_ Hc]]|]; lia. Qed.

Lemma code_val_ok v cp : v_ok T v -> code_val v = Some cp -> code_ok T cp.
Proof.
case: v => //= [cp' info fs /andP [H _] [<-] //|cps fs i /andP [/forallb_forall H _] E|l _ [<-] //].
exact: (H _ (nth_error_In _ _ E)).
Qed.

Lemma fields_from_length v k n vs : fields_from v k n = Some vs -> length vs = n.
Proof.
elim: n k vs => [|n IH] k vs /=; first by case=> <-.
case: field => [w|] //. case E: fields_from => [ws|] // [<-] /=. by rw (IH _ _ E).
Qed.

Lemma vals_of (nw : stack) :
  Forall (fun it => exists v, it = SVal v /\ v_ok T v) nw ->
  exists vs, nw = map SVal vs /\ forallb (v_ok T) vs.
Proof.
elim: nw => [|it nw IH]; first by exists [].
move=> /Forall_cons_iff [[v [-> Hv]] /IH [vs [-> Hvs]]]. exists (v :: vs). by rw /= Hv.
Qed.

Lemma slice_ok sp k n ws : forallb (item_ok T) sp -> slice sp k n = Some ws ->
  forallb (v_ok T) (map item_value ws).
Proof.
rw /slice => /(items_ok_skipn k) H. case: Nat.eqb => // [[<-]].
move: (skipn k sp) H => l. elim: n l => [|n IH] [|it l] //= /andP [Hi Hl].
rw (IH _ Hl) andbT. by case: it Hi.
Qed.

Lemma saved_stack_ok a sp sz v : forallb (item_ok T) sp -> saved_stack a sp sz = Some v -> v_ok T v.
Proof.
move=> Hs. case: sz => [|sz] /=; first by case=> <-.
case: is_tailrec_switch => [b|] //. case E: slice => [ws|] // [<-] /=. exact: slice_ok E.
Qed.

(** Popping a frame: the frame's need, and its saved [env]. *)
Lemma pop_frame_ok sp ra e x sp' c :
  pop_frame sp = Some (ra, e, x, sp') -> frames_ok T sp c -> forallb (item_ok T) sp ->
  ret_ok T ra (length sp') x c /\ frames_ok T sp' c /\ v_ok T e /\ forallb (item_ok T) sp'.
Proof.
move=> /pop_frame_inv -> /= [H1 H2] /andP [He Hs].
move: H1. have -> : (length sp' - 0 = length sp')%nat by lia.
done.
Qed.

(** The words PUSHACCMANY's loop pushes in [k] iterations are among the
    words [first + 1 - k .. first] it starts from. *)
Lemma fill_inv_win (P : stack_item -> Prop) first k sp sp' :
  pushaccmany_fill first k sp = Some sp' -> Forall P (skipn (first + 1 - k) (firstn (S first) sp)) ->
  exists nw, sp' = nw ++ sp /\ length nw = k /\ Forall P nw.
Proof.
move=> E HP.
suff H : forall j sp1, (j <= k)%nat -> pushaccmany_fill first j sp = Some sp1 ->
    exists nw, sp1 = nw ++ sp /\ length nw = j /\ Forall P nw by exact: H k sp' (le_n k) E.
elim=> [|j IH] sp1 Hj /=; first by case=> <-; exists []; split.
case E1: pushaccmany_fill => [sp2|] //. case Ei: nth_error => [it|] // [<-].
case: (IH _ ltac:(lia) E1) => nw [Esp [Hl Hin]]; subst sp2. exists (it :: nw). split=> //.
split; first by rw /= Hl.
constructor=> //.
case: (Nat.lt_ge_cases first (length nw)) => Hf.
- rw nth_error_app1 // in Ei. exact: (proj1 (Forall_forall _ _) Hin _ (nth_error_In _ _ Ei)).
- rw nth_error_app2 // in Ei. apply: (proj1 (Forall_forall _ _) HP).
  apply: (nth_error_In _ (first - length nw - (first + 1 - k))).
  rw nth_error_skipn nth_error_firstn.
  have -> : (first + 1 - k + (first - length nw - (first + 1 - k)) = first - length nw)%nat by lia.
  case: Nat.ltb_spec => //. lia.
Qed.

Lemma fill_inv (P : stack_item -> Prop) first k sp sp' :
  pushaccmany_fill first k sp = Some sp' -> Forall P (firstn (S first) sp) ->
  exists nw, sp' = nw ++ sp /\ length nw = k /\ Forall P nw.
Proof.
move=> E HP. apply: (fill_inv_win _ _ _ _ _ E). apply/Forall_forall => it Hin.
apply: (proj1 (Forall_forall _ _) HP). rw -(firstn_skipn (first + 1 - k) (firstn (S first) sp)).
apply: in_or_app. by right.
Qed.

#[local] Lemma forallb_nth_error A (f : A -> bool) l n x : forallb f l -> nth_error l n = Some x -> f x.
Proof. move=> /forallb_forall H E. exact: H _ (nth_error_In _ _ E). Qed.

#[local] Lemma forallb_skipn A (f : A -> bool) n l : forallb f l -> forallb f (skipn n l).
Proof. by rw -{1}(firstn_skipn n l) forallb_app => /andP []. Qed.

(** The words of a cell of the store. *)
Lemma cell_words_ok σ l cl :
  forallb (cell_ok T) σ -> nth_error σ l = Some cl ->
  v_ok T (cell_atom cl) /\ forallb (v_ok T) (cell_args cl).
Proof. by move=> Hσ E; have /andP [] := forallb_nth_error _ _ _ _ _ Hσ E. Qed.

(** A field read in the store. *)
Lemma sfield_ok σ v n w :
  forallb (cell_ok T) σ -> v_ok T v -> sfield σ v n = Some w -> v_ok T w.
Proof.
move=> Hσ. case: v => [k|t fs|cp i fs|cp|cp|k|cps fs j|cps|l|xn|? ?|?] Hv; try exact: field_ok Hv.
rw /sfield. case E: nth_error => [cl|] //. have [Hat Hargs] := cell_words_ok _ _ _ Hσ E.
case: n => [|[|n]] // => [[<-]//|E'].
apply: (forallb_nth_error _ _ (cell_atom cl :: cell_args cl) _ _ _ E'). by rw /= Hat.
Qed.

(** The words of a closure block. *)
Lemma closure_words_ok σ v cp info fs :
  forallb (cell_ok T) σ -> v_ok T v -> closure_words σ v = Some (cp, info, fs) ->
  code_ok T cp /\ forallb (v_ok T) fs.
Proof.
move=> Hσ. case: v => //= [cp' i' fs' /andP [H1 H2] [<- _ <-] //|l _].
case E: nth_error => [cl|] // [<- _ <-]. have [Hat Hargs] := cell_words_ok _ _ _ Hσ E.
by rw /= Hat.
Qed.

Lemma accu_args_ok σ v args :
  forallb (cell_ok T) σ -> v_ok T v -> accu_args σ v = Some args -> forallb (v_ok T) args.
Proof.
move=> Hσ. case: v => //= [cp i [|a fs] //= /andP [_ /andP [_ H]] [<-] //|l _].
case E: nth_error => [cl|] //= [<-]. by have [] := cell_words_ok _ _ _ Hσ E.
Qed.

(** The accumulator block of ACCUMULATE. *)
Lemma alloc_accu_ok σ cp info fs v σ' :
  forallb (cell_ok T) σ -> code_ok T cp -> forallb (v_ok T) fs ->
  alloc_accu σ cp info fs = (v, σ') -> v_ok T v /\ forallb (cell_ok T) σ'.
Proof.
move=> Hσ Hcp. rw /alloc_accu. case: fs => [|a args] /=; first by move=> _ [<- <-]; rw /= Hcp.
move=> /andP [Ha Hargs]. case: ifP => _ [<- <-]; last by rw /= Hcp Ha Hargs.
by rw forallb_app Hσ /= /cell_ok /= Ha Hargs.
Qed.

Lemma set_atom_ok σ l a σ' :
  forallb (cell_ok T) σ -> v_ok T a -> set_atom σ l a = Some σ' -> forallb (cell_ok T) σ'.
Proof.
move=> Hσ Ha. rw /set_atom. case E: nth_error => [cl|] // [<-].
have [_ Hargs] := cell_words_ok _ _ _ Hσ E.
rw forallb_app forallb_firstn //.
rw (_ : forallb _ (_ :: _) = cell_ok T (mkCell a (cell_args cl)) && forallb (cell_ok T) (skipn (S l) σ)) //.
by rw forallb_skipn // andbT /cell_ok /= Ha Hargs.
Qed.

Lemma refs_ok ls : forallb (v_ok T) (map Vref ls).
Proof. by elim: ls. Qed.

End lemmas.

(** ** One step *)

Section step.
Context (c : code) (gd : list value) (T : table).
Hypothesis Htab : table_ok c T.
Hypothesis Hgd : forallb (v_ok T) gd.

Lemma inv_cap s cap : inv T s cap -> (length (st_sp s) + margin <= cap)%nat.
Proof. case=> H *. exact: ret_ok_cap H. Qed.

Local Ltac zify_len := rw ?length_app ?length_map ?length_skipn ?length_cons /=.

(** ACCUMULATE, from [Caccumulate] or from a position. *)
Lemma inv_accumulate p p0 sp accu env extra σ cap s' :
  inv T (mkState p sp accu env extra σ) cap ->
  exec c gd Iaccumulate p0 (mkState p sp accu env extra σ) = Some (Continue s') -> inv T s' cap.
Proof.
case=> /= Hpc Hfr Ha He Hs Hst.
case Ew: closure_words => [[[cp info] fs]|] //.
case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] //.
case Eal: alloc_accu => [v σ'] [<-].
case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
move: Hfr Hs. rw frames_ok_vals items_ok_vals => Hfr /andP [Hargs Hs].
case: (pop_frame_ok _ _ _ _ _ _ _ E2 Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
have [Hcp Hfs] := closure_words_ok _ _ _ _ _ _ Hst He Ew.
have Hall : forallb (v_ok T) (fs ++ args) by rw forallb_app Hfs.
have [Hv Hσ'] := alloc_accu_ok _ _ _ _ _ _ _ Hst Hcp Hall Eal.
by constructor.
Qed.

(** MAKESWITCHBLOCK and PROJ forcing a cofixpoint: the call of the
    closure [f] of its body, after the stack check. *)
Lemma inv_force q ra sp accu env extra σ cap r atom f cp args :
  need T q = Some r -> (length sp + pick r extra + margin <= cap)%nat ->
  inv T (mkState (Cpos q) sp accu env extra σ) cap ->
  ret_ok T (Cpos ra) (length sp) extra cap ->
  sfield σ accu 2 = Some atom -> field atom 0 = Some f -> code_val f = Some cp ->
  accu_args σ accu = Some args ->
  let sp' := SVal accu :: map SVal args ++ frame (Cpos ra) env extra ++ sp in
  inv T (mkState cp sp' accu f (length args) σ) (Nat.max cap (length sp' + stack_threshold)).
Proof.
move=> _ _ [/= _ Hfr Ha He Hs Hst] Hra E1 Ef Ec Eargs.
have Hf : v_ok T f := field_ok _ _ _ _ (sfield_ok _ _ _ _ _ Hst Ha E1) Ef.
have Hargs := accu_args_ok _ _ _ _ Hst Ha Eargs.
constructor=> //=.
- apply: code_ok_ret; [exact: code_val_ok Hf Ec | exact: Nat.le_max_r].
- rw frames_ok_vals. apply/frames_ok_frame.
  split; [apply: ret_ok_mono Hra _ | apply: frames_ok_mono Hfr _]; exact: Nat.le_max_l.
- by rw Ha items_ok_vals Hargs /= He Hs.
Qed.

(** CLOSURECOFIX. *)
Lemma inv_closurecofix q p sp accu env extra σ cap r nvars start typlbls lbls s' :
  need T q = Some r -> (length sp + pick r extra + margin <= cap)%nat ->
  (length lbls + 2 <=? r.1)%nat && (length lbls + 2 <=? r.2)%nat &&
    succ_le T p (- Z.of_nat (nvars - 1)) r && forallb (entry_ok T) lbls ->
  inv T (mkState (Cpos q) sp accu env extra σ) cap ->
  exec c gd (Iclosurecofix nvars start typlbls lbls) p (mkState (Cpos q) sp accu env extra σ)
    = Some (Continue s') ->
  inv T s' cap.
Proof.
move=> Hr Hc /andP [/andP [_ Hok] Hlbl] [/= _ Hfr Ha He Hs Hst]. case: ifP => // _.
case E: pop_vals => [[fvs sp2]|] // [<-].
have [Esp Hl] := pop_vals_inv _ _ _ _ E.
have Hs1 : forallb (item_ok T) (if nvars is O then sp else SVal accu :: sp) by case: (nvars) => //=; rw Ha Hs.
have Hfr1 : frames_ok T (if nvars is O then sp else SVal accu :: sp) cap by case: (nvars).
have Hl1 : length (if nvars is O then sp else SVal accu :: sp) = (length sp + (if nvars is O then 0 else 1))%nat
  by case: (nvars) => /=; lia.
move: Hs1 Hfr1 Hl1. rw Esp frames_ok_vals items_ok_vals => /andP [Hfvs Hs2] Hfr2 Hl1.
constructor=> //=.
- apply: succ_le_ret Hok _ Hc. move: Hl1. zify_len. case: (nvars) Hl => [|k] Hl /=; lia.
- rw forallb_app Hst /=. move: (map Vref _) (refs_ok T (seq (length σ) (length lbls))) => rs Hrs.
  elim: (lbls) Hlbl => //= l ls IH /andP [Hl0 /IH ->].
  by rw /cell_ok /= Hl0 !forallb_app Hrs Hfvs.
Qed.

(** SETFIELD. *)
Lemma inv_setfield q p sp accu env extra σ cap r n s' :
  need T q = Some r -> (length sp + pick r extra + margin <= cap)%nat ->
  succ_le T p (- 1) r ->
  inv T (mkState (Cpos q) sp accu env extra σ) cap ->
  exec c gd (Isetfield n) p (mkState (Cpos q) sp accu env extra σ) = Some (Continue s') ->
  inv T s' cap.
Proof.
move=> Hr Hc Hok [/= _ Hfr Ha He Hs Hst].
case: accu Ha => // l Ha. case: n => [|[|[|n]]] //. case: sp Hc Hfr Hs => [|[a|ra|?] sp] // Hc /= Hfr /andP [Hva Hs].
case E: set_atom => [σ'|] // [<-].
constructor=> //=; last exact: set_atom_ok Hst Hva E.
apply: (succ_le_ret _ _ _ _ (S (length sp)) _ _ _ Hok _ Hc). lia.
Qed.

Lemma exec_switch nc nb p s s' :
  0 <= nc -> 0 <= nb -> exec c gd (Iswitch nc nb) p s = Some (Continue s') ->
  exists idx ofs, 0 <= idx < nc + nb /\ fetch c (p + idx) = Some ofs /\
    s' = mkState (Cpos (p + ofs)) (st_sp s) (st_accu s) (st_env s) (st_extra s) (st_store s).
Proof.
case: s => pc sp accu env extra σ Hnc Hnb. rw /exec.
have Hfin : forall idx, 0 <= idx < nc + nb ->
    (if fetch c (p + idx) is Some ofs then Some (Continue (mkState (Cpos (p + ofs)) sp accu env extra σ))
     else None) = Some (Continue s') ->
    exists idx ofs, 0 <= idx < nc + nb /\ fetch c (p + idx) = Some ofs /\
      s' = mkState (Cpos (p + ofs)) sp accu env extra σ.
{ move=> idx Hi. case Eo: fetch => [ofs|] // [<-]. by exists idx, ofs. }
case: accu Hfin => [n|t fs|cp i fs|cp|cp|k|cps fs i|cps|l|xn|? ?|?] Hfin //=.
- case: ifP => // /andP [/Z.leb_le H1 /Z.ltb_lt H2]. apply: Hfin. lia.
- case: ifP => // /andP [/Z.leb_le H1 /Z.ltb_lt H2]. apply: Hfin. lia.
- case: ifP => // /Z.ltb_lt H. apply: Hfin. lia.
- case: ifP => // /Z.ltb_lt H. apply: Hfin. rw /abstract_tag in H *. lia.
- case: ifP => // /Z.ltb_lt H. apply: Hfin. lia.
Qed.

(** PROJ has one operand. *)
Lemma decode_proj q n p : decode c (Cpos q) = Some (Iproj n, p) -> p - 2 = q.
Proof.
rw /decode. case: fetch => [w|] //. case: opcode_of_word => [op|] //.
destruct op; cbn iota beta zeta;
  repeat match goal with
         | |- context [fetch_count ?c ?q] => destruct (fetch_count c q); cbn iota beta zeta
         | |- context [fetch_labels ?c ?o ?k ?n] => destruct (fetch_labels c o k n); cbn iota beta zeta
         | |- context [fetch ?c ?q] => destruct (fetch c q); cbn iota beta zeta
         | |- context [grab_instr ?w] => rw /grab_instr; destruct (Z.ltb w 0)
         | |- context [if ?b then _ else _] => destruct b
         end;
  move=> H; try discriminate H.
injection H as _ <-. lia.
Qed.

Lemma arr_exec_vok op args r : forallb (v_ok T) args -> arr_exec op args = Some r -> v_ok T r.
Proof.
move=> /forallb_forall H. apply: (arr_exec_pres (fun v => v_ok T v)).
- by move=> es d /Forall_forall Hes Hd /=; rw Hd andbT; apply/forallb_forall.
- by move=> es d /= /andP [/forallb_forall Hes Hd]; split => //; apply/Forall_forall.
- by [].
- by move=> fs /= /forallb_forall Hfs; apply/Forall_forall.
- exact/Forall_forall.
Qed.

Lemma inv_step s cap i p s' :
  pam_ok c s -> inv T s cap ->
  decode c (st_pc s) = Some (i, p) -> exec c gd i p s = Some (Continue s') ->
  (i <> Irestart -> is_force i (length (st_sp s)) (length (st_sp s')) = false ->
   (length (st_sp s') + margin <= cap)%nat) /\
  inv T s' (instr_bump i (length (st_sp s)) (length (st_sp s')) cap).
Proof.
case: s => pc sp accu env extra σ Hpam Hinv Hd Hex.
(* the instructions that do not raise the capacity *)
have Hplain : instr_bump i (length sp) (length (st_sp s')) cap = cap ->
    inv T s' cap -> (i <> Irestart -> is_force i (length sp) (length (st_sp s')) = false ->
                     (length (st_sp s') + margin <= cap)%nat) /\
    inv T s' (instr_bump i (length sp) (length (st_sp s')) cap).
{ move=> -> H. split=> // _ _. exact: inv_cap H. }
case: (Hinv) => /= Hpc Hfr Ha He Hs Hst.
case: pc Hpam Hinv Hd Hex Hpc => [q|] Hpam Hinv Hd Hex Hpc; last first.
{ case: Hd => Ei Ep; subst i p. apply: Hplain => //. exact: inv_accumulate Hinv Hex. }
case: Hpc => r [Hr Hc]. have := table_ok_need _ _ _ _ Htab Hr. rw /need_ok Hr Hd => Hok.
have {}Hpam : forall first size p', decode c (Cpos q) = Some (Ipushaccmany first size, p') ->
    Forall (fun it => exists v, it = SVal v) (skipn (first + 1 - size) (firstn first sp)) := Hpam.
clear Hinv.
have Hsw : forall nc nb, exec c gd (Iswitch nc nb) p (mkState (Cpos q) sp accu env extra σ) = Some (Continue s') ->
    0 <= nc -> 0 <= nb ->
    exists idx ofs, 0 <= idx < nc + nb /\ fetch c (p + idx) = Some ofs /\
      s' = mkState (Cpos (p + ofs)) sp accu env extra σ.
{ move=> nc nb Hx Hnc Hnb. exact: exec_switch Hnc Hnb Hx. }
case: i Hd Hex Hok Hplain => /=.
(* Iacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [(apply: succ_le_ret Hok _ Hc; lia) | exact: nth_val_ok Hs E].
(* Ipush *)
- move=> Hd [<-] Hok Hp. apply: Hp => //. constructor=> //=; [|by rw Ha Hs].
  apply: succ_le_ret Hok _ Hc. lia.
(* Ipushacc *)
- move=> n Hd. case E: nth_val => [v|] // [<-] Hok Hp. apply: Hp => //.
  have Hs' : forallb (item_ok T) (SVal accu :: sp) by rw /= Ha Hs.
  constructor=> //=; [|exact: nth_val_ok Hs' E]. apply: succ_le_ret Hok _ Hc. lia.
(* Ipushaccmany *)
- move=> first [|size] Hd //.
  case E1: pushaccmany_fill => [sp'|] //. case E2: nth_val => [v|] // [<-] Hok Hp. apply: Hp => //.
  have HP : Forall (fun it => exists v, it = SVal v /\ v_ok T v)
      (skipn (first + 1 - size) (firstn (S first) (SVal accu :: sp))).
  { have Hok' : forall l, Forall (fun it => exists v, it = SVal v) l -> forallb (item_ok T) l ->
        Forall (fun it => exists v, it = SVal v /\ v_ok T v) l.
    { elim=> //= it l IH /Forall_cons_iff [[v' Ev] /IH H] /andP [Hi Hl].
      constructor; last exact: H Hl. exists v'. by subst it. }
    have Hsf : forall m, forallb (item_ok T) (skipn m (firstn first sp)).
    { move=> m. move: Hs. rw -{1}(firstn_skipn first sp) forallb_app => /andP [Hs1 _].
      move: Hs1. rw -{1}(firstn_skipn m (firstn first sp)) forallb_app. by case/andP. }
    have := Hpam _ _ _ Hd. rw firstn_cons.
    case E: (first + 1 - size)%nat => [|m] /=.
    - have -> : (first + 1 - S size = 0)%nat by lia. rw skipn_O => H.
      constructor; first by exists accu. apply: Hok' H _. by have := Hsf 0%nat; rw skipn_O.
    - have -> : (first + 1 - S size = m)%nat by lia. move=> H. exact: Hok' H (Hsf m). }
  rw (_ : (S size - 1 = size)%nat) in E1; first lia.
  case: (fill_inv_win _ _ _ _ _ E1 HP) => nw [Esp' [Hl /vals_of [vs [Enw Hvs]]]]. subst sp' nw.
  have Hs' : forallb (item_ok T) (map SVal vs ++ SVal accu :: sp) by rw items_ok_vals Hvs /= Ha Hs.
  constructor=> //=; [|by rw frames_ok_vals|exact: nth_val_ok Hs' E2].
  apply: succ_le_ret Hok _ Hc. zify_len. rw length_map in Hl. lia.
(* Ipop *)
- move=> n Hd. case E: drop => [sp1|] // [<-] Hok Hp. apply: Hp => //.
  case: (drop_inv _ _ _ E) => -> Hn.
  constructor=> //=; [|exact: frames_ok_skipn|exact: items_ok_skipn].
  apply: succ_le_ret Hok _ Hc. rw length_skipn. lia.
(* Ienvacc *)
- move=> n Hd. case E: field => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [(apply: succ_le_ret Hok _ Hc; lia) | exact: field_ok He E].
(* Ipushenvacc *)
- move=> n Hd. case E: field => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [|exact: field_ok He E|by rw Ha Hs]. apply: succ_le_ret Hok _ Hc. lia.
(* Ipushenvaccmany *)
- move=> first [|size] Hd //.
  case E1: field => [v|] //. case E2: fields_from => [vs|] // [<-] Hok Hp. apply: Hp => //.
  have Hl := fields_from_length _ _ _ _ E2.
  constructor=> //=; [|by rw frames_ok_vals|exact: field_ok He E1|].
  + apply: succ_le_ret Hok _ Hc. zify_len. lia.
  + by rw items_ok_vals (fields_from_ok _ _ _ _ _ He E2) /= Ha Hs.
(* Ipush_retaddr *)
- move=> ra Hd [<-] /andP [Hok1 Hok2] Hp. apply: Hp => //.
  constructor=> //=; [| |by rw He Hs].
  + apply: succ_le0_ret Hok1 _ Hc. rw /frame /=. lia.
  + rw Nat.sub_0_r. split=> //. apply: succ_le_ret Hok2 _ Hc. lia.
(* Iapply *)
- move=> [|n] Hd //. case E: code_val => [cp|] // [<-] _ _.
  have Hc0 : (length sp + margin <= cap)%nat by lia.
  split=> [_|] //=. constructor=> //=.
  + apply: code_ok_ret; [exact: code_val_ok Ha E | exact: Nat.le_max_r].
  + apply: frames_ok_mono Hfr _. lia.
(* Iapply_short *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E: code_val => [cp|] // [<-].
  move=> /andP [/andP [H1 H2] Hok] _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp Hl. subst sp.
  move: Hfr Hs. rw frames_ok_vals items_ok_vals => Hfr /andP [Hargs Hs].
  have H1' : (3 <= r.1)%nat by move: H1; case: (r.1) => [|[|[|?]]] //= _; lia.
  have H2' : (3 <= r.2)%nat by move: H2; case: (r.2) => [|[|[|?]]] //= _; lia.
  have Hpk : (3 <= pick r extra)%nat by case: (extra).
  move: Hc. zify_len => Hc.
  split=> /=; first by move=> _; rw /frame; zify_len; lia.
  constructor=> //=.
  + apply: code_ok_ret; [exact: code_val_ok Ha E | zify_len; lia].
  + rw frames_ok_vals. apply/frames_ok_frame. split; last by apply: frames_ok_mono Hfr _; lia.
    apply: ret_ok_mono; last by apply: Nat.le_max_l.
    apply: succ_le_ret Hok _ Hc. lia.
  + by rw items_ok_vals Hargs /= He Hs.
(* Iappterm *)
- move=> [|n] slot Hd //. case: (Nat.leb_spec (S n) slot) => // Hn.
  case E1: pop_vals => [[args sp1]|] //. case E2: drop => [sp2|] //. case E: code_val => [cp|] // [<-] _ _.
  case: (pop_vals_inv _ _ _ _ E1) => Esp Hl. subst sp. case: (drop_inv _ _ _ E2) => -> Hd2.
  move: Hfr Hs. rw frames_ok_vals items_ok_vals => Hfr /andP [Hargs Hs]. move: Hc. zify_len => Hc.
  split=> /=; first by move=> _; zify_len; lia.
  constructor=> //=.
  + apply: code_ok_ret; [exact: code_val_ok Ha E | zify_len; lia].
  + rw frames_ok_vals. apply: frames_ok_skipn. apply: frames_ok_mono Hfr _. lia.
  + by rw items_ok_vals Hargs (items_ok_skipn _ _ _ Hs).
(* Ireturn *)
- move=> n Hd. case E1: drop => [sp1|] //. case: (drop_inv _ _ _ E1) => Esp1 Hn. subst sp1.
  clear Hsw. case: extra Hc => [|e] Hc.
  + case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-] _ Hp. apply: Hp => //.
    case: (pop_frame_ok _ _ _ _ _ _ _ E2 (frames_ok_skipn _ _ _ _ Hfr) (items_ok_skipn _ _ _ Hs))
      => Hra [Hfr2 [Hve Hs2]].
    by constructor.
  + case E: code_val => [cp|] // [<-] /Z.leb_le Hok Hp. apply: Hp => //.
    constructor=> //=; [|exact: frames_ok_skipn|exact: items_ok_skipn].
    apply: code_ok_ret; first exact: code_val_ok Ha E.
    move: Hc Hok. rw length_skipn /= /entry_max /margin /stack_threshold. lia.
(* Irestart *)
- move=> Hd. clear Hsw. case: env He => //= cp info [|e args] He //= [<-] Hok _.
  move: He => /andP [Hcp /andP [He Hargs]].
  split; first done. constructor=> //=.
  + apply: (need_le_ret _ _ _ _ _ _ Hok). zify_len. rw /margin /stack_threshold /entry_max. lia.
  + rw frames_ok_vals. apply: frames_ok_mono Hfr _. lia.
  + by rw items_ok_vals Hs andbT; exact Hargs.
(* Igrab *)
- move=> n Hd. case: (Nat.leb_spec n extra) => Hn.
  + case=> <- /andP [/andP [Hok1 Hok2] _] Hp. apply: Hp => //. constructor=> //=.
    rw /ret_ok. move: Hok1 Hok2. rw /need_le.
    case E: (need T p) => [[n' z']|] // /andP [/Z.leb_le H1 /Z.leb_le H2] H3.
    exists (n', z'). split=> //. move: Hc. rw /margin.
    clear Hsw. case: extra Hn => [|e] Hn Hc.
    * have En : n = 0%nat by lia. subst n.
      have H3' : (z' <= r.2)%nat by move: H3; case: (Nat.leb_spec z' r.2).
      rw Nat.sub_0_r /=. move: Hc => /=. lia.
    * move: Hc => /= Hc. case: n Hd Hn H3 => [|l] _ Hn _ /=; first lia. case: (e - l)%nat => /=; lia.
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> /andP [_ Hok3] Hp. apply: Hp => //.
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hfr Hs. rw frames_ok_vals items_ok_vals => Hfr /andP [Hargs Hs].
    case: (pop_frame_ok _ _ _ _ _ _ _ E2 Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
    constructor=> //=. by rw Hok3 He Hargs.
(* Igrabneg *)
- move=> n Hd [<-] Hok Hp. apply: Hp => //. constructor=> //=.
  apply: (need_le_ret _ _ _ _ _ _ Hok). move: Hc. rw /margin.
  case: (extra) => /= [|x]; lia.
(* Iclosure *)
- move=> nv lbl Hd. case E: pop_vals => [[fvs sp2]|] // [<-] /andP [Hok Hlbl] Hp. apply: Hp => //.
  have [Esp Hl] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb (item_ok T) (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  have Hfr1 : frames_ok T (if nv is O then sp else SVal accu :: sp) cap by case: (nv).
  have Hl1 : length (if nv is O then sp else SVal accu :: sp) = (length sp + (if nv is O then 0 else 1))%nat
    by case: (nv) => /=; lia.
  move: Hs1 Hfr1 Hl1. rw Esp frames_ok_vals items_ok_vals => /andP [Hfvs Hs2] Hfr2 Hl1.
  constructor=> //=; last by rw Hlbl Hfvs.
  apply: succ_le_ret Hok _ Hc. move: Hl1. zify_len. case: (nv) Hl => [|k] Hl /=; lia.
(* Imakeblock *)
- move=> [|k] tag Hd; case: andb => //.
  + case=> <- Hok Hp. apply: Hp => //. constructor=> //=. (apply: succ_le_ret Hok _ Hc; lia).
  + case E: pop_vals => [[fs sp1]|] // [<-] Hok Hp. apply: Hp => //.
    case: (pop_vals_inv _ _ _ _ E) => Esp Hl. subst sp.
    move: Hfr Hs. rw frames_ok_vals items_ok_vals => Hfr /andP [Hfs Hs].
    constructor=> //=; last by rw Ha Hfs.
    apply: succ_le_ret Hok _ Hc. zify_len. lia.
(* Iswitch *)
- move=> nc nb Hd Hx Hok Hp.
  move: Hok. rw /switch_ok => /andP [/andP [/andP [/Z.leb_le Hnc /Z.leb_le Hnb] _] /forallb_forall Hok].
  case: (Hsw _ _ Hx Hnc Hnb) => idx [ofs [Hi [Eo Es]]]. subst s'. apply: Hp => //.
  have Hj : In (Z.to_nat idx) (seq 0 (Z.to_nat (nc + nb))) by apply/in_seq; lia.
  have := Hok _ Hj. have -> : Z.of_nat (Z.to_nat idx) = idx by lia. rw Eo => Hl.
  constructor=> //=. apply: succ_le_ret Hl _ Hc. lia.
(* Ipushfields *)
- move=> n Hd. case E: fields_from => [vs|] // [<-] Hok Hp. apply: Hp => //.
  have Hl := fields_from_length _ _ _ _ E.
  constructor=> //=; [|by rw frames_ok_vals|by rw items_ok_vals (fields_from_ok _ _ _ _ _ Ha E) Hs].
  apply: succ_le_ret Hok _ Hc. zify_len. lia.
(* Igetfield *)
- move=> n Hd. case E: sfield => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [apply: succ_le_ret Hok _ Hc; lia | exact: sfield_ok Hst Ha E].
(* Iensurestackcapacity *)
- move=> sz Hd [<-] /andP [/Z.leb_le Hsz Hok] _. split=> [_|] /=; first by move: Hc; rw /margin; lia.
  constructor=> //=; [|apply: frames_ok_mono Hfr _; lia].
  apply: (need_le_ret _ _ _ _ _ _ Hok). rw /margin /entry_max /stack_threshold. lia.
(* Iconst *)
- move=> n Hd [<-] Hok Hp. apply: Hp => //. constructor=> //=. apply: succ_le_ret Hok _ Hc. lia.
(* Ipushconst *)
- move=> n Hd [<-] Hok Hp. apply: Hp => //. constructor=> //=; [|by rw Ha Hs].
  apply: succ_le_ret Hok _ Hc. lia.
(* Igetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [apply: succ_le_ret Hok _ Hc; lia|].
  exact: (proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E)).
(* Ipushgetglobal *)
- move=> n Hd. case E: nth_error => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [apply: succ_le_ret Hok _ Hc; lia| |by rw Ha Hs].
  exact: (proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E)).
(* Iaccumulate *)
- move=> Hd Hx _ Hp. apply: Hp => //.
  have Hinv0 : inv T (mkState (Cpos q) sp accu env extra σ) cap by split=> //; rw /ret_ok; exists r.
  exact: (inv_accumulate (Cpos q) _ sp accu env extra σ _ _ Hinv0 Hx).
(* Imakeswitchblock *)
- move=> typlbl swlbl annot sz Hd. case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
  have Hinv0 : inv T (mkState (Cpos q) sp accu env extra σ) cap by split=> //; rw /ret_ok; exists r.
  case: ifP => _.
  { (* forcing a cofixpoint *)
    case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
    move=> [<-] /andP [_ Hok] _ /=.
    have Hra : ret_ok T (Cpos swlbl) (length sp) extra cap by apply: succ_le_ret Hok _ Hc; lia.
    have -> : (length sp <? S (length (map SVal args ++ frame (Cpos swlbl) env extra ++ sp)))%nat = true
      by apply: (proj2 (Nat.ltb_lt _ _)); rw !length_app; lia.
    split; last exact: (inv_force _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc Hinv0 Hra E1 Ef Ec Eargs).
    by []. }
  case: ifP => _.
  { (* an evaluated cofixpoint *)
    case Ef: field => [res|] // [<-] /andP [_ Hok] Hp. apply: Hp; first by rw /= Nat.ltb_irrefl.
    constructor=> //=; first by apply: succ_le_ret Hok _ Hc; lia.
    exact: field_ok (sfield_ok _ _ _ _ _ Hst Ha E1) Ef. }
  case E3: nth_error => [a|] //. case E4: saved_stack => [sv|] // [<-] /andP [Hok _] Hp.
  apply: Hp; first by rw /= Nat.ltb_irrefl.
  constructor=> //=; first by apply: succ_le_ret Hok _ Hc; lia.
  have Ha' : v_ok T a := proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E3).
  by rw Ha Ha' He (saved_stack_ok _ _ _ _ _ Hs E4).
(* Ibranch *)
- move=> lbl Hd [<-] Hok Hp. apply: Hp => //. constructor=> //=. apply: succ_le_ret Hok _ Hc. lia.
(* Imakeaccu *)
- move=> n Hd. case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
  move=> _ Hp. apply: Hp => //.
  case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
  move: Hfr Hs. rw frames_ok_vals items_ok_vals => Hfr /andP [Hargs Hs].
  case: (pop_frame_ok _ _ _ _ _ _ _ E2 Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
  constructor=> //=.
(* Iproj *)
- move=> n Hd.
  have Eq : p - 2 = q := decode_proj _ _ _ Hd.
  have Hinv0 : inv T (mkState (Cpos q) sp accu env extra σ) cap by split=> //; rw /ret_ok; exists r.
  case: ifP => _.
  + case E1: sfield => [atom|] //. case E2: tag_of => [t|] //.
    case: ifP => _.
    { case Ef: field => [f|] //. case Ec: code_val => [cp|] //. case Eargs: accu_args => [args|] //.
      move=> [<-] Hok _ /=. rw Eq.
      have Hra : ret_ok T (Cpos q) (length sp) extra cap by exists r.
      have -> : (length sp <? S (length (map SVal args ++ frame (Cpos q) env extra ++ sp)))%nat = true
        by apply: (proj2 (Nat.ltb_lt _ _)); rw !length_app; lia.
      split; last exact: (inv_force _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc Hinv0 Hra E1 Ef Ec Eargs).
      by []. }
    case: ifP => _.
    { case Ef: field => [res|] // [<-] Hok Hp. apply: Hp; first by rw /= Nat.ltb_irrefl.
      constructor=> //=; first by rw Eq; exists r.
      exact: field_ok (sfield_ok _ _ _ _ _ Hst Ha E1) Ef. }
    move=> -[<-] Hok Hp. apply: Hp; first by rw /= Nat.ltb_irrefl.
    constructor=> //=; first by apply: succ_le_ret Hok _ Hc; lia.
    by rw Ha.
  + case E: field => [v|] // [<-] Hok Hp. apply: Hp; first by rw /= Nat.ltb_irrefl.
    constructor=> //=; [apply: succ_le_ret Hok _ Hc; lia | exact: field_ok Ha E].
(* Iclosurerec *)
- move=> nv start tl lbls Hd. case: ifP => // _.
  case E: pop_vals => [[fvs sp2]|] // [<-] /andP [Hok Hlbl] Hp. apply: Hp => //.
  have [Esp Hl] := pop_vals_inv _ _ _ _ E.
  have Hs1 : forallb (item_ok T) (if nv is O then sp else SVal accu :: sp) by case: (nv) => //=; rw Ha Hs.
  have Hfr1 : frames_ok T (if nv is O then sp else SVal accu :: sp) cap by case: (nv).
  have Hl1 : length (if nv is O then sp else SVal accu :: sp) = (length sp + (if nv is O then 0 else 1))%nat
    by case: (nv) => /=; lia.
  move: Hs1 Hfr1 Hl1. rw Esp frames_ok_vals items_ok_vals => /andP [Hfvs Hs2] Hfr2 Hl1.
  constructor=> //=.
  + apply: succ_le_ret Hok _ Hc. move: Hl1. zify_len. case: (nv) Hl => [|k] Hl /=; lia.
  + apply/andP; split; first by elim: (lbls) Hlbl => //= l ls IH /andP [-> /IH].
    by rw forallb_app Hfvs.
(* Igrabrec *)
- move=> n Hd. clear Hsw. case: (Nat.leb_spec n extra) => Hn.
  + case E1: nth_val => [v|] //. have Hv : v_ok T v := nth_val_ok _ _ _ _ Hs E1. case: is_accu.
    * case E2: pop_vals => [[args sp1]|] //. case E3: pop_vals => [[w sp2]|] //.
      case E4: pop_vals => [[rest sp3]|] //. case E5: pop_frame => [[[[ra e] x] sp4]|] // [<-].
      move=> /andP [_ Hok3] Hp. apply: Hp => //.
      case: (pop_vals_inv _ _ _ _ E2) => Esp _. case: (pop_vals_inv _ _ _ _ E3) => Esp1 _.
      case: (pop_vals_inv _ _ _ _ E4) => Esp2 _. subst sp sp1 sp2.
      move: Hfr Hs. rw !frames_ok_vals !items_ok_vals => Hfr /andP [Hargs /andP [_ /andP [Hrest Hs]]].
      case: (pop_frame_ok _ _ _ _ _ _ _ E5 Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
      constructor=> //=. by rw Hv Hok3 He Hargs Hrest.
    * case E2: field => [info|] //. case: info E2 => // ofs E2. case E3: offset_closure => [env'|] // [<-].
      move=> /andP [/andP [Hok _] _] Hp. apply: Hp => //.
      constructor=> //=; [apply: succ_le_ret Hok _ Hc; lia | exact: offset_closure_ok He E3].
  + case E1: pop_vals => [[args sp1]|] //. case E2: pop_frame => [[[[ra e] x] sp2]|] // [<-].
    move=> /andP [/andP [_ Hok2] _] Hp. apply: Hp => //.
    have {}Hok2 : entry_ok T (p - 3) by case: n Hd Hn Hok2 => [|n] _ Hn; [lia|].
    case: (pop_vals_inv _ _ _ _ E1) => Esp _. subst sp.
    move: Hfr Hs. rw frames_ok_vals items_ok_vals => Hfr /andP [Hargs Hs].
    case: (pop_frame_ok _ _ _ _ _ _ _ E2 Hfr Hs) => Hra [Hfr2 [Hve Hs2]].
    constructor=> //=. by rw Hok2 He Hargs.
(* Ioffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [apply: succ_le_ret Hok _ Hc; lia | exact: offset_closure_ok He E].
(* Ipushoffsetclosure *)
- move=> n Hd. case E: offset_closure => [v|] // [<-] Hok Hp. apply: Hp => //.
  constructor=> //=; [apply: succ_le_ret Hok _ Hc; lia | exact: offset_closure_ok He E | by rw Ha Hs].
(* Iclosurecofix *)
- move=> nv start tl lbls Hd Hx Hok Hp. apply: Hp => //.
  have Hinv0 : inv T (mkState (Cpos q) sp accu env extra σ) cap by split=> //; rw /ret_ok; exists r.
  exact: (inv_closurecofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc Hok Hinv0 Hx).
(* Isetfield *)
- move=> n Hd Hx Hok Hp. apply: Hp => //.
  have Hinv0 : inv T (mkState (Cpos q) sp accu env extra σ) cap by split=> //; rw /ret_ok; exists r.
  exact: (inv_setfield _ _ _ _ _ _ _ _ _ _ _ Hr Hc Hok Hinv0 Hx).
(* Icheckint63 *)
- move=> op n Hd Hx /andP [/andP [H1 H2] Hok] Hp.
  have {}H1 : (4 <= r.1)%nat by move: H1; case: (r.1) => [|[|[|[|?]]]] //= _; lia.
  have {}H2 : (4 <= r.2)%nat by move: H2; case: (r.2) => [|[|[|[|?]]]] //= _; lia.
  clear Hsw Hpam Hp. case: sp Hfr Hs Hc Hx => [|[y|ra|?] sp] //= Hfr /andP [Hy Hs] Hc Hx.
  have Hpk : (4 <= pick r extra)%nat by case: (extra).
  (* the call of the constant: as APPLY2 after pushing [accu] *)
  have Hfb : forall g cp, nth_error gd n = Some g -> code_val g = Some cp ->
      let s' := mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp) g g 1 σ in
      (Icheckint63 op n <> Irestart -> false = false ->
         (length (st_sp s') + margin <= cap)%nat) /\
      inv T s' (if (S (length sp) <? length (st_sp s'))%nat
                then Nat.max cap (length (st_sp s') + stack_threshold) else cap).
  { move=> g cp E Ec /=.
    have Hg : v_ok T g := proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E).
    have -> : (S (length sp) <? S (S (S (S (S (length sp))))))%nat = true
      by apply/Nat.ltb_lt; lia.
    split=> [_ _|]; first by lia.
    constructor=> //=.
    - apply: code_ok_ret; [exact: code_val_ok Hg Ec | exact: Nat.le_max_r].
    - rw Nat.sub_0_r. split; last by apply: frames_ok_mono Hfr _; lia.
      apply: ret_ok_mono; last by apply: Nat.le_max_l.
      apply: (succ_le_ret _ _ _ _ (S (length sp))) Hok _ Hc. lia.
    - by rw Ha Hy He Hs. }
  have Hfb' : (if nth_error gd n is Some g then
                 if code_val g is Some cp then
                   Some (Continue (mkState cp (SVal accu :: SVal y :: frame (Cpos p) env extra ++ sp)
                                     g g 1 σ))
                 else None
               else None) = Some (Continue s') ->
      (Icheckint63 op n <> Irestart -> false = false ->
         (length (st_sp s') + margin <= cap)%nat) /\
      inv T s' (if (S (length sp) <? length (st_sp s'))%nat
                then Nat.max cap (length (st_sp s') + stack_threshold) else cap).
  { case E: nth_error => [g|] //. case Ec: code_val => [cp|] // [<-]. exact: Hfb E Ec. }
  clear Hfb.
  case: accu Ha Hx Hfb' => [a|t fs|cp i fs|cp|cp|k|cps fs i|cps|l|xn|? ?|?] Ha Hx Hfb;
    case: y Hy Hx Hfb => [b|t2 fs2|cp2 i2 fs2|cp2|cp2|k2|cps2 fs2 i2|cps2|l2|xn2|? ?|?] Hy Hx Hfb;
    try exact: Hfb Hx; try (cbn in Hx; discriminate Hx).
  (* the computation: pops the second argument *)
  case: Hx => <- /=.
  have -> : (S (length sp) <? length sp)%nat = false by apply/Nat.ltb_ge; lia.
  split=> [_ _|]; first by lia.
  constructor=> //=. apply: (succ_le_ret _ _ _ _ (S (length sp))) Hok _ Hc. lia.
(* Icheckint63g: pops its [prim_arity op - 1] stack arguments, or calls
   the constant as APPLY1/2/3 *)
- move=> op n Hd Hx /andP [/andP [H1 H2] Hok] _.
  have {}H1 : (4 <= r.1)%nat by move: H1; case: (r.1) => [|[|[|[|?]]]] //= _; lia.
  have {}H2 : (4 <= r.2)%nat by move: H2; case: (r.2) => [|[|[|[|?]]]] //= _; lia.
  have Hpk : (4 <= pick r extra)%nat by case: (extra).
  clear Hsw Hpam Hd.
  case Ep: pop_vals Hx => [[ys sp1]|] // Hx.
  case: (pop_vals_inv _ _ _ _ Ep) => Esp Hl. subst sp. clear Ep.
  move: Hfr Hs Hc. rw frames_ok_vals items_ok_vals length_app length_map => Hfr /andP [Hys Hs] Hc.
  case: imm_ints Hx => [xs|].
  + (* the computation: the result is an immediate or a block of immediates *)
    case: prim_op_eval => [r0|] // [<-] /=.
    have -> : (length ys + length sp1 <? length sp1)%nat = false by apply/Nat.ltb_ge; lia.
    split=> [_ _|]; first by lia.
    constructor=> //=; first by apply: succ_le_ret Hok _ Hc; lia.
    by case: (r0) => //= [[]|[]].
  + (* the call of the constant: as APPLY<k+1> after pushing [accu] *)
    case: ifP => // _. case E: nth_error => [g|] //. case Ec: code_val => [cp|] // [<-] /=.
    have Hg : v_ok T g := proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E).
    rw length_app length_map /=.
    have -> : (length ys + length sp1 <? S (length ys + S (S (S (length sp1)))))%nat = true
      by apply/Nat.ltb_lt; lia.
    split=> [_ _|]; first by lia.
    constructor=> //=.
    * apply: code_ok_ret; [exact: code_val_ok Hg Ec | rw length_app length_map /=; exact: Nat.le_max_r].
    * rw frames_ok_vals. apply/frames_ok_frame. split; last by apply: frames_ok_mono Hfr _; lia.
      apply: ret_ok_mono; last by apply: Nat.le_max_l.
      apply: succ_le_ret Hok _ Hc. lia.
    * by rw Ha items_ok_vals Hys /= He Hs.
(* Isubstinstance *)
- move=> n Hd. case E: nth_error => [g|] //. case Ei: inst_levels => [li|] //.
  case Eu: inst_levels => [lu|] //. case Er: subst_inst_levels => [lr|] // [<-] Hok Hp.
  apply: Hp => //. constructor=> //=; first by apply: succ_le_ret Hok _ Hc; lia.
  have Hg : v_ok T g := proj1 (forallb_forall _ _) Hgd _ (nth_error_In _ _ E).
  move: Ha Hg; rw (inst_levels_inv _ _ Ei) (inst_levels_inv _ _ Eu) /= !andbT => Hli Hlu.
  apply/forallb_forall => x /(subst_inst_levels_in _ _ _ _ Er) [] Hx.
  + exact: (proj1 (forallb_forall _ _) Hli _ Hx).
  + exact: (proj1 (forallb_forall _ _) Hlu _ Hx).
(* Icamlcall *)
- move=> k lbl n Hd Hx /andP [/andP [_ Hok] Hok']. clear Hsw Hpam Hd.
  case Ep: pop_vals Hx => [[ys sp1]|] // Hx.
  case: ifP Hx => _.
  + case=> <- Hp. apply: Hp => //. constructor=> //=. apply: succ_le_ret Hok' _ Hc. lia.
  + case: nth_error => [g|] //; case: g => // op; case: ifP => // _.
    case Er: arr_exec => [r0|] // [<-] Hp. apply: Hp => //.
    case: (pop_vals_inv _ _ _ _ Ep) => Esp Hl. subst sp.
    move: Hfr Hs Hc. rw frames_ok_vals items_ok_vals => Hfr /andP [Hys Hs] Hc.
    constructor=> //=; first by apply: succ_le_ret Hok _ Hc; zify_len; lia.
    apply: arr_exec_vok Er; by rw /= Ha.
(* Imkparray *)
- move=> Hd Hx Hok Hp. clear Hsw. move: Hp.
  case: accu Ha Hx => // - [] // [|v [|d [|]]] //=; case: v => // - [] // es; rw !andbT.
  move=> /andP [Hes Hd'] [<-] Hp. apply: Hp => //.
  constructor=> //=; first by apply: succ_le_ret Hok _ Hc; lia.
  by move: Hes => /= Hes; rw /= Hes Hd'.
(* Istop *)
- done.
Qed.
End step.

(** ** Runs *)

(** L2 runs with the ghost capacity. *)
Inductive cstar (c : code) (gd : list value) : state -> nat -> state -> nat -> Prop :=
| cstar_refl s n : cstar c gd s n s n
| cstar_step s n s1 s2 n2 :
    step c gd s = Some (Continue s1) -> cstar c gd s1 (l2_bump c s s1 n) s2 n2 -> cstar c gd s n s2 n2.

Section run.
Context (c : code) (gd : list value).

Lemma cstar_star_inv T s n s' n' :
  table_ok c T -> forallb (v_ok T) gd ->
  cstar c gd s n s' n' -> (forall t, star c gd s t -> pam_ok c t) -> inv T s n ->
  star c gd s s' /\ inv T s' n'.
Proof.
move=> Htab Hgd. elim=> {s n s' n'} [s n|s n s1 s2 n2 Hst _ IH] Hpam Hinv.
- split=> //. exact: star_refl.
- move: Hst. rw /step. case Hd: decode => [[i p]|] // Hex.
  have [_ Hinv1] := inv_step c gd T Htab Hgd _ _ _ _ _ (Hpam _ (star_refl _ _ _)) Hinv Hd Hex.
  have Hs1 : step_rel c gd s (Continue s1) by apply: step_complete; rw /step Hd.
  have [Hst2 Hinv2] : star c gd s1 s2 /\ inv T s2 n2.
  { apply: IH; last by rw /l2_bump Hd.
    move=> t Ht. apply: Hpam. exact: star_step Hs1 Ht. }
  split=> //. exact: star_step Hs1 Hst2.
Qed.

(** The capacity along runs of code accepted by [stack_ok]: every state
    has [margin] free words, and the state after an instruction, before
    its check, too (RESTART checks before pushing). *)
Theorem stack_cap_run s0 c0 s cap :
  stack_ok c gd -> inv (need_table c) s0 c0 -> (forall t, star c gd s0 t -> pam_ok c t) ->
  cstar c gd s0 c0 s cap ->
  (length (st_sp s) + margin <= cap)%nat /\
  forall i p s', decode c (st_pc s) = Some (i, p) -> exec c gd i p s = Some (Continue s') ->
    i <> Irestart -> is_force i (length (st_sp s)) (length (st_sp s')) = false ->
    (length (st_sp s') + margin <= cap)%nat.
Proof.
rw /stack_ok => /andP [/andP [Htab Hgd] _] Hinv0 Hpam Hrun.
have [Hst Hinv] := cstar_star_inv _ _ _ _ _ Htab Hgd Hrun Hpam Hinv0.
split; first exact: inv_cap Hinv.
move=> i p s' Hd Hex. apply: (proj1 (inv_step c gd _ Htab Hgd _ _ _ _ _ _ Hinv Hd Hex)).
move=> first size p' Hd'. apply: (Hpam _ Hst _ _ _ Hd').
Qed.

(** CLOSURECOFIX pushes [nfuncs + 2] words ([accu], the type vector and
    the accumulators) before it pops its free variables: they are free
    too, beyond [margin] (which covers its allocations). *)
Theorem stack_cap_closurecofix s0 c0 s cap nvars start typlbls lbls p :
  stack_ok c gd -> inv (need_table c) s0 c0 -> (forall t, star c gd s0 t -> pam_ok c t) ->
  cstar c gd s0 c0 s cap ->
  decode c (st_pc s) = Some (Iclosurecofix nvars start typlbls lbls, p) ->
  (length (st_sp s) + (length lbls + 2) + margin <= cap)%nat.
Proof.
rw /stack_ok => /andP [/andP [Htab Hgd] _] Hinv0 Hpam Hrun Hd.
have [_ [Hpc _ _ _ _ _]] := cstar_star_inv _ _ _ _ _ Htab Hgd Hrun Hpam Hinv0.
case: (st_pc s) Hpc Hd => [q|] //; rw /ret_ok => -[r [Hr Hc]] Hd.
have := table_ok_need _ _ _ _ Htab Hr.
rw /need_ok Hr Hd => /andP [/andP [/andP [/Nat.leb_le H1 /Nat.leb_le H2] _] _].
move: Hc. case: (st_extra s) => [|x] /=; lia.
Qed.

(** A sufficient condition on the initial state: at position 0, with
    [256] free words (the [CHECK_STACK(0)] at the entry of
    [rocq_interprete]), a stack of values, and closure values whose code is
    an entry of the program or [accumulate]. *)
Lemma inv_init vs a e x c0 :
  stack_ok c gd -> v_ok (need_table c) a -> v_ok (need_table c) e -> forallb (v_ok (need_table c)) vs ->
  (length vs + stack_threshold <= c0)%nat ->
  forall σ, forallb (cell_ok (need_table c)) σ ->
  inv (need_table c) (mkState (Cpos 0) (map SVal vs) a e x σ) c0.
Proof.
rw /stack_ok => /andP [_ He0] Ha He Hvs Hc σ Hσ. constructor=> //=.
- move: He0. rw /entry_ok /need_le /ret_ok. case E: (need _ 0) => [[n z]|] // /andP [/Z.leb_le H1 /Z.leb_le H2].
  exists (n, z). split=> //. move: Hc H1 H2. rw length_map /margin /entry_max /stack_threshold.
  case: x => /= [|x]; lia.
- by rw -(app_nil_r (map SVal vs)) frames_ok_vals.
- by rw -(app_nil_r (map SVal vs)) items_ok_vals Hvs.
Qed.
End run.

(** ** The ghost capacity by opcode (as in the L3 run, Repr/Loop.v) *)

Lemma decode_check_bump c p op i p' n n' cap :
  fetch c p = Some (Z.of_nat (opcode_number op)) -> decode c (Cpos p) = Some (i, p') ->
  instr_bump i n n' cap = check_bump op (if fetch c (p + 1) is Some sz then sz else 0) n n' cap /\
  (i = Irestart -> op = RESTART).
Proof.
move=> Hf. rw /decode Hf opcode_of_word_number.
destruct op; cbn iota beta zeta;
  repeat match goal with
         | |- context [fetch_count ?c ?q] => destruct (fetch_count c q); cbn iota beta zeta
         | |- context [fetch_labels ?c ?o ?k ?n] => destruct (fetch_labels c o k n); cbn iota beta zeta
         | |- context [fetch ?c ?q] => destruct (fetch c q); cbn iota beta zeta
         | |- context [grab_instr ?w] => rw /grab_instr; destruct (Z.ltb w 0)
         | |- context [if ?b then _ else _] => destruct b
         end;
  move=> H; try discriminate H; injection H as <- <-; split=> //=.
Qed.

(** Only MAKESWITCHBLOCK and PROJ force a cofixpoint. *)
Lemma decode_force c p op i p' n n' :
  fetch c p = Some (Z.of_nat (opcode_number op)) -> decode c (Cpos p) = Some (i, p') ->
  is_force i n n' = true -> op = MAKESWITCHBLOCK \/ op = PROJ.
Proof.
move=> Hf. rw /decode Hf opcode_of_word_number.
destruct op; cbn iota beta zeta;
  repeat match goal with
         | |- context [fetch_count ?c ?q] => destruct (fetch_count c q); cbn iota beta zeta
         | |- context [fetch_labels ?c ?o ?k ?n] => destruct (fetch_labels c o k n); cbn iota beta zeta
         | |- context [fetch ?c ?q] => destruct (fetch c q); cbn iota beta zeta
         | |- context [grab_instr ?w] => rw /grab_instr; destruct (Z.ltb w 0)
         | |- context [if ?b then _ else _] => destruct b
         end;
  move=> H; try discriminate H; injection H as <- <-; move=> //= _; auto.
Qed.

Lemma cstar_star c gd s n s' n' : cstar c gd s n s' n' -> star c gd s s'.
Proof.
elim=> [s1 n1|s1 n1 s2 s3 n3 Hst _ IH]; first exact: star_refl.
apply: star_step IH. exact: step_complete.
Qed.
