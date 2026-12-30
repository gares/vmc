(** * L3: the handlers of cofixpoints

    The handlers of CLOSURECOFIX and SETFIELD, and the cases of
    MAKESWITCHBLOCK and PROJ on the accumulator of a cofixpoint (forcing
    it, or reading its memoised value), which [handler_y] (Model.v)
    leaves out. A fourth inductive, [handler_z], so that [handler],
    [handler_x], [handler_y] and every relation built on them stay as
    they are; [handler_co], [step_co] and [vm_step_co] cover all four.

    Representation of cofixpoints (vmbytegen.ml:66-98): the cofixpoint [i]
    of a block is the accumulator
    [ai = Closure_tag | accumulate | Val_int(2) | atom | args...], whose
    atom is [Cfx_t | fcofix_i] ([ATOM_COFIX_TAG], rocq_values.h:27), with
    [fcofix_i = Closure_tag | code_i | Val_int(2) | a1 .. an | fv.. | types]
    the closure of the body; once forced, the atom is
    [Cfxe_t | fcofix_i | result] ([ATOM_COFIXEVALUATED_TAG]). These
    accumulators are the only blocks the VM writes after their
    initialisation: CLOSURECOFIX ties the cycle between the accumulators
    and the closures, and SETFIELD stores the atom of an evaluated
    cofixpoint (code [cont_cofix], vmbytegen.ml:445-459).

    ACCUMULATE applied to such an accumulator (rocq_interp.c:1253-1275)
    needs no new case: [h_accumulate] (Model.v) copies the block of
    [rocq_env] whatever its atom. Likewise GETFIELD, SWITCH, APPLY(n) and
    the other handlers read the block of an accumulator as any block.

    Writes ([caml_modify], rocq_interp.c:966 and 1145) are plain field
    writes: the generational collector (the remembered set that
    [caml_modify] maintains) is not modelled; like the allocation
    primitives, [caml_modify] is trusted to behave as the assignment
    [*fp = v] on the logical heap.

    Deviations from the C code:
    - PROJ on an evaluated cofixpoint ([goto do_proj], rocq_interp.c:
      1176-1181, a loop inside the handler): as in L2 (Machine/Machine.v),
      a step that replaces [accu] by the memoised value and puts [pc] back
      on the PROJ instruction, which the next step fetches again. A chain
      of evaluated cofixpoints that never ends makes the C code loop
      inside the handler, and the model step forever.
    - CLOSURECOFIX: as for CLOSUREREC and MAKESWITCHBLOCK (Model.v), the
      allocations after the first one are atomic, and their collections
      are one collection after the allocation of the type vector
      ([collect]); the first allocation's collection is a collection
      before the handler ([gc_step_full]). The accumulators are allocated
      with their final atom: the C code writes [Val_int(1)] first and
      overwrites it with [caml_modify] (rocq_interp.c:939, 966); no
      collection can see the difference, since [Val_int(1)] is not a
      pointer. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import base list gmap.
From VMC.Machine Require Import Opcodes Capacity.
From VMC.Repr Require Import Model ModelSlice.
Local Open Scope Z_scope.

(** ** The blocks of CLOSURECOFIX *)

(** The accumulator of a cofixpoint whose atom is the block [bx]
    (rocq_interp.c:936-940, after the [caml_modify] of line 966). *)
Definition cofix_accu (acc : Z) (bx : blk) : block :=
  Block Closure_tag [WCode acc; WInt 2; WPtr bx].

(** The closure of the body at [c] (rocq_interp.c:947-961): its
    environment is the accumulators [bas] of the block ([p[0 .. nfunc-1]]),
    the free variables [fvs] ([p[nfunc+1 .. nfunc+nvars]]) and the type
    vector [bt] ([p[nfunc]], the last field). *)
Definition cofix_clos (bas : list blk) (fvs : list word) (bt : blk) (c : Z) : block :=
  Block Closure_tag (WCode c :: WInt 2 :: (WPtr <$> bas) ++ fvs ++ [WPtr bt]).

(** The atom [Cfx_t | fcofix] of a cofixpoint that is not evaluated
    (rocq_interp.c:963-964). *)
Definition cofix_atom (bf : blk) : block := Block Atom_cofix_tag [WPtr bf].

(** The heap after CLOSURECOFIX: for each cofixpoint [i], the
    accumulator [bas !! i], the closure [bfs !! i] of its body [cs !! i]
    and the atom [bxs !! i]. *)
Definition cofix_heap (acc : Z) (cs : list Z) (fvs : list word) (bt : blk)
    (bas bfs bxs : list blk) (h : gmap blk block) : gmap blk block :=
  list_to_map (zip bas (cofix_accu acc <$> bxs)) ∪
  (list_to_map (zip bfs (cofix_clos bas fvs bt <$> cs)) ∪
   (list_to_map (zip bxs (cofix_atom <$> bfs)) ∪ h)).

Inductive handler_z (prog : list Z) (acc : Z) (gdp : iroots) : opcode → state → state → Prop :=
(* CLOSURECOFIX nfunc nvars start typlbls lbls (rocq_interp.c:916-972): if
   nvars > 0 accu is pushed (923); the type vector
   [Abstract_tag | pc + pc[i] ...] is allocated and pushed (924-933); one
   accumulator [accumulate | 2 | Val_int(1)] is allocated and pushed for
   each cofixpoint (935-941), [p = sp] then points to them: [p[i]] is the
   accumulator of the cofixpoint [i] (the last one is allocated first);
   then, for each cofixpoint [i], the closure of its body is allocated
   and filled from [p] (944-961), the atom [ATOM_COFIX_TAG | closure] is
   allocated (963-964) and written into [Field(p[i], 2)] by [caml_modify]
   (966); [accu = p[start]], and the accumulators, the type vector and
   the free variables are popped (968-970). The stack needs
   [nfunc + 2] free words ([c_ok_z]). *)
| hz_closurecofix pc stk accu env x h nf nv st bt h1 bas bfs bxs ba :
    operand prog pc = Some nf → operand prog (pc + 1) = Some nv → operand prog (pc + 2) = Some st →
    0 < nf → 0 ≤ nv → 0 ≤ st < nf → (Z.to_nat (pc + 3 + 2 * nf) ≤ length prog)%nat →
    let stk' := if bool_decide (0 < nv) then accu :: stk else stk in
    (Z.to_nat nv ≤ length stk')%nat →
    let ts := lbls_at prog (pc + 3) (Z.to_nat nf) in
    let cs := lbls_at prog (pc + 3 + nf) (Z.to_nat nf) in
    h !! bt = None →
    collect (WPtr bt :: env :: WPtr bt :: stk' ++ ir_list gdp)
      (<[bt := Block Abstract_tag (WCode <$> ts)]> h) h1 →
    length bas = Z.to_nat nf → length bfs = Z.to_nat nf → length bxs = Z.to_nat nf →
    NoDup (bas ++ bfs ++ bxs) → Forall (λ b, h1 !! b = None) (bas ++ bfs ++ bxs) →
    bas !! Z.to_nat st = Some ba →
    handler_z prog acc gdp CLOSURECOFIX (St pc stk accu env x h)
      (St (pc + 3 + 2 * nf) (drop (Z.to_nat nv) stk') (WPtr ba) env x
         (cofix_heap acc cs (take (Z.to_nat nv) stk') bt bas bfs bxs h1))
(* SETFIELD n (rocq_interp.c:1143-1148):
   [caml_modify(&Field(accu, n), *sp); sp++; pc++]. A plain field write
   (see the header). A negative [n] is excluded (the C does not check it;
   the compiler emits SETFIELD 2 only, [cont_cofix]). *)
| hz_setfield pc stk accu env x h n b bl w rest :
    operand prog pc = Some n → 0 ≤ n →
    accu = WPtr b → h !! b = Some bl → ordinary_block bl → (Z.to_nat n < length bl.(blk_fields))%nat →
    stk = w :: rest →
    handler_z prog acc gdp SETFIELD (St pc stk accu env x h)
      (St (pc + 1) rest accu env x
         (<[b := Block bl.(blk_tag) (<[Z.to_nat n := w]> bl.(blk_fields))]> h))
(* MAKESWITCHBLOCK typlbl swlbl annot sz on an accumulator whose atom
   [Field(accu, 2)] has tag [ATOM_COFIX_TAG] (rocq_interp.c:1278-1303),
   forcing a cofixpoint: push the frame [StoreRA(swlbl) | env | extra]
   (1286-1292; it takes the place of the saved accumulator and of two
   more words), the [nargs = Wosize_val(accu) - 3] arguments of the
   accumulator (1293-1297, after [CHECK_STACK(nargs + 1)]) and the
   accumulator itself (1298); [rocq_env] is the closure [Field(atom, 0)]
   of the body (1290), entered with [rocq_extra_args = nargs] (1300-1301);
   then the stack check of APPLY ([goto check_stack], 1302). *)
| hz_makeswitchblock_cofix pc stk accu env x h sofs bm tm fm ba fa f c :
    operand prog (pc + 1) = Some sofs →
    accu = WPtr bm → h !! bm = Some (Block tm fm) → tm < parray_tag → fm !! 2%nat = Some (WPtr ba) →
    h !! ba = Some (Block Atom_cofix_tag fa) → fa !! 0%nat = Some f →
    closure_code (St pc stk accu env x h) f = Some c →
    handler_z prog acc gdp MAKESWITCHBLOCK (St pc stk accu env x h)
      (St c (accu :: drop 3 fm ++ WRet (pc + 1 + sofs) :: env :: WInt x :: stk) accu f
         (Z.of_nat (length fm) - 3) h)
(* MAKESWITCHBLOCK on an accumulator whose atom has tag
   [ATOM_COFIXEVALUATED_TAG] (rocq_interp.c:1304-1312): [accu] becomes the
   memoised value [Field(atom, 1)] and the match is retried at [swlbl]. *)
| hz_makeswitchblock_cofixeval pc stk accu env x h sofs bm tm fm ba fa r :
    operand prog (pc + 1) = Some sofs →
    accu = WPtr bm → h !! bm = Some (Block tm fm) → tm < parray_tag → fm !! 2%nat = Some (WPtr ba) →
    h !! ba = Some (Block Atom_cofixevaluated_tag fa) → fa !! 1%nat = Some r →
    handler_z prog acc gdp MAKESWITCHBLOCK (St pc stk accu env x h)
      (St (pc + 1 + sofs) stk r env x h)
(* PROJ n on an accumulator ([Is_accu], a block of tag [Closure_tag])
   whose atom has tag [ATOM_COFIX_TAG] (rocq_interp.c:1153-1175): as
   MAKESWITCHBLOCK, with the PROJ instruction itself ([pc - 1], 1162) as
   return address. *)
| hz_proj_cofix pc stk accu env x h bm fm ba fa f c :
    accu = WPtr bm → h !! bm = Some (Block Closure_tag fm) → fm !! 2%nat = Some (WPtr ba) →
    h !! ba = Some (Block Atom_cofix_tag fa) → fa !! 0%nat = Some f →
    closure_code (St pc stk accu env x h) f = Some c →
    handler_z prog acc gdp PROJ (St pc stk accu env x h)
      (St c (accu :: drop 3 fm ++ WRet (pc - 1) :: env :: WInt x :: stk) accu f
         (Z.of_nat (length fm) - 3) h)
(* PROJ n on an accumulator whose atom has tag [ATOM_COFIXEVALUATED_TAG]
   (rocq_interp.c:1176-1181): [accu = Field(atom, 1); goto do_proj]. The
   model goes back to the PROJ instruction (see the header). *)
| hz_proj_cofixeval pc stk accu env x h bm fm ba fa r :
    accu = WPtr bm → h !! bm = Some (Block Closure_tag fm) → fm !! 2%nat = Some (WPtr ba) →
    h !! ba = Some (Block Atom_cofixevaluated_tag fa) → fa !! 1%nat = Some r →
    handler_z prog acc gdp PROJ (St pc stk accu env x h) (St (pc - 1) stk r env x h).

(** The heap after [caml_modify(&Field(a, n), w)], the write of SETFIELD
    and CLOSURECOFIX, as a function of its arguments (the specifications of
    the C use it): field [n] of the block of [a] becomes [w]. *)
Definition setfield_heap (h : gmap blk block) (a : word) (n : Z) (w : word) : gmap blk block :=
  match a with
  | WPtr b =>
      match h !! b with
      | Some bl => <[b := Block bl.(blk_tag) (<[Z.to_nat n := w]> bl.(blk_fields))]> h
      | None => h
      end
  | _ => h
  end.

Lemma handler_setfield prog acc gdp pc w rest a e x h n b bl :
  operand prog pc = Some n → 0 ≤ n → a = WPtr b → h !! b = Some bl → ordinary_block bl →
  (Z.to_nat n < length bl.(blk_fields))%nat →
  handler_z prog acc gdp SETFIELD (St pc (w :: rest) a e x h)
    (St (pc + 1) rest a e x (setfield_heap h a n w)).
Proof.
  move=> Hn Hn0 Ha Hb Ho Hl. have E : setfield_heap h a n w =
    <[b := Block bl.(blk_tag) (<[Z.to_nat n := w]> bl.(blk_fields))]> h by rw Ha /= Hb.
  rw E. exact: hz_setfield.
Qed.

(** [Field(atom, 0)]: the closure of the body of the cofixpoint whose
    atom [a] points to (the C reads it into [rocq_env], vm_force.c). *)
Definition cofix_body (h : gmap blk block) (a : word) : word :=
  match a with
  | WPtr b => from_option (λ bl, default (WInt 0) (head bl.(blk_fields))) (WInt 0) (h !! b)
  | _ => WInt 0
  end.
Arguments cofix_body : simpl never.

Lemma cofix_body_eq h b t fa f : h !! b = Some (Block t fa) → fa !! 0%nat = Some f → cofix_body h (WPtr b) = f.
Proof. rw /cofix_body => -> /=. by case: fa => [|? ?] //= [->]. Qed.

Lemma closure_code_heap σ σ' w : σ.(st_heap) = σ'.(st_heap) → closure_code σ w = closure_code σ' w.
Proof. by rw /closure_code => ->. Qed.

(** The stack [stk] with the arguments of the accumulator [a] pushed.
    Sealed, so that the stack pointer of the C keeps this form (the
    rewriting of [length (_ ++ _)] would unfold it). *)
Definition cofix_args_def (h : gmap blk block) (a : word) (stk : list word) : list word :=
  drop 3 (env_fields h a) ++ stk.
Definition cofix_args_aux : seal (@cofix_args_def). Proof. by eexists. Qed.
Definition cofix_args := cofix_args_aux.(unseal).
Lemma cofix_args_unseal : cofix_args = cofix_args_def.
Proof. exact: cofix_args_aux.(seal_eq). Qed.

Lemma length_cofix_args h a stk :
  length (cofix_args h a stk) = (length (env_fields h a) - 3 + length stk)%nat.
Proof. by rw cofix_args_unseal /cofix_args_def length_app length_drop. Qed.

(** The forcing cases of [handler_z] as the C (vm_force.c) states them:
    the arguments as [env_fields] (ModelSlice.v), the code of the body as
    read in a state with the same heap. *)
Lemma hz_msb_force prog acc gdp pc stk bm tm fm ba fa f c sofs e x h σ' :
  operand prog (pc + 1) = Some sofs → h !! bm = Some (Block tm fm) → tm < 256 → fm !! 2%nat = Some (WPtr ba) →
  h !! ba = Some (Block Atom_cofix_tag fa) → fa !! 0%nat = Some f →
  closure_code σ' f = Some c → σ'.(st_heap) = h →
  handler_z prog acc gdp MAKESWITCHBLOCK (St pc stk (WPtr bm) e x h)
    (St c (WPtr bm :: cofix_args h (WPtr bm) (WRet (pc + 1 + sofs) :: e :: WInt x :: stk))
       (WPtr bm) f (Z.of_nat (length (env_fields h (WPtr bm))) - 3) h).
Proof.
  move=> Hs Hbm Htm Hfm Hba Hfa Hc Eh. rw cofix_args_unseal /cofix_args_def /env_fields /= Hbm /=.
  apply: (hz_makeswitchblock_cofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs eq_refl Hbm _ Hfm Hba Hfa).
  { rw /parray_tag. lia. }
  rw -Hc. exact: closure_code_heap.
Qed.

Lemma hz_proj_force prog acc gdp pc stk bm fm ba fa f c e x h σ' :
  h !! bm = Some (Block Closure_tag fm) → fm !! 2%nat = Some (WPtr ba) →
  h !! ba = Some (Block Atom_cofix_tag fa) → fa !! 0%nat = Some f →
  closure_code σ' f = Some c → σ'.(st_heap) = h →
  handler_z prog acc gdp PROJ (St pc stk (WPtr bm) e x h)
    (St c (WPtr bm :: cofix_args h (WPtr bm) (WRet (pc - 1) :: e :: WInt x :: stk))
       (WPtr bm) f (Z.of_nat (length (env_fields h (WPtr bm))) - 3) h).
Proof.
  move=> Hbm Hfm Hba Hfa Hc Eh. rw cofix_args_unseal /cofix_args_def /env_fields /= Hbm /=.
  apply: (hz_proj_cofix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Hbm Hfm Hba Hfa).
  rw -Hc. exact: closure_code_heap.
Qed.

(** ** The machine with cofixpoints *)

Definition handler_co (prog : list Z) (acc : Z) (gdp : iroots) (op : opcode) (σ σ' : state)
    : Prop :=
  handler_full prog acc gdp op σ σ' ∨ handler_z prog acc gdp op σ σ'.

Definition step_co (prog : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  ∃ op, operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) ∧
        handler_co prog acc gdp op (St (σ.(st_pc) + 1) σ.(st_stack) σ.(st_accu) σ.(st_env)
                                      σ.(st_extra) σ.(st_heap)) σ'.

(** A step of the interpreter: a handler or a collection ([gc_step_full]:
    the roots are those of the full machine). *)
Definition vm_step_co (prog : list Z) (acc : Z) (gdp : iroots) (σ σ' : state) : Prop :=
  step_co prog acc gdp σ σ' ∨ gc_step_full gdp σ σ'.

Lemma step_full_step_co prog acc gdp σ σ' : step_full prog acc gdp σ σ' → step_co prog acc gdp σ σ'.
Proof. move=> [op [Hop Hh]]. exists op. split=> //. by left. Qed.

(** The runs of the full machine are runs of the machine with
    cofixpoints. *)
Lemma vm_step_full_step_co prog acc gdp σ σ' :
  vm_step_full prog acc gdp σ σ' → vm_step_co prog acc gdp σ σ'.
Proof. case=> [H|H]; [left; exact: step_full_step_co|by right]. Qed.

Lemma rtc_vm_step_full_co prog acc gdp σ σ' :
  rtc (vm_step_full prog acc gdp) σ σ' → rtc (vm_step_co prog acc gdp) σ σ'.
Proof. apply: rtc_subrel => ? ?. exact: vm_step_full_step_co. Qed.

(** ** Conditions of the C code beyond the handler relation

    As [c_ok] (Model.v), for the handlers of [handler_z]; the cases of
    MAKESWITCHBLOCK and PROJ are in addition to those of [c_ok]. Stated
    for the state after the opcode fetch. *)
Definition c_ok_z (prog : list Z) (op : opcode) (σ : state) : Prop :=
  let pc := σ.(st_pc) in
  let len := Z.of_nat (length prog) in
  let x := σ.(st_extra) in
  match op with
  (* [int] local: [size = nfunc + nvars + 3]; the labels [pc + pc[i]] point
     into the bytecode *)
  | CLOSURECOFIX => ∀ nf nv st, operand prog pc = Some nf → operand prog (pc + 1) = Some nv →
      operand prog (pc + 2) = Some st →
      nf + nv + 3 < 2 ^ 31 ∧
      ∀ j, (j < Z.to_nat nf)%nat →
        0 ≤ lbl_at prog (pc + 3) j ≤ len ∧ 0 ≤ lbl_at prog (pc + 3 + nf) j ≤ len
  (* forcing a cofixpoint (the atom of the accumulator has tag
     [ATOM_COFIX_TAG]) pushes [Val_long(rocq_extra_args)]; its stack
     check [CHECK_STACK(nargs + 1)], a call [rocq_ensure_stack(s, nargs + 1)]
     in the verified C, passes [nargs + 1 = Wosize_val(accu) - 2] as an
     [int]; the forced block is an accumulator (tag [Closure_tag]: the
     verified C reads its header after the field of the atom, a block of
     its own); the return label [swlbl = pc + 1 + *(pc + 1)] of the
     cofixpoint cases is in the bytecode (as in [c_ok]) *)
  | MAKESWITCHBLOCK =>
      (∀ sofs, operand prog (pc + 1) = Some sofs → 0 ≤ pc + 1 + sofs ≤ len) ∧
      ∀ bm tm fm ba fa, σ.(st_accu) = WPtr bm → σ.(st_heap) !! bm = Some (Block tm fm) →
        fm !! 2%nat = Some (WPtr ba) → σ.(st_heap) !! ba = Some (Block Atom_cofix_tag fa) →
        0 ≤ x ≤ tagged_max ∧ tm = Closure_tag ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1
  (* the same, on an accumulator ([Is_accu]); the operand of PROJ is
     there (the C reads it in its other cases) *)
  | PROJ =>
      (∃ n, operand prog pc = Some n ∧ 0 ≤ n) ∧
      ∀ bm fm ba fa, σ.(st_accu) = WPtr bm → σ.(st_heap) !! bm = Some (Block Closure_tag fm) →
        fm !! 2%nat = Some (WPtr ba) → σ.(st_heap) !! ba = Some (Block Atom_cofix_tag fa) →
        0 ≤ x ≤ tagged_max ∧ Z.of_nat (length fm) ≤ 2 ^ 31 + 1
  | _ => True
  end.

Definition c_ok_co (prog : list Z) (op : opcode) (σ : state) : Prop :=
  c_ok prog op σ ∧ c_ok_z prog op σ.

(** ** The ghost stack capacity (Machine/Capacity.v)

    As [Loop.cap_step] for the machine with cofixpoints: a step that
    forces a cofixpoint ends with the stack check of APPLY, which
    [check_bump] counts when the stack has grown. *)
Inductive cap_step_co (prog : list Z) (acc : Z) (gdp : iroots) : state * nat → state * nat → Prop :=
| capco_handler σ σ' op c :
    operand prog σ.(st_pc) = Some (Z.of_nat (opcode_number op)) →
    handler_co prog acc gdp op
      (St (σ.(st_pc) + 1) σ.(st_stack) σ.(st_accu) σ.(st_env) σ.(st_extra) σ.(st_heap)) σ' →
    cap_step_co prog acc gdp (σ, c)
      (σ', check_bump op (default 0 (operand prog (σ.(st_pc) + 1)))
             (length σ.(st_stack)) (length σ'.(st_stack)) c)
| capco_gc σ σ' c : gc_step_full gdp σ σ' → cap_step_co prog acc gdp (σ, c) (σ', c).

Lemma cap_step_co_vm_step prog acc gdp x y :
  cap_step_co prog acc gdp x y → vm_step_co prog acc gdp x.1 y.1.
Proof. case=> [σ σ' op c Hop Hh|σ σ' c Hgc]; [left; by exists op|by right]. Qed.

(** A step of [handler_z] that forces a cofixpoint: the stack grows by
    the frame, the arguments and the accumulator, [nargs + 4] words. *)
Lemma handler_z_force_length prog acc gdp op σ σ' :
  handler_z prog acc gdp op σ σ' → op = MAKESWITCHBLOCK ∨ op = PROJ →
  (length σ.(st_stack) < length σ'.(st_stack))%nat ∨ length σ'.(st_stack) = length σ.(st_stack).
Proof.
  move=> H Hop. inversion H; subst; cbn [st_stack]; try (by case: Hop); try (by right).
  all: left; rw /= length_app /=; lia.
Qed.

(** ** The handlers of MAKESWITCHBLOCK and PROJ with their cofixpoint cases

    What the C of these handlers (c/src/vm_force.h) guarantees, whatever
    the case: collections, a step of [handler_co], collections (forcing
    a cofixpoint ends with the collection of [check_stack]; the other
    cases collect before the step). *)
Definition co_run (prog : list Z) (acc : Z) (gdp : iroots) (op : opcode) (σ σ2 : state) : Prop :=
  ∃ σa σb, rtc (gc_step_full gdp) σ σa ∧ handler_co prog acc gdp op σa σb ∧
    rtc (gc_step_full gdp) σb σ2.

(** What PROJ needs of the block [Block tg fs] of [accu] at [pc]
    (operand [n]), by case on [Is_accu] and on the tag [t] of the atom of
    an accumulator: the field read; nothing more for an atom that is not
    a cofixpoint; for a cofixpoint, the closure of its body and the bounds
    of [c_ok_z]; for an evaluated one, its value. *)
Definition proj_pre_co (h : gmap blk block) (b : blk) (tg : Z) (fs : list word) (n pc x : Z) : Prop :=
  (tg ≠ Closure_tag → (Z.to_nat n < length fs)%nat) ∧
  (tg = Closure_tag → ∃ bat t afs, fs !! 2%nat = Some (WPtr bat) ∧ h !! bat = Some (Block t afs) ∧
     0 ≤ t < 256 ∧
     (t = Atom_cofix_tag → ∃ f bf k bl c, 1 ≤ pc ∧ b ≠ bat ∧ afs !! 0%nat = Some f ∧ f = ptr_word bf k ∧
        0 ≤ k ∧ h !! bf = Some bl ∧ ordinary_block bl ∧ bl.(blk_fields) !! Z.to_nat k = Some (WCode c) ∧
        Z.of_nat (length fs) ≤ 2 ^ 31 + 1 ∧ 0 ≤ x ≤ tagged_max) ∧
     (t = Atom_cofixevaluated_tag → ∃ r, 1 ≤ pc ∧ afs !! 1%nat = Some r)).
