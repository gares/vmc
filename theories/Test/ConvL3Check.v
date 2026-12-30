(** * An executable checker for the L3 conversion model ([conv3])

    [Refine/ConvL3.v] defines [conv3], Rocq's [Vconv.conv_val] on memory
    words, as an inductive relation. This file gives an executable
    checker that mirrors it case by case, for the word-level differential
    test of tools/difftest/conv3/ (the checker is extracted and run inside
    Rocq on the words of real VM values), and proves it sound:
    [conv3_check_sound] says that [VConv] implies a [conv3] derivation.
    As [conv3], the checker takes the conversion problem [pb] ([Conv] or
    [Cumul]) of [vconv.ml] and passes it at the same places: [cv], [cwhd],
    [cfun] and [catom] have it, and [sort_convb pb] compares two sorts.

    ** Parameters

    The checker is generic in what the test cannot give as Rocq data:
    - the heap [H], read through [look] (in the test: the live OCaml heap
      of the running Rocq; in the soundness theorem: a [gmap] heap and
      [lookup]);
    - the code [code] of each side, the reading of a code index ([operand
      (sd_prog S)] in the theorem; in the test: the 32-bit word at
      address [4 c] of the running Rocq's unthreaded bytecode);
    - the payload decoders, at arbitrary types of constants [Cst],
      inductive types [I] and sorts [Srt] with boolean tests ([dec_rel],
      [dec_const], [const_eqb], [dec_ind], [ind_eqb], [dec_sort],
      [sort_convb]; in the test: OCaml's [id_key] decoded by its tag,
      Rocq's own [Constant.t], [inductive], [Sorts.t], the kernel's
      equalities and universe check); and for universe instances, a level
      decoder at a type [Lvl] ([dec_level]), the instantiation of a sort
      ([subst_sort]), which constants are polymorphic ([const_poly]) and
      the comparison of two instances ([inst_convb]; in the test:
      [Univ.Level.t], [UVars.subst_instance_sort], the universe context
      of the constant, [Conversion.convert_instances ~flex:false]);
    - the primitives of the re-entries into the bytecode interpreter
      ([sideops]): the fresh variables [val_of_rel k .. k + m - 1], the
      allocation of a block, and one run of the interpreter from the
      state [conv3] builds ([apply_st], [type_st], [apply_switch3]'s
      frames, [fixtype_st], also for the types of a block of cofixpoints),
      the position of a [MAKEACCU n] code fragment, and the position of
      the static [accumulate] code ([so_accumulate], the code of the
      accumulator [mk_cofix_body] makes). In the test these are
      [Vmvalues.val_of_rel], [Obj.new_block] (writing raw code pointers in
      closures, as [rocq_set_bytecode_field] does), vm.ml's stack set-up
      plus [interprete], [Vmvalues.mkAccuCode n], and the code pointer of a
      fresh variable; in the soundness theorem they are assumed to produce
      what [fresh_ok] and [run3] relate, and [so_accumulate] to be [sd_acc]
      ([oracles_ok]); the checker checks the [MAKEACCU n] fragment itself
      with [so_code]. The soundness theorem also assumes that [dec_rel]
      decodes the same level in a heap that extends the one it read
      ([dec_rel_mono]): [mk_cofix_body3] holds the fresh variables in the
      heap of the copy, allocated after them.

    So the checker itself does what [conv3] does with words: the readings
    ([whd_val3], [whd_accu3], [closure_arity3], [read_switch],
    [read_annot], [read_fix], [read_cofix], [current_cofix3]), the case
    analysis, and the construction of each re-entry ([apply_fresh3],
    [apply_whd3], [branch_arg3], the choice of [apply_switch3]'s frame by
    the decoded [tailcall], the branches in the order of the decoded
    [rtbl], [check_fix], [mk_fix_body3]'s copy and body closures,
    [mk_cofix_body3]'s copy, atom and accumulator for each body); only the
    runs of the interpreter, the fresh variables, the block allocations and
    the [MAKEACCU] fragments are the oracles'.

    ** Results

    [VConv] (convertible: a [conv3] derivation exists), [VNot] (a point
    where [vconv.ml] raises [NotConvertible]: different integers, tags,
    sizes, atoms, stack shapes or relocation tables), [VStuck why] (no
    rule of [conv3] applies: a word [conv3] does not read, e.g. a
    cofixpoint under a zipper, or a block of cofixpoints [read_cofix] does
    not read; an arity [decompose_vfun2] asserts against; an atom payload
    outside the fragment; an oracle failure; out of fuel). As in
    [vconv.ml], the comparisons run left to right and the first one that
    is not [VConv] gives the result. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List ZArith.
From stdpp Require Import -(coercions) base list gmap relations.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model ModelInst ParrayWords.
From VMC.Repr Require GC.
From VMC.Refine Require Import ConvL3.
Local Open Scope Z_scope.

(** ** Readers *)

(** What [read_fix] reads of a fixpoint: its block, its index, the fields
    of the block, the code pointers of its functions and of its types, and
    the info word of the first function. *)
Record fixblk := mk_fixblk {
  fb_blk : blk;
  fb_idx : nat;
  fb_fields : list word;
  fb_codes : list Z;
  fb_tcodes : list Z;
  fb_info : Z }.

Section Readers.
Context {H : Type} (look : H → blk → option block).

Definition is_opc (code : Z → option Z) (c : Z) (op : opcode) : bool :=
  bool_decide (code c = Some (Z.of_nat (opcode_number op))).

Definition kind_of_closure_c (code : Z → option Z) (c : Z) : closure_kind :=
  if is_opc code c GRAB then VCfun
  else
    let is_app := is_opc code c RESTART in
    let c' := if is_app then c + 1 else c in
    if is_opc code c' GRABREC then (if is_app then VCfix_partial else VCfix)
    else if is_opc code c' MAKEACCU then VCaccu
    else VCfun.

Definition closure_arity_c (code : Z → option Z) (c : Z) (wosize : nat) : option Z :=
  if is_opc code c RESTART then
    if is_opc code (c + 1) GRAB then
      match code (c + 2) with
      | Some n => Some (4 + n - Z.of_nat wosize)
      | None => None
      end
    else if (wosize =? 3)%nat then Some 1 else None
  else if is_opc code c GRAB then
    match code (c + 1) with
    | Some n => Some (1 + n)
    | None => None
    end
  else Some 1.

Definition closure_of_c (h : H) (w : word) : option (Z * nat) :=
  match w with
  | WPtr b =>
      match look h b with
      | Some (Block t (WCode c :: fs)) =>
          if bool_decide (t = Closure_tag) then Some (c, S (length fs)) else None
      | _ => None
      end
  | _ => None
  end.

Definition code_of_c (h : H) (w : word) : option Z :=
  match w with
  | WPtr b =>
      match look h b with
      | Some (Block t (WCode c :: _)) => if bool_decide (t = Closure_tag) then Some c else None
      | _ => None
      end
  | WInfix b k =>
      match look h b with
      | Some (Block t fs) =>
          if bool_decide (t = Closure_tag ∧ 0 < k) then
            match fs !! Z.to_nat k with Some (WCode c) => Some c | _ => None end
          else None
      | None => None
      end
  | _ => None
  end.

Definition closure_arity3_c (code : Z → option Z) (h : H) (w : word) : option Z :=
  match closure_of_c h w with
  | Some (c, sz) => closure_arity_c code c sz
  | None => None
  end.

Definition plain_tagb (t : Z) : bool :=
  negb (t =? 0) && negb (t =? Closure_tag) && negb (t =? 249) && negb (t =? 252)
  && negb (t =? 253) && negb (t =? 255) && (t <? parray_tag).

(** [warray] and [inst_words]. *)
Definition warray_c (h : H) (w : word) : option (list word) :=
  match w with
  | WAtom t => if bool_decide (t = 0) then Some [] else None
  | WPtr b =>
      match look h b with
      | Some (Block t ws) => if bool_decide (t = 0) then Some ws else None
      | None => None
      end
  | _ => None
  end.

Definition inst_words_c (h : H) (w : word) : option (word * list word) :=
  match w with
  | WPtr b =>
      match look h b with
      | Some (Block t [q; l]) =>
          if bool_decide (t = 0) then
            match warray_c h q, warray_c h l with
            | Some [], Some ls => Some (q, ls)
            | _, _ => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.

(** [dec_levels] and [dec_inst], with a level decoder [dl] at any type
    [Lvl] of levels. *)
Fixpoint dec_levels_c {Lvl : Type} (dl : H → word → option Lvl) (h : H) (ws : list word)
    : option (list Lvl) :=
  match ws with
  | [] => Some []
  | w :: ws =>
      match dl h w, dec_levels_c dl h ws with
      | Some l, Some ls => Some (l :: ls)
      | _, _ => None
      end
  end.

Definition dec_inst_c {Lvl : Type} (dl : H → word → option Lvl) (h : H) (w : word)
    : option (list Lvl) :=
  match inst_words_c h w with
  | Some (_, ws) => dec_levels_c dl h ws
  | None => None
  end.

(** [whd_accu3]; [n] is fuel (one unit per switch, fixpoint or projection
    atom). *)
Fixpoint whd_accu_c (n : nat) (h : H) (w : word) (stk : list zip3) : option (atom3 * list zip3) :=
  match n with
  | O => None
  | S n =>
      match w with
      | WPtr b =>
          match look h b with
          | Some (Block t (f0 :: f1 :: WPtr ba :: args)) =>
              if bool_decide (t = Closure_tag) then
                match look h ba with
                | Some (Block ta fa) =>
                    if ta =? 0 then
                      match fa with [p] => Some (A3id p, push_args args stk) | _ => None end
                    else if ta =? 1 then
                      match fa with [p] => Some (A3ind p, push_args args stk) | _ => None end
                    else if ta =? 2 then
                      match fa, push_args args stk with
                      | [p], [] => Some (A3sort p, [])
                      | [p], [Z3app [a]] => Some (A3sort_inst p a, [])
                      | _, _ => None
                      end
                    else if ta =? 3 then
                      match fa with
                      | [WInt m; a'] => whd_accu_c n h a' (Z3proj m :: push_args args stk)
                      | _ => None
                      end
                    else if ta =? 4 then
                      match fa with
                      | [a'; WPtr bf] =>
                          match look h bf with
                          | Some (Block tf (_ :: _ :: f :: fargs)) =>
                              if bool_decide (tf = Closure_tag) then
                                whd_accu_c n h a' (Z3fix f fargs :: push_args args stk)
                              else None
                          | _ => None
                          end
                      | _ => None
                      end
                    else if ta =? 5 then
                      match fa with
                      | [a'; z] => whd_accu_c n h a' (Z3switch z :: push_args args stk)
                      | _ => None
                      end
                    else None
                | None => None
                end
              else None
          | _ => None
          end
      | _ => None
      end
  end.

(** [wv_relaccu]: a closure whose code [c] is [MAKEACCU m]. *)
Definition relaccu_c (code : Z → option Z) (w : word) (c : Z) : option whd3 :=
  match code (c + 1) with
  | Some m => Some (W3accu w (A3rel m) [])
  | None => None
  end.

(** [wv_cofix]: the fields after the code pointer of an accumulator whose
    atom (field 2) has tag [cofix_tag] or [cofix_evaluated_tag]: the
    closure of the body (field 0 of the atom) and the arguments (fields
    from 3). *)
Definition cofix_accu_c (h : H) (fs' : list word) : option (word * list word) :=
  match fs' with
  | _ :: WPtr ba :: args =>
      match look h ba with
      | Some (Block t (cf :: _)) =>
          if (t =? Atom_cofix_tag) || (t =? Atom_cofixevaluated_tag) then Some (cf, args) else None
      | _ => None
      end
  | _ => None
  end.

(** [whd_val3]. *)
Definition whd_val_c (code : Z → option Z) (n : nat) (h : H) (w : word) : option whd3 :=
  match w with
  | WInt i => Some (W3const i)
  | WAtom t => if plain_tagb t then Some (W3block t []) else None
  | WPtr b =>
      match look h b with
      | Some (Block t fs) =>
          if t =? 0 then
            match fs with [d; c] => Some (W3prod d c) | _ => None end
          else if t =? Closure_tag then
            match fs with
            | WCode c :: fs' =>
                if is_opc code c ACCUMULATE then
                  match cofix_accu_c h fs' with
                  | Some (cf, args) => Some (W3cofix w cf (cofix_args args))
                  | None =>
                      match whd_accu_c n h w [] with
                      | Some (a, stk) => Some (W3accu w a stk)
                      | None => None
                      end
                  end
                else
                  match kind_of_closure_c code c with
                  | VCfun => Some (W3fun w)
                  | VCfix => Some (W3fix w w None)
                  | VCfix_partial =>
                      match fs' with
                      | _ :: f :: args => Some (W3fix w f (Some args))
                      | _ => None
                      end
                  | VCaccu => relaccu_c code w c
                  end
            | _ => None
            end
          else if plain_tagb t then Some (W3block t fs)
          else if t =? parray_tag then
            match fs with d :: l => Some (W3array l d) | [] => None end
          else None
      | None => None
      end
  (** an [Infix_tag] pointer: a function of a block of fixpoints, or of
      [mk_fix_body]'s copy *)
  | WInfix _ _ =>
      match code_of_c h w with
      | Some c =>
          match kind_of_closure_c code c with
          | VCfix => Some (W3fix w w None)
          | VCaccu => relaccu_c code w c
          | _ => None
          end
      | None => None
      end
  | _ => None
  end.

(** [block_fields]. *)
Definition block_fields_c (h : H) (w : word) : option (list word) :=
  match w with
  | WAtom _ => Some []
  | WPtr b => blk_fields <$> look h b
  | _ => None
  end.

Definition code_wrapper_c (h : H) (w : word) : option Z :=
  match w with
  | WPtr b =>
      match look h b with
      | Some (Block t [WCode c]) => if t =? Abstract_tag then Some c else None
      | _ => None
      end
  | _ => None
  end.

Definition read_switch_c (h : H) (z : word) : option vswitch3 :=
  match z with
  | WPtr bz =>
      match look h bz with
      | Some (Block t [wt; wc; an; sv; env]) =>
          if t =? 0 then
            match code_wrapper_c h wt, code_wrapper_c h wc, block_fields_c h sv with
            | Some tc, Some c, Some stk => Some (mk_vswitch3 tc c an stk env)
            | _, _, _ => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.

Fixpoint read_pairs_c (h : H) (ws : list word) : option (list (Z * Z)) :=
  match ws with
  | [] => Some []
  | WPtr bp :: ws =>
      match look h bp, read_pairs_c h ws with
      | Some (Block t [WInt tg; WInt a]), Some ps => if t =? 0 then Some ((tg, a) :: ps) else None
      | _, _ => None
      end
  | _ :: _ => None
  end.

Definition read_annot_c (h : H) (w : word) : option (list (Z * Z) * bool) :=
  match w with
  | WPtr ba =>
      match look h ba with
      | Some (Block t [wr; tcw; mss]) =>
          if t =? 0 then
            match block_fields_c h wr with
            | Some ws =>
                match read_pairs_c h ws, tcw with
                | Some rt, WInt 0 => Some (rt, false)
                | Some rt, WInt 1 => Some (rt, true)
                | _, _ => None
                end
            | None => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.

(** [fix_ptr]: the block and the index of a function of a block of
    fixpoints ([current_fix]). *)
Definition fix_ptr_c (f : word) : option (blk * nat) :=
  match f with
  | WPtr b => Some (b, 0%nat)
  | WInfix b k => if 0 <? k then Some (b, Z.to_nat (k / 3)) else None
  | _ => None
  end.

(** The fields of a type vector: code pointers. *)
Fixpoint codes_c (ws : list word) : option (list Z) :=
  match ws with
  | [] => Some []
  | WCode c :: ws => match codes_c ws with Some cs => Some (c :: cs) | None => None end
  | _ :: _ => None
  end.

(** The code pointers of the functions [j .. j + n - 1]: fields [3 j]. *)
Fixpoint fix_codes_c (fs : list word) (j n : nat) : option (list Z) :=
  match n with
  | 0%nat => Some []
  | S n =>
      match fs !! (3 * j)%nat, fix_codes_c fs (S j) n with
      | Some (WCode c), Some cs => Some (c :: cs)
      | _, _ => None
      end
  end.

(** [read_fix]. *)
Definition read_fix_c (h : H) (f : word) : option fixblk :=
  match fix_ptr_c f with
  | Some (b, i) =>
      match look h b with
      | Some (Block t fs) =>
          if bool_decide (t = Closure_tag) then
            match last fs, fs !! 1%nat with
            | Some (WPtr tv), Some (WInt inf) =>
                match look h tv with
                | Some (Block tg tws) =>
                    if bool_decide (tg = Abstract_tag) then
                      match codes_c tws with
                      | Some tcs =>
                          match fix_codes_c fs 0 (length tcs) with
                          | Some cs => Some (mk_fixblk b i fs cs tcs inf)
                          | None => None
                          end
                      | None => None
                      end
                    else None
                | None => None
                end
            | _, _ => None
            end
          else None
      | None => None
      end
  | None => None
  end.

(** The closures of the bodies of the cofixpoints [j .. j + m - 1] of the
    closure of fields [fs] ([get_fcofix]: [whd_val] of field [j + 2]). *)
Fixpoint cofix_bodies_c (code : Z → option Z) (n : nat) (h : H) (fs : list word) (j m : nat)
    : option (list word) :=
  match m with
  | 0%nat => Some []
  | S m =>
      match fs !! (j + 2)%nat, cofix_bodies_c code n h fs (S j) m with
      | Some a, Some cfs =>
          match whd_val_c code n h a with
          | Some (W3cofix _ cfj _) => Some (cfj :: cfs)
          | _ => None
          end
      | _, _ => None
      end
  end.

(** [read_cofix]: the fields of the closure [cf], the code pointers of its
    type vector, the closures of the bodies. *)
Definition read_cofix_c (code : Z → option Z) (n : nat) (h : H) (cf : word)
    : option (list word * list Z * list word) :=
  match cf with
  | WPtr b =>
      match look h b with
      | Some (Block t fs) =>
          if bool_decide (t = Closure_tag) then
            match last fs with
            | Some (WPtr tv) =>
                match look h tv with
                | Some (Block tg tws) =>
                    if bool_decide (tg = Abstract_tag) then
                      match codes_c tws with
                      | Some tcs =>
                          match cofix_bodies_c code n h fs 0 (length tcs) with
                          | Some cfs => Some (fs, tcs, cfs)
                          | None => None
                          end
                      | None => None
                      end
                    else None
                | None => None
                end
            | _ => None
            end
          else None
      | None => None
      end
  | _ => None
  end.

End Readers.

Local Instance word_eq_dec : EqDecision word.
Proof. solve_decision. Defined.

(** [current_cofix3]: the first position of [cf] in [cfs] (OCaml's
    physical equality on the closures is the equality of words). *)
Fixpoint current_cofix_c (cf : word) (cfs : list word) : option nat :=
  match cfs with
  | [] => None
  | cf' :: cfs => if bool_decide (cf' = cf) then Some 0%nat else S <$> current_cofix_c cf cfs
  end.

(** [check_fix]'s recursive arguments: the operands of the GRABREC of the
    functions, pairwise equal. *)
Fixpoint rec_args_c (code1 code2 : Z → option Z) (cs1 cs2 : list Z) : bool :=
  match cs1, cs2 with
  | [], [] => true
  | c1 :: cs1, c2 :: cs2 =>
      match code1 (c1 + 1), code2 (c2 + 1) with
      | Some r1, Some r2 => (r1 =? r2) && rec_args_c code1 code2 cs1 cs2
      | _, _ => false
      end
  | _, _ => false
  end.

(** [check_fix] (vmvalues.ml:510-527): the same function, the same number
    of functions, the same recursive arguments. *)
Definition check_fix_c (code1 code2 : Z → option Z) (r1 r2 : fixblk) : bool :=
  (fb_idx r1 =? fb_idx r2)%nat && (length (fb_tcodes r1) =? length (fb_tcodes r2))%nat
  && rec_args_c code1 code2 (fb_codes r1) (fb_codes r2).

(** [fix_env]: the environment of the types and of the bodies,
    [last_fix] of the first function. *)
Definition fix_env_c (r : fixblk) : word := ptr_word (fb_blk r) (fb_info r - 2).

(** ** The checker *)

Inductive stuck :=
| SFuel                (** out of fuel *)
| SRead (w : word)     (** [whd_val3] has no reading of [w] *)
| SArity               (** [closure_arity3] fails or [decompose_vfun2]'s [0 < arity] *)
| SEta                 (** eta against a value that is neither a function nor an accumulator *)
| SDec                 (** an atom payload outside the fragment *)
| SSwitch (z : word)   (** a switch record or annotation [conv3] cannot read *)
| SFix (f : word)      (** a block of fixpoints [read_fix] cannot read *)
| SCofix (cf : word)   (** a cofixpoint [read_cofix] cannot read, or whose closure is not
                           among the bodies of its block ([current_cofix]) *)
| SOracle.             (** a re-entry failed *)

Inductive verdict := VConv | VNot | VStuck (why : stuck).

(** Sequencing: the second comparison runs only if the first succeeds. *)
Definition vseq (v : verdict) (e : unit → verdict) : verdict :=
  match v with VConv => e tt | r => r end.

(** The primitives of one side the checker builds [conv3]'s re-entries
    from. Each is one step of vm.ml on inputs the checker computes from
    words: the code, the fresh variables, a new block, one run of the
    interpreter from the state [conv3] builds, and a [MAKEACCU n] code
    fragment. *)
Record sideops {H : Type} := mk_sideops {
  so_code : Z → option Z;
  (** the position of the static [accumulate] code ([sd_acc]), for the
      accumulator [mk_cofix_body] makes *)
  so_accumulate : Z;
  (** [val_of_rel k .. val_of_rel (k + m - 1)] *)
  so_fresh : H → nat → nat → option (H * list word);
  (** the heap of a re-entry has no dangling pointer ([GC.heap_ptrs]) *)
  so_ptrs : H → bool;
  (** a new block of tag [t] and fields [ws] *)
  so_alloc : H → Z → list word → option (H * word);
  (** [apply_varray]: the closure [vf], of code [c], applied to [args] *)
  so_apply : H → Z → word → list word → option (H * word);
  (** [type_of_switch] of a switch record *)
  so_type : H → vswitch3 → option (H * word);
  (** [apply_switch], tail ([true]) or not, on an argument *)
  so_branch : H → vswitch3 → bool → word → option (H * word);
  (** [interprete tc crazy_val et 0] on an empty stack: a type of a block
      of fixpoints ([reduce_fix]) *)
  so_fixtype : H → Z → word → option (H * word);
  (** the position of a code fragment [MAKEACCU n] ([relaccu_code n]); the
      checker reads the code there *)
  so_makeaccu : nat → option Z
}.
Arguments sideops : clear implicits.

(** The decoded key of an [Aid] atom ([id_key]): a variable or a
    constant. *)
Inductive key3 {Cst : Type} := K3rel (n : nat) | K3const (c : Cst).
Arguments key3 : clear implicits.

Section Check.
Context {H Cst I Srt : Type} (look : H → blk → option block).
Context (dec_rel : H → word → option nat) (dec_const : H → word → option Cst)
  (const_eqb : Cst → Cst → bool) (dec_ind : word → option I) (ind_eqb : I → I → bool)
  (dec_sort : word → option Srt) (sort_convb : conv_pb → Srt → Srt → bool).
(** The universe instances: a level decoder at a type [Lvl] of levels, the
    instantiation of a sort ([UVars.subst_instance_sort]), whether a
    constant or an inductive type is universe-polymorphic (its universe
    context, which [conv3] does not read: it has a rule for each answer),
    and the comparison of two instances
    ([Conversion.convert_instances ~flex:false]). *)
Context {Lvl : Type} (dec_level : H → word → option Lvl) (subst_sort : list Lvl → Srt → Srt)
  (const_poly : Cst → bool) (ind_poly : I → bool) (inst_convb : list Lvl → list Lvl → bool).
Context (O1 O2 : sideops H).

Definition rt_eqb (rt1 rt2 : list (Z * Z)) : bool := bool_decide (rt1 = rt2).

(** [apply_fresh3]: [vf] applied to the fresh variables [k .. k + m - 1]. *)
Definition apply_fresh_c (O : sideops H) (h : H) (vf : word) (k m : nat) : option (H * word) :=
  match so_fresh O h k m with
  | Some (h0, ws) =>
      match code_of_c look h0 vf with
      | Some c => if so_ptrs O h0 then so_apply O h0 c vf ws else None
      | None => None
      end
  | None => None
  end.

(** [apply_whd3]. *)
Definition apply_whd_c (O : sideops H) (h : H) (k : nat) (d : whd3) : option (H * word) :=
  match d with
  | W3fun f => apply_fresh_c O h f k 1
  | W3accu w _ _ => apply_fresh_c O h w k 1
  | W3fix w _ _ => apply_fresh_c O h w k 1
  | W3cofix w _ _ => apply_fresh_c O h w k 1
  | _ => None
  end.

(** The kinds [apply_whd] applies. *)
Definition eta_ok (d : whd3) : bool :=
  match d with W3fun _ | W3accu _ _ _ | W3fix _ _ _ | W3cofix _ _ _ => true | _ => false end.

(** [cw3_eta] (vconv.ml:117-119), when exactly one side is a function:
    both sides applied to the fresh variable [k], the results compared by
    [e]. *)
Definition eta_c (h1 : H) (d1 : whd3) (h2 : H) (d2 : whd3) (k : nat)
    (e : H → word → H → word → verdict) : verdict :=
  if is_fun3 d1 || is_fun3 d2 then
    if eta_ok d1 && eta_ok d2 then
      match apply_whd_c O1 h1 k d1, apply_whd_c O2 h2 k d2 with
      | Some (h1', r1), Some (h2', r2) => e h1' r1 h2' r2
      | _, _ => VStuck SOracle
      end
    else VStuck SEta
  else VNot.

(** The key of an [Aid] atom, decoded from its payload ([RelKey n]
    or [ConstKey kn]), or the level of a [VCaccu] closure ([id_level3],
    [ca3_const]). *)
Definition id_key_c (h : H) (a : atom3) : option (key3 Cst) :=
  match a with
  | A3id p =>
      match dec_rel h p, dec_const h p with
      | Some n, _ => Some (K3rel n)
      | None, Some c => Some (K3const c)
      | None, None => None
      end
  | A3rel m => if 0 <=? m then Some (K3rel (Z.to_nat m)) else None
  | A3ind _ | A3sort _ | A3sort_inst _ _ => None
  end.

(** Two [Aid] atoms (vconv.ml:153-169): [equiv_id_key] on the decoded
    keys ([ca3_rel]: the same level; [ca3_const]: the same constant), the
    same stack shape, then the stacks ([e]); a variable against a constant
    is [NotConvertible]. For a universe-polymorphic constant
    ([ca3_const_inst]), the instances (argument 0 of the first zipper),
    then the rest of the stacks and the other arguments ([ei]). *)
(** The instances of two universe-polymorphic heads (argument 0 of the
    first zipper), then [ei] on the rest of the stacks and the other
    arguments. *)
Definition cinst_c (h1 : H) (s1 : list zip3) (h2 : H) (s2 : list zip3)
    (ei : list zip3 → list zip3 → list word → list word → verdict) : verdict :=
  match s1, s2 with
  | Z3app (u1 :: args1) :: s1', Z3app (u2 :: args2) :: s2' =>
      match dec_inst_c look dec_level h1 u1, dec_inst_c look dec_level h2 u2 with
      | Some ls1, Some ls2 => if inst_convb ls1 ls2 then ei s1' s2' args1 args2 else VNot
      | _, _ => VStuck SDec
      end
  | _, _ => VStuck SDec
  end.

Definition cid_c (h1 : H) (a1 : atom3) (s1 : list zip3) (h2 : H) (a2 : atom3) (s2 : list zip3)
    (e : unit → verdict) (ei : list zip3 → list zip3 → list word → list word → verdict) : verdict :=
  match id_key_c h1 a1, id_key_c h2 a2 with
  | Some (K3rel r1), Some (K3rel r2) =>
      if (r1 =? r2)%nat && compare_stack3 s1 s2 then e tt else VNot
  | Some (K3const c1), Some (K3const c2) =>
      if const_eqb c1 c2 && compare_stack3 s1 s2 then
        if const_poly c1 then cinst_c h1 s1 h2 s2 ei else e tt
      else VNot
  | Some (K3rel _), Some (K3const _) | Some (K3const _), Some (K3rel _) => VNot
  | None, _ | _, None => VStuck SDec
  end.

(** The sort of a sort atom ([sort3]). *)
Definition sort_c (h : H) (a : atom3) : option Srt :=
  match a with
  | A3sort p => dec_sort p
  | A3sort_inst p u =>
      match dec_sort p, dec_inst_c look dec_level h u with
      | Some s, Some ls => Some (subst_sort ls s)
      | _, _ => None
      end
  | _ => None
  end.

(** The types of a block of fixpoints, each run from [h]. *)
Fixpoint fix_types_c (Op : sideops H) (h : H) (et : word) (tcs : list Z) : option (list (H * word)) :=
  match tcs with
  | [] => Some []
  | tc :: tcs =>
      match so_fixtype Op h tc et, fix_types_c Op h et tcs with
      | Some r, Some rs => Some (r :: rs)
      | _, _ => None
      end
  end.

(** [MAKEACCU] fragments of the levels [k .. k + n - 1] ([makeaccu_at]). *)
Fixpoint makeaccus_c (Op : sideops H) (k n : nat) : option (list Z) :=
  match n with
  | 0%nat => Some []
  | S n =>
      match so_makeaccu Op k with
      | Some p =>
          if is_opc (so_code Op) p MAKEACCU && bool_decide (so_code Op (p + 1) = Some (Z.of_nat k))
          then match makeaccus_c Op (S k) n with Some ps => Some (p :: ps) | None => None end
          else None
      | None => None
      end
  end.

(** The body closures [[c_j + 2 | Val_int 2 | env]]. *)
Fixpoint alloc_bodies_c (Op : sideops H) (h : H) (env : word) (cs : list Z) : option (H * list word) :=
  match cs with
  | [] => Some (h, [])
  | c :: cs =>
      match so_alloc Op h Closure_tag [WCode (c + 2); WInt 2; env] with
      | Some (h1, w) =>
          match alloc_bodies_c Op h1 env cs with
          | Some (h2, ws) => Some (h2, w :: ws)
          | None => None
          end
      | None => None
      end
  end.

(** [mk_fix_body3]: the copy of the block, then the body closures over
    its [last_fix]. *)
Definition mk_fix_body_c (Op : sideops H) (h : H) (k : nat) (r : fixblk) : option (H * list word) :=
  match makeaccus_c Op k (length (fb_codes r)) with
  | Some ps =>
      match so_alloc Op h Closure_tag (set_codes 0%nat ps (fb_fields r)) with
      | Some (h0, WPtr b') =>
          match alloc_bodies_c Op h0 (ptr_word b' (fb_info r - 2)) (fb_codes r) with
          | Some (h1, bs) => if so_ptrs Op h1 then Some (h1, bs) else None
          | None => None
          end
      | _ => None
      end
  | None => None
  end.

(** [mk_cofix_body3]: for the body of code [c] of the closure of fields
    [fs] of a block of [ndef] cofixpoints, the copy of the closure whose
    fields [2 .. ndef + 1] are the fresh variables [k .. k + ndef - 1] and
    whose code pointer is [c], the atom [Obj.new_block cofix_tag 1], the
    accumulator [obj_of_atom atom], then the copy applied to the
    accumulator. *)
Definition mk_cofix_body_c (Op : sideops H) (h : H) (k : nat) (fs : list word) (ndef : nat) (c : Z)
    : option (H * word) :=
  match so_fresh Op h k ndef with
  | Some (h0, rels) =>
      match so_alloc Op h0 Closure_tag (WCode c :: take 1 (drop 1 fs) ++ rels ++ drop (2 + ndef) fs) with
      | Some (h1, WPtr be) =>
          match so_alloc Op h1 Atom_cofix_tag [WInt 0] with
          | Some (h2, WPtr bat) =>
              match so_alloc Op h2 Closure_tag [WCode (so_accumulate Op); WInt 2; WPtr bat] with
              | Some (h3, WPtr bs) => if so_ptrs Op h3 then so_apply Op h3 c (WPtr be) [WPtr bs] else None
              | _ => None
              end
          | _ => None
          end
      | _ => None
      end
  | None => None
  end.

(** The bodies of a block of cofixpoints, each built and run from [h]. *)
Fixpoint cofix_runs_c (Op : sideops H) (h : H) (k : nat) (fs : list word) (ndef : nat) (cfs : list word)
    : option (list (H * word)) :=
  match cfs with
  | [] => Some []
  | cfj :: cfs =>
      match code_of_c look h cfj with
      | Some c =>
          match mk_cofix_body_c Op h k fs ndef c, cofix_runs_c Op h k fs ndef cfs with
          | Some r, Some rs => Some (r :: rs)
          | _, _ => None
          end
      | None => None
      end
  end.

(** [branch_arg3]. *)
Definition branch_arg_c (O : sideops H) (h : H) (k : nat) (tag ar : Z) : option (H * word) :=
  if ar =? 0 then Some (h, WInt tag)
  else if 0 <? ar then
    match so_fresh O h k (Z.to_nat ar) with
    | Some (h0, ws) =>
        if negb (so_ptrs O h0) then None
        else if tag <? 245 then so_alloc O h0 tag ws
        else so_alloc O h0 245 (WInt (tag - 245) :: ws)
    | None => None
    end
  else None.

(** One branch: [branch_arg3] then [apply_switch3]. *)
Definition branch_c (O : sideops H) (h : H) (k : nat) (sw : vswitch3) (tc : bool) (tag ar : Z)
    : option (H * word) :=
  match branch_arg_c O h k tag ar with
  | Some (ha, a) => so_branch O ha sw tc a
  | None => None
  end.

Fixpoint cv (n : nat) (pb : conv_pb) (k : nat) (h1 : H) (w1 : word) (h2 : H) (w2 : word) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match whd_val_c look (so_code O1) n h1 w1, whd_val_c look (so_code O2) n h2 w2 with
      | Some d1, Some d2 => cwhd n pb k h1 d1 h2 d2
      | None, _ => VStuck (SRead w1)
      | _, None => VStuck (SRead w2)
      end
  end

with cwhd (n : nat) (pb : conv_pb) (k : nat) (h1 : H) (d1 : whd3) (h2 : H) (d2 : whd3) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match d1, d2 with
      | W3prod a1 c1, W3prod a2 c2 => vseq (cv n Conv k h1 a1 h2 a2) (λ _, cfun n pb k h1 c1 h2 c2)
      | W3fun f1, W3fun f2 => cfun n Conv k h1 f1 h2 f2
      | W3const i1, W3const i2 => if i1 =? i2 then VConv else VNot
      | W3block t1 fs1, W3block t2 fs2 =>
          if (t1 =? t2) && (length fs1 =? length fs2)%nat then cargs n k h1 fs1 h2 fs2 else VNot
      | W3accu _ a1 s1, W3accu _ a2 s2 => catom n pb k h1 a1 s1 h2 a2 s2
      | W3fix _ f1 None, W3fix _ f2 None => cfix n k h1 f1 h2 f2
      | W3fix _ f1 (Some a1), W3fix _ f2 (Some a2) =>
          if (length a1 =? length a2)%nat then vseq (cfix n k h1 f1 h2 f2) (λ _, cargs n k h1 a1 h2 a2)
          else VNot
      | W3cofix _ cf1 None, W3cofix _ cf2 None => ccofix n k h1 cf1 h2 cf2
      | W3cofix _ cf1 (Some a1), W3cofix _ cf2 (Some a2) =>
          if (length a1 =? length a2)%nat then vseq (ccofix n k h1 cf1 h2 cf2) (λ _, cargs n k h1 a1 h2 a2)
          else VNot
      | W3array es1 e1, W3array es2 e2 =>
          if (length es1 =? length es2)%nat then vseq (cargs n k h1 es1 h2 es2) (λ _, cv n Conv k h1 e1 h2 e2)
          else VNot
      | _, _ => eta_c h1 d1 h2 d2 k (λ h1' r1 h2' r2, cv n Conv (S k) h1' r1 h2' r2)
      end
  end

with cfun (n : nat) (pb : conv_pb) (k : nat) (h1 : H) (f1 : word) (h2 : H) (f2 : word) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match whd_val_c look (so_code O1) n h1 f1, whd_val_c look (so_code O2) n h2 f2 with
      | Some (W3fun _), Some (W3fun _) =>
          match closure_arity3_c look (so_code O1) h1 f1, closure_arity3_c look (so_code O2) h2 f2 with
          | Some a1, Some a2 =>
              if 0 <? Z.min a1 a2 then
                let m := Z.to_nat (Z.min a1 a2) in
                match apply_fresh_c O1 h1 f1 k m, apply_fresh_c O2 h2 f2 k m with
                | Some (h1', r1), Some (h2', r2) => cv n pb (k + m) h1' r1 h2' r2
                | _, _ => VStuck SOracle
                end
              else VStuck SArity
          | _, _ => VStuck SArity
          end
      | Some (W3fun _), _ => VStuck (SRead f2)
      | _, _ => VStuck (SRead f1)
      end
  end

with catom (n : nat) (pb : conv_pb) (k : nat) (h1 : H) (a1 : atom3) (s1 : list zip3) (h2 : H) (a2 : atom3) (s2 : list zip3)
    {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match a1, a2 with
      | A3ind p1, A3ind p2 =>
          match dec_ind p1, dec_ind p2 with
          | Some i1, Some i2 =>
              if ind_eqb i1 i2 && compare_stack3 s1 s2 then
                if ind_poly i1 then
                  cinst_c h1 s1 h2 s2
                    (λ s1' s2' args1 args2, vseq (cstack n k h1 s1' h2 s2') (λ _, cargs n k h1 args1 h2 args2))
                else cstack n k h1 s1 h2 s2
              else VNot
          | _, _ => VStuck SDec
          end
      | (A3id _ | A3rel _), (A3id _ | A3rel _) =>
          cid_c h1 a1 s1 h2 a2 s2 (λ _, cstack n k h1 s1 h2 s2)
            (λ s1' s2' args1 args2, vseq (cstack n k h1 s1' h2 s2') (λ _, cargs n k h1 args1 h2 args2))
      | (A3sort _ | A3sort_inst _ _), (A3sort _ | A3sort_inst _ _) =>
          match sort_c h1 a1, sort_c h2 a2 with
          | Some so1, Some so2 => if sort_convb pb so1 so2 then VConv else VNot
          | _, _ => VStuck SDec
          end
      | _, _ => VNot
      end
  end

with cstack (n k : nat) (h1 : H) (s1 : list zip3) (h2 : H) (s2 : list zip3) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match s1, s2 with
      | [], [] => VConv
      | Z3app a1 :: s1, Z3app a2 :: s2 => vseq (cargs n k h1 a1 h2 a2) (λ _, cstack n k h1 s1 h2 s2)
      | Z3switch z1 :: s1, Z3switch z2 :: s2 =>
          match read_switch_c look h1 z1, read_switch_c look h2 z2 with
          | Some sw1, Some sw2 =>
              match read_annot_c look h1 (s3_annot sw1), read_annot_c look h2 (s3_annot sw2) with
              | Some (rt1, tc1), Some (rt2, tc2) =>
                  if rt_eqb rt1 rt2 then
                    match so_type O1 h1 sw1, so_type O2 h2 sw2 with
                    | Some (h1', vt1), Some (h2', vt2) =>
                        vseq (cv n Conv k h1' vt1 h2' vt2) (λ _,
                        vseq (cbranches n k h1 sw1 tc1 h2 sw2 tc2 rt1) (λ _, cstack n k h1 s1 h2 s2))
                    | _, _ => VStuck SOracle
                    end
                  else VNot
              | None, _ => VStuck (SSwitch z1)
              | _, None => VStuck (SSwitch z2)
              end
          | None, _ => VStuck (SSwitch z1)
          | _, None => VStuck (SSwitch z2)
          end
      | Z3fix f1 a1 :: s1, Z3fix f2 a2 :: s2 =>
          vseq (cfix n k h1 f1 h2 f2) (λ _, vseq (cargs n k h1 a1 h2 a2) (λ _, cstack n k h1 s1 h2 s2))
      | Z3proj m1 :: s1, Z3proj m2 :: s2 =>
          if m1 =? m2 then cstack n k h1 s1 h2 s2 else VNot
      | _, _ => VNot
      end
  end

with cbranches (n k : nat) (h1 : H) (sw1 : vswitch3) (tc1 : bool) (h2 : H) (sw2 : vswitch3) (tc2 : bool)
    (rt : list (Z * Z)) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match rt with
      | [] => VConv
      | (tag, ar) :: rt =>
          match branch_c O1 h1 k sw1 tc1 tag ar, branch_c O2 h2 k sw2 tc2 tag ar with
          | Some (h1', r1), Some (h2', r2) =>
              vseq (cv n Conv (k + Z.to_nat ar) h1' r1 h2' r2) (λ _, cbranches n k h1 sw1 tc1 h2 sw2 tc2 rt)
          | _, _ => VStuck SOracle
          end
      end
  end

with cargs (n k : nat) (h1 : H) (ws1 : list word) (h2 : H) (ws2 : list word) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match ws1, ws2 with
      | [], [] => VConv
      | w1 :: ws1, w2 :: ws2 => vseq (cv n Conv k h1 w1 h2 w2) (λ _, cargs n k h1 ws1 h2 ws2)
      | _, _ => VNot
      end
  end

(** [conv_fix3]: [check_fix], the types run on both sides, the copies and
    the bodies built on both sides ([reduce_fix]), then the types compared
    left to right, then the bodies at [k + n]. *)
with cfix (n k : nat) (h1 : H) (f1 : word) (h2 : H) (f2 : word) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match read_fix_c look h1 f1, read_fix_c look h2 f2 with
      | Some r1, Some r2 =>
          if check_fix_c (so_code O1) (so_code O2) r1 r2 then
            match fix_types_c O1 h1 (fix_env_c r1) (fb_tcodes r1),
                  fix_types_c O2 h2 (fix_env_c r2) (fb_tcodes r2) with
            | Some tys1, Some tys2 =>
                match mk_fix_body_c O1 h1 k r1, mk_fix_body_c O2 h2 k r2 with
                | Some (h1', bs1), Some (h2', bs2) =>
                    vseq (ctys n k tys1 tys2) (λ _, cfuns n (k + length (fb_tcodes r1)) h1' bs1 h2' bs2)
                | _, _ => VStuck SOracle
                end
            | _, _ => VStuck SOracle
            end
          else VNot
      | None, _ => VStuck (SFix f1)
      | _, None => VStuck (SFix f2)
      end
  end

(** [conv_cofix3]: [check_cofix] (the same position, the same number of
    cofixpoints), the types and the bodies run on each side
    ([reduce_cofix]), then the types compared at [k], then the bodies at
    [k + n]. *)
with ccofix (n k : nat) (h1 : H) (cf1 : word) (h2 : H) (cf2 : word) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match read_cofix_c look (so_code O1) n h1 cf1, read_cofix_c look (so_code O2) n h2 cf2 with
      | Some (fs1, tcs1, cfs1), Some (fs2, tcs2, cfs2) =>
          match current_cofix_c cf1 cfs1, current_cofix_c cf2 cfs2 with
          | Some i1, Some i2 =>
              if (i1 =? i2)%nat && (length tcs1 =? length tcs2)%nat then
                match fix_types_c O1 h1 cf1 tcs1, cofix_runs_c O1 h1 k fs1 (length tcs1) cfs1,
                      fix_types_c O2 h2 cf2 tcs2, cofix_runs_c O2 h2 k fs2 (length tcs2) cfs2 with
                | Some tys1, Some bds1, Some tys2, Some bds2 =>
                    vseq (ctys n k tys1 tys2) (λ _, ctys n (k + length tcs1) bds1 bds2)
                | _, _, _, _ => VStuck SOracle
                end
              else VNot
          | None, _ => VStuck (SCofix cf1)
          | _, None => VStuck (SCofix cf2)
          end
      | None, _ => VStuck (SCofix cf1)
      | _, None => VStuck (SCofix cf2)
      end
  end

(** [conv_tys3]. *)
with ctys (n k : nat) (tys1 tys2 : list (H * word)) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match tys1, tys2 with
      | [], [] => VConv
      | (h1, w1) :: tys1, (h2, w2) :: tys2 => vseq (cv n Conv k h1 w1 h2 w2) (λ _, ctys n k tys1 tys2)
      | _, _ => VNot
      end
  end

(** [conv_funs3]. *)
with cfuns (n k : nat) (h1 : H) (fs1 : list word) (h2 : H) (fs2 : list word) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match fs1, fs2 with
      | [], [] => VConv
      | f1 :: fs1, f2 :: fs2 => vseq (cfun n Conv k h1 f1 h2 f2) (λ _, cfuns n k h1 fs1 h2 fs2)
      | _, _ => VNot
      end
  end.

End Check.

(** The two helpers stay folded in the soundness proof. *)
Arguments eta_c : simpl never.
Arguments cid_c : simpl never.
Arguments sort_c : simpl never.

(** ** Soundness

    On a [gmap] heap, with oracles that compute what [conv3]'s re-entry
    relations relate, [VConv] implies a [conv3] derivation. *)

Section Sound.
Context (sort_conv : conv_pb → sort → sort → Prop) (D : odec) (S1 S2 : side).
Context (const_eqb : kername → kername → bool).
Context (ind_eqb : inductive → inductive → bool) (sort_convb : conv_pb → sort → sort → bool).
Hypothesis const_eqb_sound : ∀ c1 c2, const_eqb c1 c2 = true → c1 = c2.
Hypothesis ind_eqb_sound : ∀ i1 i2, ind_eqb i1 i2 = true → i1 = i2.
Hypothesis sort_convb_sound : ∀ pb s1 s2, sort_convb pb s1 s2 = true → sort_conv pb s1 s2.
(** The decoder of a variable reads the heap: a heap that extends it
    decodes the same level (the copy [mk_cofix_body3] allocates holds fresh
    variables made before it). *)
Hypothesis dec_rel_mono : ∀ h h' p n, h ⊆ h' → dec_rel D h p = Some n → dec_rel D h' p = Some n.
Context (const_poly : kername → bool) (ind_poly : inductive → bool) (inst_convb : list Level.t → list Level.t → bool).
Hypothesis inst_convb_sound : ∀ ls1 ls2, inst_convb ls1 ls2 = true → inst_conv3 sort_conv ls1 ls2.

(** [UVars.subst_instance_sort] ([sort3]). *)
Definition subst_sort_inst (ls : list Level.t) (s : sort) : sort :=
  subst_instance (Instance.of_level_instance ls) s.

Definition lookup_heap (h : heap) (b : blk) : option block := h !! b.

(** The primitives of side [S] compute what [conv3]'s re-entry relations
    relate: the code is [sd_prog]; fresh variables extend the heap with
    [rel_accu] blocks; [so_alloc] allocates a fresh block; [so_apply],
    [so_type], [so_branch], [so_fixtype] are [run3] from [apply_st],
    [type_st], [apply_switch3]'s states and [fixtype_st]; [so_makeaccu]
    gives fragments of the side ([sd_makeaccu]), and the checker reads the
    code at the position it gives. *)
Record oracles_ok (S : side) (O : sideops heap) : Prop := {
  ok_code : so_code O = operand (sd_prog S);
  ok_accumulate : so_accumulate O = sd_acc S;
  ok_fresh : ∀ h k m h0 ws,
    so_fresh O h k m = Some (h0, ws) → h ⊆ h0 ∧ fresh_ok D S h0 k ws ∧ length ws = m;
  ok_ptrs : ∀ h, so_ptrs O h = true → GC.heap_ptrs h;
  ok_alloc : ∀ h t ws h' w,
    so_alloc O h t ws = Some (h', w) → ∃ b, w = WPtr b ∧ h !! b = None ∧ h' = <[b := Block t ws]> h;
  ok_apply : ∀ h c vf args h' r,
    so_apply O h c vf args = Some (h', r) → run3 S (apply_st S c vf args h) h' r;
  ok_type : ∀ h sw h' r, so_type O h sw = Some (h', r) → type_of_switch3 S h sw h' r;
  ok_branch : ∀ h sw tc a h' r, so_branch O h sw tc a = Some (h', r) → apply_switch3 S h sw tc a h' r;
  ok_fixtype : ∀ h tc et h' r, so_fixtype O h tc et = Some (h', r) → run3 S (fixtype_st tc et h) h' r;
  ok_makeaccu : ∀ n p, so_makeaccu O n = Some p → sd_makeaccu S n = Some p
}.

Context (O1 O2 : sideops heap).
Hypothesis O1_ok : oracles_ok S1 O1.
Hypothesis O2_ok : oracles_ok S2 O2.

(** *** The readers *)

Lemma plain_tagb_sound t : plain_tagb t = true → plain_tag t.
Proof.
  rw /plain_tagb /plain_tag => /andP [H /Z.ltb_lt Hl].
  repeat split; try exact: Hl; move=> E; rw E in H; by vm_compute in H.
Qed.

Lemma inst_words_c_eq h w : inst_words_c lookup_heap h w = inst_words h w.
Proof. done. Qed.

Lemma dec_levels_c_eq h ws : dec_levels_c (dec_level D) h ws = dec_levels (dec_level D) h ws.
Proof. elim: ws => [|w ws IH] //=. by rw IH. Qed.

Lemma dec_inst_c_eq h w : dec_inst_c lookup_heap (dec_level D) h w = dec_inst (dec_level D) h w.
Proof.
  rw /dec_inst_c /dec_inst inst_words_c_eq. case: (inst_words h w) => [[_ ws]|] //.
  exact: dec_levels_c_eq.
Qed.

Lemma whd_accu_c_sound n h w stk a stk' :
  whd_accu_c lookup_heap n h w stk = Some (a, stk') → whd_accu3 h w stk a stk'.
Proof.
  elim: n w stk => [|n IH] w stk //=.
  case: w => // b. rw /lookup_heap.
  case Hb: (h !! b) => [[t fs]|] //.
  case: fs Hb => [|f0 [|f1 [|w2 args]]] Hb //; case: w2 Hb => // ba Hb.
  case_bool_decide as Ht => //; subst t.
  case Hba: (h !! ba) => [[ta fa]|] //.
  case: (Z.eqb_spec ta 0) Hba => [->|N0] Hba.
  { case: fa Hba => [|p [|??]] Hba //= [<- <-]. exact: wa_id. }
  case: (Z.eqb_spec ta 1) Hba => [->|N1] Hba.
  { case: fa Hba => [|p [|??]] Hba //= [<- <-]. exact: wa_ind. }
  case: (Z.eqb_spec ta 2) Hba => [->|N2] Hba.
  { case: fa Hba => [|p [|??]] Hba //=. case Hp: (push_args args stk) => [|z [|??]] //=.
    - move=> [<- <-]. exact: wa_sort.
    - case: z Hp => [[|u [|??]]|?|??|?] Hp //= [<- <-]. exact: wa_sort_inst Hb Hba Hp.
    - by case: z Hp => [[|? [|??]]|?|??|?]. }
  case: (Z.eqb_spec ta 3) Hba => [->|N3] Hba.
  { case: fa Hba => [|wm [|a' [|??]]] Hba //; case: wm Hba => // m Hba H.
    apply: wa_proj; [exact: Hb|exact: Hba|exact: IH]. }
  case: (Z.eqb_spec ta 4) Hba => [->|N4] Hba.
  { case: fa Hba => [|a' [|wf [|??]]] Hba //; case: wf Hba => // bf Hba.
    case Hbf: (h !! bf) => [[tf ffs]|] //.
    case: ffs Hbf => [|fc [|fi [|f fargs]]] Hbf //.
    case_bool_decide as Htf => // H; subst tf.
    apply: wa_fix; [exact: Hb|exact: Hba|exact: Hbf|exact: IH]. }
  case: (Z.eqb_spec ta 5) Hba => [->|N5] Hba //.
  case: fa Hba => [|a' [|z [|??]]] Hba //= H. apply: wa_switch; [exact: Hb|exact: Hba|exact: IH].
Qed.

Lemma code_of_c_eq h w : code_of_c lookup_heap h w = code_of h w.
Proof. done. Qed.

Lemma relaccu_c_sound S h w c d :
  code_of h w = Some c → kind_of_closure (sd_prog S) c = VCaccu →
  relaccu_c (operand (sd_prog S)) w c = Some d → whd_val3 S h w d.
Proof.
  move=> Hc Hk. rw /relaccu_c. case Hm: (operand _ (c + 1)) => [m|] // [<-].
  exact: wv_relaccu Hc Hk Hm.
Qed.

Lemma whd_val_c_sound S (O : sideops heap) n h w d :
  so_code O = operand (sd_prog S) →
  whd_val_c lookup_heap (so_code O) n h w = Some d → whd_val3 S h w d.
Proof.
  move=> Hc. rw Hc. case: w => [i|b|t|c|c|b k]; last first.
  { rw /whd_val_c. case Hco: (code_of_c _ h (WInfix b k)) => [c|] //.
    case Hk: (kind_of_closure_c _ c) => //.
    - move=> [<-]. apply: wv_fix; [exact: Hco|exact: Hk].
    - apply: relaccu_c_sound; [exact: Hco|exact: Hk]. }
  all: rw /= //.
  (* [last first] reversed the goals: [WAtom], [WPtr], [WInt] *)
  - case Hp: (plain_tagb t) => //=; move=> [<-]. constructor. exact: plain_tagb_sound.
  - rw /lookup_heap. case Hb: (h !! b) => [[t fs]|] //.
    case: (Z.eqb_spec t 0) => [Et|Nt].
    + subst t. case: fs Hb => [|d0 [|c0 [|??]]] Hb //= [<-]. by constructor.
    + case: (Z.eqb_spec t Closure_tag) => [Et|Nc].
      * subst t. case: fs Hb => [|w0 fs] Hb //; case: w0 Hb => // c Hb.
        have Hco : code_of h (WPtr b) = Some c by rw /= Hb bool_decide_true.
        case Ha: (is_opc _ c ACCUMULATE).
        -- case Hcf: (cofix_accu_c _ h fs) => [[cf args]|].
           { move=> [<-]. move: Hcf. rw /cofix_accu_c /lookup_heap.
             case: fs Hb {Hco} => [|f1 [|[] // ba args']] Hb //.
             case Hba: (h !! ba) => [[t [|cf' fa]]|] //.
             case: ifP => // /orP Ht [<- <-].
             apply: wv_cofix; [exact: Hb|exact: Ha|exact: Hba|].
             by case: Ht => /Z.eqb_spec ->; [left|right]. }
           case Hw: (whd_accu_c _ _ _ _ _) => [[a stk]|] //=; move=> [<-].
           apply: wv_accu; [exact: Hb|exact: Ha|exact: whd_accu_c_sound Hw].
        -- case Hk: (kind_of_closure_c _ c).
           ++ move=> [<-]. apply: wv_fun; [exact: Hb|exact: Ha|exact: Hk].
           ++ move=> [<-]. apply: wv_fix; [exact: Hco|exact: Hk].
           ++ case: fs Hb {Hco} => [|f1 [|f args]] Hb //= [<-]. exact: wv_fix_partial Hb Hk.
           ++ apply: relaccu_c_sound; [exact: Hco|exact: Hk].
      * case Hp: (plain_tagb t) => /=.
        { move=> [<-]. apply: wv_block; [exact: Hb|exact: plain_tagb_sound]. }
        case: (Z.eqb_spec t parray_tag) => [Et|] //. subst t.
        case: fs Hb => [|d0 l] Hb //= [<-]. exact: wv_array.
  - move=> [<-]. by constructor.
Qed.

Lemma whd_val_c_fun S (O : sideops heap) n h w f :
  so_code O = operand (sd_prog S) →
  whd_val_c lookup_heap (so_code O) n h w = Some (W3fun f) → f = w.
Proof. move=> Hc /(whd_val_c_sound _ _ _ _ _ _ Hc) H. by inversion H. Qed.

Lemma closure_arity3_c_eq S (O : sideops heap) h w :
  so_code O = operand (sd_prog S) →
  closure_arity3_c lookup_heap (so_code O) h w = closure_arity3 S h w.
Proof. by move=> ->. Qed.

Lemma block_fields_c_sound h w fs :
  block_fields_c lookup_heap h w = Some fs → block_fields h w fs.
Proof.
  case: w => [?|b|t|?|?|??] //=.
  - rw /lookup_heap. case Hb: (h !! b) => [[t fs']|] //= [<-]. exact: bf_block Hb.
  - move=> [<-]. exact: bf_atom.
Qed.

Lemma code_wrapper_c_sound h w c :
  code_wrapper_c lookup_heap h w = Some c → code_wrapper h w c.
Proof.
  case: w => // b /=. rw /lookup_heap. case Hb: (h !! b) => [[t fs]|] //.
  case: fs Hb => [|w0 [|??]] Hb //; case: w0 Hb => // c' Hb.
  case: (Z.eqb_spec t Abstract_tag) => //= Et; move=> [<-]. subst t. by exists b.
Qed.

Lemma read_switch_c_sound h z sw :
  read_switch_c lookup_heap h z = Some sw → read_switch h z sw.
Proof.
  case: z => // bz /=. rw /lookup_heap. case Hb: (h !! bz) => [[t fs]|] //.
  case: fs Hb => [|wt [|wc [|an [|sv [|env [|??]]]]]] Hb //.
  case: (Z.eqb_spec t 0) => // Et. subst t.
  case Ht: (code_wrapper_c _ h wt) => [tc|] //.
  case Hc: (code_wrapper_c _ h wc) => [c|] //.
  case Hs: (block_fields_c _ h sv) => [stk|] //=; move=> [<-].
  apply: rsw; [exact: Hb|exact: code_wrapper_c_sound Ht|exact: code_wrapper_c_sound Hc
              |exact: block_fields_c_sound Hs].
Qed.

Lemma read_pairs_c_sound h ws ps :
  read_pairs_c lookup_heap h ws = Some ps → read_pairs h ws ps.
Proof.
  elim: ws ps => [|w ws IH] ps /=.
  - move=> [<-]. exact: rp_nil.
  - case: w => // bp. rw /lookup_heap. case Hb: (h !! bp) => [[t fs]|] //.
    case Hr: (read_pairs_c _ h ws) => [ps'|]; last by case: fs Hb => [|[]//? [|[]//? [|??]]] Hb.
    case: fs Hb => [|w0 [|w1 [|??]]] Hb //; case: w0 Hb => // tg Hb; case: w1 Hb => // a Hb.
    case: (Z.eqb_spec t 0) => //= Et; move=> [<-]. subst t. apply: rp_cons; [exact: Hb|exact: IH].
Qed.

Lemma read_annot_c_sound h w rt tc :
  read_annot_c lookup_heap h w = Some (rt, tc) → read_annot h w rt tc.
Proof.
  case: w => // ba /=. rw /lookup_heap. case Hb: (h !! ba) => [[t fs]|] //.
  case: fs Hb => [|wr [|tcw [|mss [|??]]]] Hb //.
  case: (Z.eqb_spec t 0) => // Et. subst t.
  case Hf: (block_fields_c _ h wr) => [ws|] //.
  case Hp: (read_pairs_c _ h ws) => [rt'|]; last by case: tcw Hb => // -[|[]|] .
  case: tcw Hb => // -[|[]|] // Hb [<- <-].
  - apply: ran; [exact: Hb|exact: block_fields_c_sound Hf|exact: read_pairs_c_sound Hp|done].
  - apply: ran; [exact: Hb|exact: block_fields_c_sound Hf|exact: read_pairs_c_sound Hp|done].
Qed.

(** *** Blocks of fixpoints *)

Lemma fix_ptr_c_sound f b i : fix_ptr_c f = Some (b, i) → fix_ptr f b i.
Proof.
  case: f => // [b' [<- <-]|b' k]; first exact: fp_first.
  rw /fix_ptr_c. case: ifP => // /Z.ltb_lt Hk [<- <-]. exact: fp_infix.
Qed.

Lemma codes_c_sound ws cs : codes_c ws = Some cs → ws = WCode <$> cs.
Proof.
  elim: ws cs => [|w ws IH] cs /=; first by move=> [<-].
  case: w => // c. case E: (codes_c ws) => [cs'|] // [<-]. by rw /= (IH _ E).
Qed.

Lemma fix_codes_c_sound fs j n cs :
  fix_codes_c fs j n = Some cs →
  length cs = n ∧ ∀ i c, cs !! i = Some c → fs !! (3 * (j + i))%nat = Some (WCode c).
Proof.
  elim: n j cs => [|n IH] j cs /=; first by move=> [<-].
  case E: (fs !! (3 * j)%nat) => [[]|] //; case R: (fix_codes_c fs (S j) n) => [cs'|] //.
  move=> [<-]. have [Hl Hi] := IH _ _ R. split; first by rw /= Hl.
  case=> [|i] c /=.
  - move=> [<-]. by rw Nat.add_0_r.
  - move=> /Hi. by rw Nat.add_succ_r -Nat.add_succ_l.
Qed.

Lemma read_fix_c_sound h f r :
  read_fix_c lookup_heap h f = Some r →
  read_fix h f (fb_blk r) (fb_idx r) (fb_fields r) (fb_codes r) (fb_tcodes r) (fb_info r).
Proof.
  rw /read_fix_c /lookup_heap.
  case P: (fix_ptr_c f) => [[b i]|] //.
  case Hb: (h !! b) => [[t fs]|] //. case_bool_decide as Ht => //; subst t.
  case L: (last fs) => [[] // tv|] //. case F1: (fs !! 1%nat) => [[] // inf|] //.
  case Htv: (h !! tv) => [[tg tws]|] //. case_bool_decide as Htg => //; subst tg.
  case C: (codes_c tws) => [tcs|] //. case FC: (fix_codes_c fs 0 (length tcs)) => [cs|] // [<-] /=.
  have [Hl Hi] := fix_codes_c_sound _ _ _ _ FC.
  apply: rfix; [exact: fix_ptr_c_sound P|exact: Hb|exact: L|by rw -(codes_c_sound _ _ C)|exact: F1
               |exact: Hl|move=> j c /Hi; by rw Nat.add_0_l].
Qed.

Lemma rec_args_c_sound cs1 cs2 :
  rec_args_c (operand (sd_prog S1)) (operand (sd_prog S2)) cs1 cs2 = true →
  Forall2 (λ c1 c2, ∃ r, operand (sd_prog S1) (c1 + 1) = Some r ∧
                         operand (sd_prog S2) (c2 + 1) = Some r) cs1 cs2.
Proof.
  elim: cs1 cs2 => [|c1 cs1 IH] [|c2 cs2] //=.
  case E1: (operand _ (c1 + 1)) => [r1|] //; case E2: (operand _ (c2 + 1)) => [r2|] //.
  move=> /andP [/Z.eqb_spec Er /IH H]. subst r2. constructor; [by exists r1|exact: H].
Qed.

Lemma fix_types_c_sound S (Op : sideops heap) h et tcs tys :
  oracles_ok S Op → fix_types_c Op h et tcs = Some tys →
  Forall2 (λ tc hr, run3 S (fixtype_st tc et h) hr.1 hr.2) tcs tys.
Proof.
  move=> HO. elim: tcs tys => [|tc tcs IH] tys /=; first by move=> [<-]; constructor.
  case E: (so_fixtype Op h tc et) => [[h' r]|] //; case R: (fix_types_c Op h et tcs) => [rs|] // [<-].
  constructor; [exact: (ok_fixtype _ _ HO _ _ _ _ _ E)|exact: IH].
Qed.

Lemma makeaccus_c_sound Sd (Op : sideops heap) k n ps :
  oracles_ok Sd Op → makeaccus_c Op k n = Some ps →
  length ps = n ∧ ∀ j p, ps !! j = Some p → makeaccu_at Sd p (k + j).
Proof.
  move=> HO. have Hc := ok_code _ _ HO.
  elim: n k ps => [|n IH] k ps /=; first by move=> [<-].
  case E: (so_makeaccu Op k) => [p|] //.
  rw Hc. case: ifP => // /andP [Hm /bool_decide_eq_true_1 Ho].
  case R: (makeaccus_c Op (S k) n) => [ps'|] // [<-].
  have [Hl Hi] := IH _ _ R. split; first by rw /= Hl.
  case=> [|j] q /=.
  - move=> [<-]. rw Nat.add_0_r. split; [exact: ok_makeaccu E|by split].
  - move=> /Hi. by rw Nat.add_succ_r -Nat.add_succ_l.
Qed.

Lemma alloc_bodies_c_sound S (Op : sideops heap) h env cs h' bs :
  oracles_ok S Op → alloc_bodies_c Op h env cs = Some (h', bs) →
  h ⊆ h' ∧ length bs = length cs ∧
  ∀ j c w, cs !! j = Some c → bs !! j = Some w → ∃ bj, w = WPtr bj ∧
    h' !! bj = Some (Block Closure_tag [WCode (c + 2); WInt 2; env]).
Proof.
  move=> HO. elim: cs h bs => [|c cs IH] h bs /=; first by move=> [<- <-].
  case A: (so_alloc Op h _ _) => [[h1 w]|] //; case R: (alloc_bodies_c Op h1 env cs) => [[h2 ws]|] // [? ?].
  subst h2 bs.
  have [b [? [Hb ?]]] := ok_alloc _ _ HO _ _ _ _ _ A. subst w h1.
  have [Hs [Hl Hi]] := IH _ _ R.
  split_and!.
  - exact: (transitivity (insert_subseteq _ _ _ Hb) Hs).
  - by rw /= Hl.
  - case=> [|j] c' w' /=.
    + move=> [<-] [<-]. exists b. split => //. apply: lookup_weaken Hs. exact: lookup_insert_eq.
    + exact: Hi.
Qed.

Lemma mk_fix_body_c_sound S (Op : sideops heap) h k r h' bs :
  oracles_ok S Op → mk_fix_body_c Op h k r = Some (h', bs) →
  mk_fix_body3 S h k (fb_fields r) (fb_codes r) (fb_info r) h' bs.
Proof.
  move=> HO. rw /mk_fix_body_c.
  case M: (makeaccus_c Op k _) => [ps|] //.
  case A: (so_alloc Op h _ _) => [[h0 [] // b']|] //.
  case B: (alloc_bodies_c _ _ _ _) => [[h1 bs1]|] //. case P: (so_ptrs Op h1) => // -[<- <-].
  have [b [[?] [Hb ?]]] := ok_alloc _ _ HO _ _ _ _ _ A. subst b' h0.
  have [Hl Hm] := makeaccus_c_sound _ _ _ _ _ HO M.
  have [Hs [Hlb Hi]] := alloc_bodies_c_sound _ _ _ _ _ _ _ HO B.
  apply: (mfb _ _ _ _ _ _ _ ps b); [| exact: ok_ptrs _ _ HO _ P|exact: Hl|exact: Hm| |exact: Hlb|exact: Hi].
  - exact: (transitivity (insert_subseteq _ _ _ Hb) Hs).
  - apply: lookup_weaken Hs. exact: lookup_insert_eq.
Qed.

(** *** Blocks of cofixpoints *)

Lemma cofix_bodies_c_sound Sd (O : sideops heap) n h fs j m cfs :
  so_code O = operand (sd_prog Sd) →
  cofix_bodies_c lookup_heap (so_code O) n h fs j m = Some cfs →
  length cfs = m ∧ ∀ i cfi, cfs !! i = Some cfi →
    ∃ a w o, fs !! (j + i + 2)%nat = Some a ∧ whd_val3 Sd h a (W3cofix w cfi o).
Proof.
  move=> Hc. elim: m j cfs => [|m IH] j cfs /=; first by move=> [<-].
  case E: (fs !! (j + 2)%nat) => [a|] //.
  case R: (cofix_bodies_c _ _ n h fs (S j) m) => [cfs'|] //.
  case W: (whd_val_c _ _ n h a) => [d|] //. case: d W => [??|?|?|??|???|???|w cfj o|??] W; try by clear W.
  move=> [<-].
  have [Hl Hi] := IH _ _ R. split; first by rw /= Hl.
  case=> [|i] cfi /=.
  - move=> [<-]. exists a, w, o. rw Nat.add_0_r. split; [exact: E|exact: whd_val_c_sound Hc W].
  - move=> /Hi. by have -> : (j + S i = S j + i)%nat by lia.
Qed.

Lemma read_cofix_c_sound S (O : sideops heap) n h cf fs tcs cfs :
  so_code O = operand (sd_prog S) →
  read_cofix_c lookup_heap (so_code O) n h cf = Some (fs, tcs, cfs) → read_cofix S h cf fs tcs cfs.
Proof.
  move=> Hc. case: cf => [?|b|?|?|?|??] //. rw /read_cofix_c /lookup_heap.
  case Hb: (h !! b) => [[t fs']|] //. case_bool_decide as Ht => //; subst t.
  case L: (last fs') => [[] // tv|] //.
  case Htv: (h !! tv) => [[tg tws]|] //. case_bool_decide as Htg => //; subst tg.
  case C: (codes_c tws) => [tcs'|] //.
  case B: (cofix_bodies_c _ _ n h fs' 0 _) => [cfs'|] // [<- <- <-].
  have [Hl Hi] := cofix_bodies_c_sound _ _ _ _ _ _ _ _ Hc B.
  apply: rcofix; [done|exact: Hb|exact: L|by rw -(codes_c_sound _ _ C)|exact: Hl|].
  move=> j cfj /Hi. by rw Nat.add_0_l.
Qed.

Lemma current_cofix_c_sound cf cfs i : current_cofix_c cf cfs = Some i → current_cofix3 cf cfs i.
Proof.
  elim: cfs i => [|cf' cfs IH] i //=.
  case_bool_decide as E.
  - move=> [<-]. subst cf'. split => // j Hj. lia.
  - case R: (current_cofix_c cf cfs) => [i'|] //= [<-]. have [Hi Hlt] := IH _ R.
    split => //. case=> [|j] Hj /=; first by move=> [?].
    apply: Hlt. lia.
Qed.

Lemma rel_accu_mono S h h' n w : h ⊆ h' → rel_accu D S h n w → rel_accu D S h' n w.
Proof.
  move=> Hs [b [ba [p [-> [Hb [Hba [Hd Hp]]]]]]]. exists b, ba, p.
  split_and!; [done|exact: lookup_weaken Hb Hs|exact: lookup_weaken Hba Hs|exact: dec_rel_mono Hs Hd|].
  case: p Hp {Hd Hba} => //= bp [bl [Hbl Ht]]. exists bl. split => //. exact: lookup_weaken Hbl Hs.
Qed.

Lemma fresh_ok_mono S h h' k ws : h ⊆ h' → fresh_ok D S h k ws → fresh_ok D S h' k ws.
Proof.
  move=> Hs. elim: ws k => [|w ws IH] k //= [H1 H2].
  split; [exact: rel_accu_mono Hs H1|exact: IH].
Qed.

Lemma mk_cofix_body_c_sound S (Op : sideops heap) h k fs ndef c h' r :
  oracles_ok S Op → mk_cofix_body_c Op h k fs ndef c = Some (h', r) →
  mk_cofix_body3 D S h k fs ndef c h' r.
Proof.
  move=> HO. rw /mk_cofix_body_c (ok_accumulate _ _ HO).
  case F: (so_fresh Op h k ndef) => [[h0 rels]|] //.
  case A1: (so_alloc Op h0 _ _) => [[h1 [] // be]|] //.
  case A2: (so_alloc Op h1 _ _) => [[h2 [] // bat]|] //.
  case A3: (so_alloc Op h2 _ _) => [[h3 [] // bs]|] //. case P: (so_ptrs Op h3) => // Ap.
  have [Hs0 [Hfr Hl]] := ok_fresh _ _ HO _ _ _ _ _ F.
  have [b1 [[E1] [Hb1 Eh1]]] := ok_alloc _ _ HO _ _ _ _ _ A1. subst b1.
  have [b2 [[E2] [Hb2 Eh2]]] := ok_alloc _ _ HO _ _ _ _ _ A2. subst b2.
  have [b3 [[E3] [Hb3 Eh3]]] := ok_alloc _ _ HO _ _ _ _ _ A3. subst b3.
  have Q1 : h0 ⊆ h1 by rw Eh1; exact: insert_subseteq.
  have Q2 : h1 ⊆ h2 by rw Eh2; exact: insert_subseteq.
  have Q3 : h2 ⊆ h3 by rw Eh3; exact: insert_subseteq.
  have Q03 : h0 ⊆ h3 by etrans; [exact: Q1|etrans; [exact: Q2|exact: Q3]].
  apply: (mcb _ _ _ _ _ _ _ h3 rels be bat bs).
  - etrans; [exact: Hs0|exact: Q03].
  - exact: ok_ptrs _ _ HO _ P.
  - exact: (lookup_weaken_None _ _ _ Hb1 Hs0).
  - apply: (lookup_weaken_None _ _ _ Hb2). etrans; [exact: Hs0|exact: Q1].
  - apply: (lookup_weaken_None _ _ _ Hb3). etrans; [exact: Hs0|etrans; [exact: Q1|exact: Q2]].
  - move=> E. move: Hb3. rw -E.
    have -> : h2 !! be = Some (Block Closure_tag (WCode c :: take 1 (drop 1 fs) ++ rels ++ drop (2 + ndef) fs)) by
      apply: lookup_weaken Q2; rw Eh1; exact: lookup_insert_eq.
    done.
  - exact: fresh_ok_mono Q03 Hfr.
  - exact: Hl.
  - have Q13 : h1 ⊆ h3 by etrans; [exact: Q2|exact: Q3].
    apply: lookup_weaken Q13. rw Eh1. exact: lookup_insert_eq.
  - apply: lookup_weaken Q3. rw Eh2. exact: lookup_insert_eq.
  - rw Eh3. exact: lookup_insert_eq.
  - exact: (ok_apply _ _ HO _ _ _ _ _ _ Ap).
Qed.

Lemma cofix_runs_c_sound S (Op : sideops heap) h k fs ndef cfs bds :
  oracles_ok S Op → cofix_runs_c lookup_heap Op h k fs ndef cfs = Some bds →
  Forall2 (λ cfj hr, ∃ c, code_of h cfj = Some c ∧ mk_cofix_body3 D S h k fs ndef c hr.1 hr.2) cfs bds.
Proof.
  move=> HO. elim: cfs bds => [|cfj cfs IH] bds /=; first by move=> [<-]; constructor.
  case C: (code_of_c _ h cfj) => [c|] //.
  case M: (mk_cofix_body_c Op h k fs ndef c) => [[h' r]|] //.
  case R: (cofix_runs_c _ Op h k fs ndef cfs) => [rs|] // [<-].
  constructor; last exact: IH.
  exists c. split; [exact: C|exact: mk_cofix_body_c_sound HO M].
Qed.

Lemma vseq_conv v e : vseq v e = VConv → v = VConv ∧ e tt = VConv.
Proof. by case: v. Qed.

(** *** The re-entries *)

Lemma apply_fresh_c_sound S (O : sideops heap) h vf k m h' r :
  oracles_ok S O → (0 < m)%nat →
  apply_fresh_c lookup_heap O h vf k m = Some (h', r) → apply_fresh3 D S h vf k m h' r.
Proof.
  move=> HO Hm. rw /apply_fresh_c.
  case Hf: (so_fresh O h k m) => [[h0 ws]|] //.
  case Hc: (code_of_c _ h0 vf) => [c|] //. case P: (so_ptrs O h0) => // Ha.
  have [Hsub [Hfr Hl]] := ok_fresh _ _ HO _ _ _ _ _ Hf.
  apply: af; [exact: Hsub|exact: ok_ptrs _ _ HO _ P|exact: Hfr|exact: Hl|exact: Hm|exact: Hc
             |exact: (ok_apply _ _ HO _ _ _ _ _ _ Ha)].
Qed.

Lemma apply_whd_c_sound S (O : sideops heap) h k d h' r :
  oracles_ok S O → apply_whd_c lookup_heap O h k d = Some (h', r) → apply_whd3 D S h k d h' r.
Proof.
  move=> HO. case: d => [??|f|?|??|w a stk|w f o|w cf o|??] //= Ha.
  - apply: aw_fun. exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ HO (Nat.lt_0_1) Ha).
  - apply: aw_accu. exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ HO (Nat.lt_0_1) Ha).
  - apply: aw_fix. exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ HO (Nat.lt_0_1) Ha).
  - apply: aw_cofix. exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ HO (Nat.lt_0_1) Ha).
Qed.

Lemma eta_c_sound h1 d1 h2 d2 k e :
  is_fun3 d1 && is_fun3 d2 = false →
  eta_c lookup_heap O1 O2 h1 d1 h2 d2 k e = VConv →
  ∃ h1' r1 h2' r2, xorb (is_fun3 d1) (is_fun3 d2) = true ∧
    apply_whd3 D S1 h1 k d1 h1' r1 ∧ apply_whd3 D S2 h2 k d2 h2' r2 ∧ e h1' r1 h2' r2 = VConv.
Proof.
  rw /eta_c => Hb. case: ifP => // Hor. case: ifP => // _.
  case E1: (apply_whd_c _ O1 h1 k d1) => [[h1' r1]|] //.
  case E2: (apply_whd_c _ O2 h2 k d2) => [[h2' r2]|] // He.
  exists h1', r1, h2', r2. split_and!; last done.
  - move: Hb Hor. by case: (is_fun3 d1); case: (is_fun3 d2).
  - exact: (apply_whd_c_sound _ _ _ _ _ _ _ O1_ok E1).
  - exact: (apply_whd_c_sound _ _ _ _ _ _ _ O2_ok E2).
Qed.

Lemma id_key_c_rel h a r : id_key_c (dec_rel D) (dec_const D) h a = Some (K3rel r) → id_level3 D h a r.
Proof.
  case: a => [p|p|p|p ?|m] //=.
  - case: (dec_rel D h p) (@il_key D h p) => [n|] Hk; first by case=> <-; exact: Hk.
    by case: (dec_const D h p).
  - case: ifP => // /Z.leb_le Hm [<-]. rw -{1}(Z2Nat.id m Hm). exact: il_rel.
Qed.

Lemma id_key_c_const h a c :
  id_key_c (dec_rel D) (dec_const D) h a = Some (K3const c) → ∃ p, a = A3id p ∧ dec_const D h p = Some c.
Proof.
  case: a => [p|p|p|p ?|m] //=; last by case: ifP.
  case: (dec_rel D h p) => // ; case E: (dec_const D h p) => [c'|] // [<-].
  by exists p.
Qed.

Lemma cid_c_sound pb k h1 a1 s1 h2 a2 s2 e ei :
  cid_c lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_level D) const_poly inst_convb
    h1 a1 s1 h2 a2 s2 e ei = VConv →
  (e tt = VConv → conv_stack3 sort_conv D S1 S2 k h1 s1 h2 s2) →
  (∀ s1' s2' args1 args2, ei s1' s2' args1 args2 = VConv →
     conv_stack3 sort_conv D S1 S2 k h1 s1' h2 s2' ∧ conv_args3 sort_conv D S1 S2 k h1 args1 h2 args2) →
  conv_atom3 sort_conv D S1 S2 pb k h1 a1 s1 h2 a2 s2.
Proof.
  rw /cid_c => + He Hei.
  case E1: (id_key_c (dec_rel D) (dec_const D) h1 a1) => [[r1|c1]|];
    case E2: (id_key_c (dec_rel D) (dec_const D) h2 a2) => [[r2|c2]|] //.
  - case: ifP => // /andP [/Nat.eqb_spec Er Hcs] /He Hs. subst r2.
    exact: ca3_rel (id_key_c_rel _ _ _ E1) (id_key_c_rel _ _ _ E2) Hcs Hs.
  - case: ifP => // /andP [/const_eqb_sound Ec Hcs]. subst c2.
    have [p1 [-> D1]] := id_key_c_const _ _ _ E1; have [p2 [-> D2]] := id_key_c_const _ _ _ E2.
    case: (const_poly c1); last by move=> /He Hs; exact: ca3_const D1 D2 Hcs Hs.
    clear He; rw /cinst_c. case: s1 Hcs => [|[[|u1 args1]|?|??|?] s1'] //; case: s2 => [|[[|u2 args2]|?|??|?] s2'] //= Hcs.
    rw !dec_inst_c_eq.
    case I1: (dec_inst _ h1 u1) => [ls1|] //; case I2: (dec_inst _ h2 u2) => [ls2|] //.
    case: ifP => // /inst_convb_sound Hu /Hei [Hs Ha].
    exact: ca3_const_inst D1 D2 Hcs I1 I2 Hu Hs Ha.
Qed.

Lemma sort_c_sound h a s :
  sort_c lookup_heap (dec_sort D) (dec_level D) subst_sort_inst h a = Some s → sort3 D h a s.
Proof.
  case: a => [p|p|p|p u|m]; rw /sort_c //.
  - exact: so3_sort.
  - rw dec_inst_c_eq. case Ds: (dec_sort D p) => [s0|] //. case Di: (dec_inst _ h u) => [ls|] // [<-].
    exact: so3_inst Ds Di.
Qed.

Lemma branch_arg_c_sound S (O : sideops heap) h k tag ar ha a :
  oracles_ok S O → branch_arg_c O h k tag ar = Some (ha, a) → branch_arg3 D S h k tag ar ha a.
Proof.
  move=> HO. rw /branch_arg_c.
  case: (Z.eqb_spec ar 0) => [Har|N0].
  { move=> [<- <-]. exact: ba_const. }
  case: ifP => // /Z.ltb_lt Hpos.
  case Hf: (so_fresh O h k (Z.to_nat ar)) => [[h0 ws]|] //.
  have [Hsub [Hfr Hl]] := ok_fresh _ _ HO _ _ _ _ _ Hf.
  case P: (so_ptrs O h0) => //=. have Hp := ok_ptrs _ _ HO _ P.
  case: (Z.ltb_spec tag 245) => Ht Hal;
    have [b [-> [Hb ->]]] := ok_alloc _ _ HO _ _ _ _ _ Hal.
  - exact: ba_block.
  - exact: ba_ext.
Qed.

Lemma branch_c_sound S (O : sideops heap) h k sw tc tag ar h' r :
  oracles_ok S O → branch_c O h k sw tc tag ar = Some (h', r) →
  ∃ ha a, branch_arg3 D S h k tag ar ha a ∧ apply_switch3 S ha sw tc a h' r.
Proof.
  move=> HO. rw /branch_c. case Hb: (branch_arg_c O h k tag ar) => [[ha a]|] // Hs.
  exists ha, a. split; [exact: branch_arg_c_sound HO Hb|exact: (ok_branch _ _ HO _ _ _ _ _ _ Hs)].
Qed.

Lemma rt_eqb_sound rt1 rt2 : rt_eqb rt1 rt2 = true → rt1 = rt2.
Proof. rw /rt_eqb. by case_bool_decide. Qed.

(** The checker, instantiated on [gmap] heaps and the decoders of [D]. *)
Abbreviation CV := (cv lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CWHD := (cwhd lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CFUN := (cfun lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CATOM := (catom lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CSTACK := (cstack lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CBRANCHES :=
  (cbranches lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CARGS := (cargs lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CFIX := (cfix lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CCOFIX := (ccofix lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CTYS := (ctys lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).
Abbreviation CFUNS := (cfuns lookup_heap (dec_rel D) (dec_const D) const_eqb (dec_ind D) ind_eqb (dec_sort D) sort_convb
  (dec_level D) subst_sort_inst const_poly ind_poly inst_convb O1 O2).

Theorem conv3_check_sound n :
  (∀ pb k h1 w1 h2 w2, CV n pb k h1 w1 h2 w2 = VConv → conv3 sort_conv D S1 S2 pb k h1 w1 h2 w2) ∧
  (∀ pb k h1 d1 h2 d2, CWHD n pb k h1 d1 h2 d2 = VConv → conv_whd3 sort_conv D S1 S2 pb k h1 d1 h2 d2) ∧
  (∀ pb k h1 f1 h2 f2, CFUN n pb k h1 f1 h2 f2 = VConv → conv_fun3 sort_conv D S1 S2 pb k h1 f1 h2 f2) ∧
  (∀ pb k h1 a1 s1 h2 a2 s2,
     CATOM n pb k h1 a1 s1 h2 a2 s2 = VConv → conv_atom3 sort_conv D S1 S2 pb k h1 a1 s1 h2 a2 s2) ∧
  (∀ k h1 s1 h2 s2, CSTACK n k h1 s1 h2 s2 = VConv → conv_stack3 sort_conv D S1 S2 k h1 s1 h2 s2) ∧
  (∀ k h1 sw1 tc1 h2 sw2 tc2 rt,
     CBRANCHES n k h1 sw1 tc1 h2 sw2 tc2 rt = VConv →
     conv_branches3 sort_conv D S1 S2 k h1 sw1 tc1 h2 sw2 tc2 rt) ∧
  (∀ k h1 ws1 h2 ws2, CARGS n k h1 ws1 h2 ws2 = VConv → conv_args3 sort_conv D S1 S2 k h1 ws1 h2 ws2) ∧
  (∀ k h1 f1 h2 f2, CFIX n k h1 f1 h2 f2 = VConv → conv_fix3 sort_conv D S1 S2 k h1 f1 h2 f2) ∧
  (∀ k h1 cf1 h2 cf2, CCOFIX n k h1 cf1 h2 cf2 = VConv → conv_cofix3 sort_conv D S1 S2 k h1 cf1 h2 cf2) ∧
  (∀ k tys1 tys2, CTYS n k tys1 tys2 = VConv → conv_tys3 sort_conv D S1 S2 k tys1 tys2) ∧
  (∀ k h1 fs1 h2 fs2, CFUNS n k h1 fs1 h2 fs2 = VConv → conv_funs3 sort_conv D S1 S2 k h1 fs1 h2 fs2).
Proof.
  have Hc1 := ok_code _ _ O1_ok. have Hc2 := ok_code _ _ O2_ok.
  elim: n => [|n [IHv [IHw [IHf [IHa [IHs [IHb [IHg [IHx [IHc [IHt IHfs]]]]]]]]]]].
  { by repeat split; move=> *. }
  repeat split.
  - (* cv *)
    move=> pb k h1 w1 h2 w2 /=.
    case E1: (whd_val_c _ _ n h1 w1) => [d1|] //=.
    case E2: (whd_val_c _ _ n h2 w2) => [d2|] //= /IHw H.
    apply: c3_whd; [exact: whd_val_c_sound Hc1 E1|exact: whd_val_c_sound Hc2 E2|exact: H].
  - (* cwhd *)
    move=> pb k h1 d1 h2 d2 /=.
    case: d1 => [a1 c1|f1|i1|t1 fs1|w1 a1 s1|w1 f1 [a1|]|w1 f1 [a1|]|es1 e1];
      case: d2 => [a2 c2|f2|i2|t2 fs2|w2 a2 s2|w2 f2 [a2|]|w2 f2 [a2|]|es2 e2] //=;
      try (move=> /eta_c_sound-/(_ erefl) [h1' [r1 [h2' [r2 [Hx [A1 [A2 /IHv H]]]]]]];
           exact: cw3_eta Hx A1 A2 H).
    + move=> /vseq_conv /= [/IHv Ha /IHf Hc]. exact: cw3_prod.
    + move=> /IHf H. exact: cw3_fun.
    + case: (Z.eqb_spec i1 i2) => // <- _. exact: cw3_const.
    + case: ifP => // /andP [/Z.eqb_spec <- _] /IHg H. exact: cw3_block.
    + move=> /IHa H. exact: cw3_accu.
    + case: ifP => // /Nat.eqb_spec Hl /vseq_conv [/IHx Hx /IHg Hg]. exact: cw3_fix_app.
    + move=> /IHx H. exact: cw3_fix.
    + case: ifP => // /Nat.eqb_spec Hl /vseq_conv [/IHc Hx /IHg Hg]. exact: cw3_cofix_app.
    + move=> /IHc H. exact: cw3_cofix.
    + case: ifP => // /Nat.eqb_spec Hl /vseq_conv [/IHg Hg /IHv Hv]. exact: cw3_array.
  - (* cfun *)
    move=> pb k h1 f1 h2 f2 /=.
    case E1: (whd_val_c _ _ n h1 f1) => [[?|g1|?|??|???|???|???|??]|] //=.
    case E2: (whd_val_c _ _ n h2 f2) => [[?|g2|?|??|???|???|???|??]|] //=.
    have ? := whd_val_c_fun _ _ _ _ _ _ Hc1 E1. have ? := whd_val_c_fun _ _ _ _ _ _ Hc2 E2. subst g1 g2.
    rw (closure_arity3_c_eq _ _ _ _ Hc1) (closure_arity3_c_eq _ _ _ _ Hc2).
    case A1: (closure_arity3 S1 h1 f1) => [a1|] //=.
    case A2: (closure_arity3 S2 h2 f2) => [a2|] //=.
    case: ifP => // /Z.ltb_lt Hm.
    have Hm' : (0 < Z.to_nat (Z.min a1 a2))%nat by lia.
    case E1': (apply_fresh_c _ O1 h1 f1 k _) => [[h1' r1]|] //=.
    case E2': (apply_fresh_c _ O2 h2 f2 k _) => [[h2' r2]|] //= /IHv H.
    have Ha1 := apply_fresh_c_sound _ _ _ _ _ _ _ _ O1_ok Hm' E1'.
    have Ha2 := apply_fresh_c_sound _ _ _ _ _ _ _ _ O2_ok Hm' E2'.
    apply: cf3; [exact: whd_val_c_sound Hc1 E1|exact: whd_val_c_sound Hc2 E2|exact: A1|exact: A2
                |exact: Hm|exact: Ha1|exact: Ha2|exact: H].
  - (* catom *)
    move=> pb k h1 a1 s1 h2 a2 s2 /=.
    have Hei : ∀ s1' s2' args1 args2,
        vseq (CSTACK n k h1 s1' h2 s2') (λ _, CARGS n k h1 args1 h2 args2) = VConv →
        conv_stack3 sort_conv D S1 S2 k h1 s1' h2 s2' ∧ conv_args3 sort_conv D S1 S2 k h1 args1 h2 args2.
    { move=> s1' s2' args1 args2 /vseq_conv [/IHs ? /IHg ?]. by split. }
    case: a1 => [p1|p1|p1|p1 q1|m1]; case: a2 => [p2|p2|p2|p2 q2|m2] //=;
      try (move=> /cid_c_sound; apply; [exact: IHs|exact: Hei]);
      try (case E1: (sort_c _ _ _ _ h1 _) => [so1|] //=; case E2: (sort_c _ _ _ _ h2 _) => [so2|] //=;
           case: ifP => // /sort_convb_sound Hs _;
           exact: ca3_sort_inst (sort_c_sound _ _ _ E1) (sort_c_sound _ _ _ E2) Hs).
    case D1: (dec_ind D p1) => [i1|] //=; case D2: (dec_ind D p2) => [i2|] //=.
    case: ifP => // /andP [/ind_eqb_sound Ei Hcs]. subst i2.
    case: (ind_poly i1); last by move=> /IHs H; exact: ca3_ind D1 D2 Hcs H.
    rw /cinst_c. case: s1 Hcs => [|[[|u1 args1]|?|??|?] s1'] //; case: s2 => [|[[|u2 args2]|?|??|?] s2'] //= Hcs.
    rw !dec_inst_c_eq.
    case I1: (dec_inst _ h1 u1) => [ls1|] //; case I2: (dec_inst _ h2 u2) => [ls2|] //.
    case: ifP => // /inst_convb_sound Hu /Hei [Hs Ha].
    exact: ca3_ind_inst D1 D2 Hcs I1 I2 Hu Hs Ha.
  - (* cstack *)
    move=> k h1 s1 h2 s2 /=.
    case: s1 => [|[a1|z1|f1 a1|m1] s1]; case: s2 => [|[a2|z2|f2 a2|m2] s2] //=.
    + move=> _. exact: cs3_nil.
    + move=> /vseq_conv /= [/IHg Ha /IHs Hs]. exact: cs3_app.
    + case R1: (read_switch_c _ h1 z1) => [sw1|] //=.
      case R2: (read_switch_c _ h2 z2) => [sw2|] //=.
      case A1: (read_annot_c _ h1 (s3_annot sw1)) => [[rt1 tc1]|] //=.
      case A2: (read_annot_c _ h2 (s3_annot sw2)) => [[rt2 tc2]|] //=.
      case: ifP => // /rt_eqb_sound Ert. subst rt2.
      case T1: (so_type O1 h1 sw1) => [[h1' vt1]|] //=.
      case T2: (so_type O2 h2 sw2) => [[h2' vt2]|] //=.
      move=> /vseq_conv /= [/IHv Hvt] /vseq_conv /= [/IHb Hb /IHs Hs].
      have Rs1 := read_switch_c_sound _ _ _ R1. have Rs2 := read_switch_c_sound _ _ _ R2.
      have Ra1 := read_annot_c_sound _ _ _ _ A1. have Ra2 := read_annot_c_sound _ _ _ _ A2.
      apply: cs3_switch; [exact: Rs1|exact: Rs2|exact: Ra1|exact: Ra2|done
                         |exact: (ok_type _ _ O1_ok _ _ _ _ T1)
                         |exact: (ok_type _ _ O2_ok _ _ _ _ T2)
                         |exact: Hvt|exact: Hb|exact: Hs].
    + move=> /vseq_conv /= [/IHx Hx] /vseq_conv /= [/IHg Hg /IHs Hs]. exact: cs3_fix.
    + case: (Z.eqb_spec m1 m2) => // <- /IHs Hs. exact: cs3_proj.
  - (* cbranches *)
    move=> k h1 sw1 tc1 h2 sw2 tc2 rt /=.
    case: rt => [|[tag ar] rt] /=.
    + move=> _. exact: cb3_nil.
    + case E1: (branch_c O1 h1 k sw1 tc1 tag ar) => [[h1' r1]|] //=.
      case E2: (branch_c O2 h2 k sw2 tc2 tag ar) => [[h2' r2]|] //=.
      move=> /vseq_conv /= [/IHv Hc /IHb Hb].
      have [ha1 [a1 [Hba1 Has1]]] := branch_c_sound _ _ _ _ _ _ _ _ _ _ O1_ok E1.
      have [ha2 [a2 [Hba2 Has2]]] := branch_c_sound _ _ _ _ _ _ _ _ _ _ O2_ok E2.
      exact: cb3_cons Hba1 Hba2 Has1 Has2 Hc Hb.
  - (* cargs *)
    move=> k h1 ws1 h2 ws2 /=.
    case: ws1 => [|w1 ws1]; case: ws2 => [|w2 ws2] //=.
    + move=> _. exact: ca3_nil.
    + move=> /vseq_conv /= [/IHv H1 /IHg H2]. exact: ca3_cons.
  - (* cfix *)
    move=> k h1 f1 h2 f2 /=.
    case R1: (read_fix_c _ h1 f1) => [r1|] //=; case R2: (read_fix_c _ h2 f2) => [r2|] //=.
    case: ifP => //; rw /check_fix_c Hc1 Hc2 => /andP [/andP [/Nat.eqb_spec Ei /Nat.eqb_spec Hl] Hr].
    case T1: (fix_types_c O1 h1 _ _) => [tys1|] //=; case T2: (fix_types_c O2 h2 _ _) => [tys2|] //=.
    case M1: (mk_fix_body_c O1 h1 k r1) => [[h1' bs1]|] //=.
    case M2: (mk_fix_body_c O2 h2 k r2) => [[h2' bs2]|] //=.
    move=> /vseq_conv [/IHt Ht /IHfs Hfs].
    have F1 := read_fix_c_sound _ _ _ R1. have F2 := read_fix_c_sound _ _ _ R2. rw -Ei in F2.
    apply: cfix3; [exact: F1|exact: F2|exact: Hl|exact: rec_args_c_sound Hr
                  |exact: (fix_types_c_sound _ _ _ _ _ _ O1_ok T1)
                  |exact: (fix_types_c_sound _ _ _ _ _ _ O2_ok T2)
                  |exact: (mk_fix_body_c_sound _ _ _ _ _ _ _ O1_ok M1)
                  |exact: (mk_fix_body_c_sound _ _ _ _ _ _ _ O2_ok M2)
                  |exact: Ht|exact: Hfs].
  - (* ccofix *)
    move=> k h1 cf1 h2 cf2 /=.
    case R1: (read_cofix_c _ _ n h1 cf1) => [[[fs1 tcs1] cfs1]|] //=.
    case R2: (read_cofix_c _ _ n h2 cf2) => [[[fs2 tcs2] cfs2]|] //=.
    case I1: (current_cofix_c cf1 cfs1) => [i1|] //=.
    case I2: (current_cofix_c cf2 cfs2) => [i2|] //=.
    case: ifP => // /andP [/Nat.eqb_spec Ei /Nat.eqb_spec Hl]. subst i2.
    case T1: (fix_types_c O1 h1 cf1 tcs1) => [tys1|] //=.
    case B1: (cofix_runs_c _ O1 h1 k fs1 _ cfs1) => [bds1|] //=.
    case T2: (fix_types_c O2 h2 cf2 tcs2) => [tys2|] //=.
    case B2: (cofix_runs_c _ O2 h2 k fs2 _ cfs2) => [bds2|] //=.
    move=> /vseq_conv [/IHt Ht /IHt Hb].
    apply: ccofix3; [exact: read_cofix_c_sound Hc1 R1|exact: read_cofix_c_sound Hc2 R2
                    |exact: current_cofix_c_sound I1|exact: current_cofix_c_sound I2|exact: Hl
                    |exact: (fix_types_c_sound _ _ _ _ _ _ O1_ok T1)
                    |exact: (fix_types_c_sound _ _ _ _ _ _ O2_ok T2)
                    |exact: (cofix_runs_c_sound _ _ _ _ _ _ _ _ O1_ok B1)
                    |exact: (cofix_runs_c_sound _ _ _ _ _ _ _ _ O2_ok B2)
                    |exact: Ht|exact: Hb].
  - (* ctys *)
    move=> k tys1 tys2 /=.
    case: tys1 => [|[h1 w1] tys1]; case: tys2 => [|[h2 w2] tys2] //=.
    + move=> _. exact: ct3_nil.
    + move=> /vseq_conv /= [/IHv H1 /IHt H2]. exact: ct3_cons.
  - (* cfuns *)
    move=> k h1 fs1 h2 fs2 /=.
    case: fs1 => [|f1 fs1]; case: fs2 => [|f2 fs2] //=.
    + move=> _. exact: cfs3_nil.
    + move=> /vseq_conv /= [/IHf H1 /IHfs H2]. exact: cfs3_cons.
Qed.

(** The entry point: the comparison of two words. *)
Corollary cv_sound n pb k h1 w1 h2 w2 :
  CV n pb k h1 w1 h2 w2 = VConv → conv3 sort_conv D S1 S2 pb k h1 w1 h2 w2.
Proof. exact: (conv3_check_sound n).1. Qed.

End Sound.
