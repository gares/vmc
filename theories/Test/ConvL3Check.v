(** * An executable checker for the L3 conversion model ([conv3])

    [Refine/ConvL3.v] defines [conv3], Rocq's [Vconv.conv_val] on memory
    words, as an inductive relation. This file gives an executable
    checker that mirrors it case by case, for the word-level differential
    test of tools/difftest/conv3/ (the checker is extracted and run inside
    Rocq on the words of real VM values), and proves it sound:
    [conv3_check_sound] says that [VConv] implies a [conv3] derivation.

    ** Parameters

    The checker is generic in what the test cannot give as Rocq data:
    - the heap [H], read through [look] (in the test: the live OCaml heap
      of the running Rocq; in the soundness theorem: a [gmap] heap and
      [lookup]);
    - the code [code] of each side, the reading of a code index ([operand
      (sd_prog S)] in the theorem; in the test: the 32-bit word at
      address [4 c] of the running Rocq's unthreaded bytecode);
    - the payload decoders, at arbitrary types of inductive types [I] and
      sorts [Srt] with boolean tests ([dec_ind], [ind_eqb], [dec_sort],
      [sort_convb]; in the test: Rocq's own [inductive], [Sorts.t], the
      kernel's equality and universe check);
    - the primitives of the re-entries into the bytecode interpreter
      ([sideops]): the fresh variables [val_of_rel k .. k + m - 1], the
      allocation of a block, and one run of the interpreter from the
      state [conv3] builds ([apply_st], [type_st], [apply_switch3]'s
      frames). In the test these are [Vmvalues.val_of_rel], [Obj.new_block]
      and vm.ml's stack set-up plus [interprete]; in the soundness
      theorem they are assumed to produce what [fresh_ok] and [run3]
      relate ([oracles_ok]).

    So the checker itself does what [conv3] does with words: the readings
    ([whd_val3], [whd_accu3], [closure_arity3], [read_switch],
    [read_annot]), the case analysis, and the construction of each
    re-entry ([apply_fresh3], [apply_whd3], [branch_arg3], the choice of
    [apply_switch3]'s frame by the decoded [tailcall], the branches in the
    order of the decoded [rtbl]); only the runs of the interpreter are
    the oracles'.

    ** Results

    [VConv] (convertible: a [conv3] derivation exists), [VNot] (a point
    where [vconv.ml] raises [NotConvertible]: different integers, tags,
    sizes, atoms, stack shapes or relocation tables), [VStuck why] (no
    rule of [conv3] applies: a word [conv3] does not read, e.g. a
    fixpoint; an arity [decompose_vfun2] asserts against; an atom payload
    outside the fragment; an oracle failure; out of fuel). As in
    [vconv.ml], the comparisons run left to right and the first one that
    is not [VConv] gives the result. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List ZArith.
From stdpp Require Import base list gmap relations.
From MetaRocq.Common Require Import Kernames Universes.
From VMC.Machine Require Import Opcodes.
From VMC.Repr Require Import Model.
From VMC.Refine Require Import ConvL3.
Local Open Scope Z_scope.

(** ** Readers *)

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
  && negb (t =? 253) && negb (t =? 255).

(** [whd_accu3]; [n] is fuel (one unit per switch atom). *)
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
                      | _, _ => None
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
            | WCode c :: _ =>
                if is_opc code c ACCUMULATE then
                  match whd_accu_c n h w [] with
                  | Some (a, stk) => Some (W3accu w a stk)
                  | None => None
                  end
                else
                  match kind_of_closure_c code c with
                  | VCfun => Some (W3fun w)
                  | _ => None
                  end
            | _ => None
            end
          else if plain_tagb t then Some (W3block t fs)
          else None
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

End Readers.

(** ** The checker *)

Inductive stuck :=
| SFuel                (** out of fuel *)
| SRead (w : word)     (** [whd_val3] has no reading of [w] *)
| SArity               (** [closure_arity3] fails or [decompose_vfun2]'s [0 < arity] *)
| SEta                 (** eta against a value that is neither a function nor an accumulator *)
| SDec                 (** an atom payload outside the fragment *)
| SSwitch (z : word)   (** a switch record or annotation [conv3] cannot read *)
| SOracle.             (** a re-entry failed *)

Inductive verdict := VConv | VNot | VStuck (why : stuck).

(** Sequencing: the second comparison runs only if the first succeeds. *)
Definition vseq (v : verdict) (e : unit → verdict) : verdict :=
  match v with VConv => e tt | r => r end.

(** The primitives of one side the checker builds [conv3]'s re-entries
    from. Each is one step of vm.ml on inputs the checker computes from
    words: the code, the fresh variables, a new block, and one run of the
    interpreter from the state [conv3] builds. *)
Record sideops {H : Type} := mk_sideops {
  so_code : Z → option Z;
  (** [val_of_rel k .. val_of_rel (k + m - 1)] *)
  so_fresh : H → nat → nat → option (H * list word);
  (** a new block of tag [t] and fields [ws] *)
  so_alloc : H → Z → list word → option (H * word);
  (** [apply_varray]: the closure [vf], of code [c], applied to [args] *)
  so_apply : H → Z → word → list word → option (H * word);
  (** [type_of_switch] of a switch record *)
  so_type : H → vswitch3 → option (H * word);
  (** [apply_switch], tail ([true]) or not, on an argument *)
  so_branch : H → vswitch3 → bool → word → option (H * word)
}.
Arguments sideops : clear implicits.

Section Check.
Context {H I Srt : Type} (look : H → blk → option block).
Context (dec_rel : H → word → option nat) (dec_ind : word → option I) (ind_eqb : I → I → bool)
  (dec_sort : word → option Srt) (sort_convb : Srt → Srt → bool).
Context (O1 O2 : sideops H).

Definition rt_eqb (rt1 rt2 : list (Z * Z)) : bool := bool_decide (rt1 = rt2).

(** [apply_fresh3]: [vf] applied to the fresh variables [k .. k + m - 1]. *)
Definition apply_fresh_c (O : sideops H) (h : H) (vf : word) (k m : nat) : option (H * word) :=
  match so_fresh O h k m with
  | Some (h0, ws) =>
      match code_of_c look h0 vf with
      | Some c => so_apply O h0 c vf ws
      | None => None
      end
  | None => None
  end.

(** [apply_whd3]. *)
Definition apply_whd_c (O : sideops H) (h : H) (k : nat) (d : whd3) : option (H * word) :=
  match d with
  | W3fun f => apply_fresh_c O h f k 1
  | W3accu w _ _ => apply_fresh_c O h w k 1
  | _ => None
  end.

(** [branch_arg3]. *)
Definition branch_arg_c (O : sideops H) (h : H) (k : nat) (tag ar : Z) : option (H * word) :=
  if ar =? 0 then Some (h, WInt tag)
  else if 0 <? ar then
    match so_fresh O h k (Z.to_nat ar) with
    | Some (h0, ws) =>
        if tag <? 245 then so_alloc O h0 tag ws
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

Fixpoint cv (n k : nat) (h1 : H) (w1 : word) (h2 : H) (w2 : word) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match whd_val_c look (so_code O1) n h1 w1, whd_val_c look (so_code O2) n h2 w2 with
      | Some d1, Some d2 => cwhd n k h1 d1 h2 d2
      | None, _ => VStuck (SRead w1)
      | _, None => VStuck (SRead w2)
      end
  end

with cwhd (n k : nat) (h1 : H) (d1 : whd3) (h2 : H) (d2 : whd3) {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match d1, d2 with
      | W3prod a1 c1, W3prod a2 c2 => vseq (cv n k h1 a1 h2 a2) (λ _, cfun n k h1 c1 h2 c2)
      | W3fun f1, W3fun f2 => cfun n k h1 f1 h2 f2
      | W3const i1, W3const i2 => if i1 =? i2 then VConv else VNot
      | W3block t1 fs1, W3block t2 fs2 =>
          if (t1 =? t2) && (length fs1 =? length fs2)%nat then cargs n k h1 fs1 h2 fs2 else VNot
      | W3accu _ a1 s1, W3accu _ a2 s2 => catom n k h1 a1 s1 h2 a2 s2
      | _, _ =>
          if is_fun3 d1 || is_fun3 d2 then
            match d1, d2 with
            | (W3fun _ | W3accu _ _ _), (W3fun _ | W3accu _ _ _) =>
                match apply_whd_c O1 h1 k d1, apply_whd_c O2 h2 k d2 with
                | Some (h1', r1), Some (h2', r2) => cv n (S k) h1' r1 h2' r2
                | _, _ => VStuck SOracle
                end
            | _, _ => VStuck SEta
            end
          else VNot
      end
  end

with cfun (n k : nat) (h1 : H) (f1 : word) (h2 : H) (f2 : word) {struct n} : verdict :=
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
                | Some (h1', r1), Some (h2', r2) => cv n (k + m) h1' r1 h2' r2
                | _, _ => VStuck SOracle
                end
              else VStuck SArity
          | _, _ => VStuck SArity
          end
      | Some (W3fun _), _ => VStuck (SRead f2)
      | _, _ => VStuck (SRead f1)
      end
  end

with catom (n k : nat) (h1 : H) (a1 : atom3) (s1 : list zip3) (h2 : H) (a2 : atom3) (s2 : list zip3)
    {struct n} : verdict :=
  match n with
  | O => VStuck SFuel
  | S n =>
      match a1, a2 with
      | A3ind p1, A3ind p2 =>
          match dec_ind p1, dec_ind p2 with
          | Some i1, Some i2 =>
              if ind_eqb i1 i2 && compare_stack3 s1 s2 then cstack n k h1 s1 h2 s2 else VNot
          | _, _ => VStuck SDec
          end
      | A3id p1, A3id p2 =>
          match dec_rel h1 p1, dec_rel h2 p2 with
          | Some r1, Some r2 =>
              if (r1 =? r2)%nat && compare_stack3 s1 s2 then cstack n k h1 s1 h2 s2 else VNot
          | _, _ => VStuck SDec
          end
      | A3sort p1, A3sort p2 =>
          match dec_sort p1, dec_sort p2 with
          | Some so1, Some so2 => if sort_convb so1 so2 then VConv else VNot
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
                        vseq (cv n k h1' vt1 h2' vt2) (λ _,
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
              vseq (cv n (k + Z.to_nat ar) h1' r1 h2' r2) (λ _, cbranches n k h1 sw1 tc1 h2 sw2 tc2 rt)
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
      | w1 :: ws1, w2 :: ws2 => vseq (cv n k h1 w1 h2 w2) (λ _, cargs n k h1 ws1 h2 ws2)
      | _, _ => VNot
      end
  end.

End Check.

(** ** Soundness

    On a [gmap] heap, with oracles that compute what [conv3]'s re-entry
    relations relate, [VConv] implies a [conv3] derivation. *)

Section Sound.
Context (sort_conv : sort → sort → Prop) (D : odec) (S1 S2 : side).
Context (ind_eqb : inductive → inductive → bool) (sort_convb : sort → sort → bool).
Hypothesis ind_eqb_sound : ∀ i1 i2, ind_eqb i1 i2 = true → i1 = i2.
Hypothesis sort_convb_sound : ∀ s1 s2, sort_convb s1 s2 = true → sort_conv s1 s2.

Definition lookup_heap (h : heap) (b : blk) : option block := h !! b.

(** The primitives of side [S] compute what [conv3]'s re-entry relations
    relate: the code is [sd_prog]; fresh variables extend the heap with
    [rel_accu] blocks; [so_alloc] allocates a fresh block; [so_apply],
    [so_type], [so_branch] are [run3] from [apply_st], [type_st] and
    [apply_switch3]'s states. *)
Record oracles_ok (S : side) (O : sideops heap) : Prop := {
  ok_code : so_code O = operand (sd_prog S);
  ok_fresh : ∀ h k m h0 ws,
    so_fresh O h k m = Some (h0, ws) → h ⊆ h0 ∧ fresh_ok D S h0 k ws ∧ length ws = m;
  ok_alloc : ∀ h t ws h' w,
    so_alloc O h t ws = Some (h', w) → ∃ b, w = WPtr b ∧ h !! b = None ∧ h' = <[b := Block t ws]> h;
  ok_apply : ∀ h c vf args h' r,
    so_apply O h c vf args = Some (h', r) → run3 S (apply_st S c vf args h) h' r;
  ok_type : ∀ h sw h' r, so_type O h sw = Some (h', r) → type_of_switch3 S h sw h' r;
  ok_branch : ∀ h sw tc a h' r, so_branch O h sw tc a = Some (h', r) → apply_switch3 S h sw tc a h' r
}.

Context (O1 O2 : sideops heap).
Hypothesis O1_ok : oracles_ok S1 O1.
Hypothesis O2_ok : oracles_ok S2 O2.

(** *** The readers *)

Lemma plain_tagb_sound t : plain_tagb t = true → plain_tag t.
Proof.
  move=> H; rw /plain_tag; repeat split; move=> E; rw E in H; by vm_compute in H.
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
  { case: fa Hba => [|p [|??]] Hba //=. case Hp: (push_args args stk) => //=. move=> [<- <-]. exact: wa_sort. }
  case: (Z.eqb_spec ta 5) Hba => [->|N5] Hba //.
  case: fa Hba => [|a' [|z [|??]]] Hba //= H. apply: wa_switch; [exact: Hb|exact: Hba|exact: IH].
Qed.

Lemma whd_val_c_sound S (O : sideops heap) n h w d :
  so_code O = operand (sd_prog S) →
  whd_val_c lookup_heap (so_code O) n h w = Some d → whd_val3 S h w d.
Proof.
  move=> Hc. rw Hc. case: w => [i|b|t|c|c|b k] //=.
  - move=> [<-]. by constructor.
  - rw /lookup_heap. case Hb: (h !! b) => [[t fs]|] //.
    case: (Z.eqb_spec t 0) => [Et|Nt].
    + subst t. case: fs Hb => [|d0 [|c0 [|??]]] Hb //= [<-]. by constructor.
    + case: (Z.eqb_spec t Closure_tag) => [Et|Nc].
      * subst t. case: fs Hb => [|w0 fs] Hb //; case: w0 Hb => // c Hb.
        case Ha: (is_opc _ c ACCUMULATE).
        -- case Hw: (whd_accu_c _ _ _ _ _) => [[a stk]|] //=; move=> [<-].
           apply: wv_accu; [exact: Hb|exact: Ha|exact: whd_accu_c_sound Hw].
        -- case Hk: (kind_of_closure_c _ c) => //=; move=> [<-].
           apply: wv_fun; [exact: Hb|exact: Ha|exact: Hk].
      * case Hp: (plain_tagb t) => //=; move=> [<-]. apply: wv_block; [exact: Hb|exact: plain_tagb_sound].
  - case Hp: (plain_tagb t) => //=; move=> [<-]. constructor. exact: plain_tagb_sound.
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

Lemma vseq_conv v e : vseq v e = VConv → v = VConv ∧ e tt = VConv.
Proof. by case: v. Qed.

(** *** The re-entries *)

Lemma apply_fresh_c_sound S (O : sideops heap) h vf k m h' r :
  oracles_ok S O → (0 < m)%nat →
  apply_fresh_c lookup_heap O h vf k m = Some (h', r) → apply_fresh3 D S h vf k m h' r.
Proof.
  move=> HO Hm. rw /apply_fresh_c.
  case Hf: (so_fresh O h k m) => [[h0 ws]|] //.
  case Hc: (code_of_c _ h0 vf) => [c|] // Ha.
  have [Hsub [Hfr Hl]] := ok_fresh _ _ HO _ _ _ _ _ Hf.
  apply: af; [exact: Hsub|exact: Hfr|exact: Hl|exact: Hm|exact: Hc
             |exact: (ok_apply _ _ HO _ _ _ _ _ _ Ha)].
Qed.

Lemma apply_whd_c_sound S (O : sideops heap) h k d h' r :
  oracles_ok S O → apply_whd_c lookup_heap O h k d = Some (h', r) → apply_whd3 D S h k d h' r.
Proof.
  move=> HO. case: d => [??|f|?|??|w a stk] //= Ha.
  - apply: aw_fun. exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ HO (Nat.lt_0_1) Ha).
  - apply: aw_accu. exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ HO (Nat.lt_0_1) Ha).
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


Theorem conv3_check_sound n :
  (∀ k h1 w1 h2 w2,
     cv lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n k h1 w1 h2 w2
       = VConv →
     conv3 sort_conv D S1 S2 k h1 w1 h2 w2) ∧
  (∀ k h1 d1 h2 d2,
     cwhd lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n k h1 d1 h2 d2
       = VConv →
     conv_whd3 sort_conv D S1 S2 k h1 d1 h2 d2) ∧
  (∀ k h1 f1 h2 f2,
     cfun lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n k h1 f1 h2 f2
       = VConv →
     conv_fun3 sort_conv D S1 S2 k h1 f1 h2 f2) ∧
  (∀ k h1 a1 s1 h2 a2 s2,
     catom lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n
       k h1 a1 s1 h2 a2 s2 = VConv →
     conv_atom3 sort_conv D S1 S2 k h1 a1 s1 h2 a2 s2) ∧
  (∀ k h1 s1 h2 s2,
     cstack lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n
       k h1 s1 h2 s2 = VConv →
     conv_stack3 sort_conv D S1 S2 k h1 s1 h2 s2) ∧
  (∀ k h1 sw1 tc1 h2 sw2 tc2 rt,
     cbranches lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n
       k h1 sw1 tc1 h2 sw2 tc2 rt = VConv →
     conv_branches3 sort_conv D S1 S2 k h1 sw1 tc1 h2 sw2 tc2 rt) ∧
  (∀ k h1 ws1 h2 ws2,
     cargs lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n
       k h1 ws1 h2 ws2 = VConv →
     conv_args3 sort_conv D S1 S2 k h1 ws1 h2 ws2).
Proof.
  have Hc1 := ok_code _ _ O1_ok. have Hc2 := ok_code _ _ O2_ok.
  elim: n => [|n [IHv [IHw [IHf [IHa [IHs [IHb IHg]]]]]]].
  { by repeat split; move=> *. }
  repeat split.
  - (* cv *)
    move=> k h1 w1 h2 w2 /=.
    case E1: (whd_val_c _ _ n h1 w1) => [d1|] //=.
    case E2: (whd_val_c _ _ n h2 w2) => [d2|] //= /IHw H.
    apply: c3_whd; [exact: whd_val_c_sound Hc1 E1|exact: whd_val_c_sound Hc2 E2|exact: H].
  - (* cwhd *)
    move=> k h1 d1 h2 d2 /=.
    case: d1 => [a1 c1|f1|i1|t1 fs1|w1 a1 s1]; case: d2 => [a2 c2|f2|i2|t2 fs2|w2 a2 s2] //=.
    + move=> /vseq_conv /= [/IHv Ha /IHf Hc]. exact: cw3_prod.
    + move=> /IHf H. exact: cw3_fun.
    + case E1: (apply_fresh_c _ O1 h1 f1 k 1) => [[h1' r1]|] //=.
      case E2: (apply_fresh_c _ O2 h2 w2 k 1) => [[h2' r2]|] //= /IHv H.
      apply: cw3_eta; [done|apply: aw_fun; exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ O1_ok Nat.lt_0_1 E1)
                      |apply: aw_accu; exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ O2_ok Nat.lt_0_1 E2)
                      |exact: H].
    + case: (Z.eqb_spec i1 i2) => // <- _. exact: cw3_const.
    + case: ifP => // /andP [/Z.eqb_spec <- _] /IHg H. exact: cw3_block.
    + case E1: (apply_fresh_c _ O1 h1 w1 k 1) => [[h1' r1]|] //=.
      case E2: (apply_fresh_c _ O2 h2 f2 k 1) => [[h2' r2]|] //= /IHv H.
      apply: cw3_eta; [done|apply: aw_accu; exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ O1_ok Nat.lt_0_1 E1)
                      |apply: aw_fun; exact: (apply_fresh_c_sound _ _ _ _ _ _ _ _ O2_ok Nat.lt_0_1 E2)
                      |exact: H].
    + move=> /IHa H. exact: cw3_accu.
  - (* cfun *)
    move=> k h1 f1 h2 f2 /=.
    case E1: (whd_val_c _ _ n h1 f1) => [[?|g1|?|??|???]|] //=.
    case E2: (whd_val_c _ _ n h2 f2) => [[?|g2|?|??|???]|] //=.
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
    move=> k h1 a1 s1 h2 a2 s2 /=.
    case: a1 => p1; case: a2 => p2 //=.
    + case D1: (dec_rel D h1 p1) => [r1|] //=; case D2: (dec_rel D h2 p2) => [r2|] //=.
      case: ifP => // /andP [/Nat.eqb_spec Er Hcs] /IHs H. subst r2.
      exact: ca3_rel D1 D2 Hcs H.
    + case D1: (dec_ind D p1) => [i1|] //=; case D2: (dec_ind D p2) => [i2|] //=.
      case: ifP => // /andP [/ind_eqb_sound Ei Hcs] /IHs H. subst i2.
      exact: ca3_ind D1 D2 Hcs H.
    + case D1: (dec_sort D p1) => [so1|] //=; case D2: (dec_sort D p2) => [so2|] //=.
      case: ifP => // /sort_convb_sound Hs _.
      exact: ca3_sort D1 D2 Hs.
  - (* cstack *)
    move=> k h1 s1 h2 s2 /=.
    case: s1 => [|[a1|z1] s1]; case: s2 => [|[a2|z2] s2] //=.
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
Qed.

(** The entry point: the comparison of two words. *)
Corollary cv_sound n k h1 w1 h2 w2 :
  cv lookup_heap (dec_rel D) (dec_ind D) ind_eqb (dec_sort D) sort_convb O1 O2 n k h1 w1 h2 w2
    = VConv →
  conv3 sort_conv D S1 S2 k h1 w1 h2 w2.
Proof. exact: (conv3_check_sound n).1. Qed.

End Sound.
