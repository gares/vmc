(** * Reading the words of the L3 conversion test as L1 values

    The definitions shared by the refinement of Refine/ConvL3.v (the L3
    model of [vconv.ml]) into Main/ConvM.v's [conv_val_m]:

    - [rside]: one side of the comparison as the refinement sees it: the
      program [compile_program ge rs_lam] the words come from, the atom-key
      map [rs_ak] (of [vrel]), the L3 representation parameters
      [rs_acc], [rs_fw] (of [Repr.repr_val]), [rocq_global_data] at
      [rs_gdp], and the code fragments of vm.ml ([rs_stop],
      [rs_popstop]); [rs_side] is the L3 [side] it runs.
    - [rreads R sl X h w v]: the word [w] in the heap [h] represents an
      L2 value related to the L1 value [v] ([Main.reads] on a heap), in
      the snapshot [X] of [h] (World.v: the world, store and location map
      of the cofixpoint cells; [rsnap R sl X h] says that [X] fits [h]),
      with the function slots [sl] ([Sim.vr_slot]: the functions of the
      copies of blocks of fixpoints that [Vm.reduce_fix] makes, levels
      that grow along the comparison of their bodies; [noslot] at the
      top). A re-entry starts from a snapshot of its initial heap and
      gives its result in a new snapshot of its final heap, whose world
      extends the first one ([rpost]): the run may allocate cells and
      memoise forced cofixpoints in place.
    - [side_ok]: the hypotheses on a side: the code facts of the
      refinement ([prog_acc], [prog_int32]), vm.ml's code fragments
      ([stop_at], [popstop_at], as in Main/Reentry.v; they are in the code
      image, at [Emit.stop_pos] and [Emit.popstop_pos], Main/Popstop.v),
      the OCaml payloads
      of atoms read as the L1 atoms the foreign words stand for
      ([so_rel_key], [so_rel_fw], [so_ind], [so_sort]; the payload of a
      constant's atom, OCaml's [ConstKey kn], never decodes as a
      [RelKey], [so_const_norel], and decodes as [kn], [so_const]; a
      payload that decodes as a constant [kn] is the payload of the key
      of [kn], [so_const_key], and OCaml's [RelKey n] of the atom table
      does not decode as a constant, [so_const_blk]: a payload is one
      [id_key], vmvalues.ml:248-252, whose tag tells [ConstKey] (0) from
      [RelKey] (2)), the decoder reads
      OCaml's [RelKey n] (a block of tag 2 holding the immediate [n],
      vmvalues.ml:96-99: the payloads of the atom table that MAKEACCU
      reads) as [n] ([so_rel_blk]), a level of a universe instance
      ([Emit.level_val]) as that level ([so_level]), and no foreign word is a code
      pointer ([so_fw_code]: OCaml values never are; it bounds the number
      of functions of a block of fixpoints by the code pointers among its
      fields), and the linking of the global constants: the loaded
      global data of each constant the program names is related to its
      L1 value under the table [G] ([so_const_slots], [const_slots]),
      and the global data of the constants of [ge] have no OCaml data in
      field 1 ([so_const_gd], [Slice.const_gd_ok]). The two sides
      may have different environments [ge]. (The reloc table
      of every switch annotation is the one of its inductive type in
      [ge]: [Sim.switch_code] records it, [ConvL3Reentry.arel_switch_annot].)
    - [conv_ready Σ k v]: the L1 value [v] is a value of the fragment the
      L3 model reads (no fixpoint; every stuck match is stuck on an
      accumulator; a universe instance only as argument 0 of the
      accumulator of a sort or of a constant, [accu_vargs]), and every
      re-entry [vconv.ml] may make on it, and on the results, recursively,
      terminates in L1 with an [_ok] run (an evaluation respecting block
      arities, which the machine can carry out): the application of a
      closure to [m] fresh variables ([m] at most its arity), of an
      accumulator to one, the return type of a stuck match, and the
      branches of a stuck match on each constructor applied to fresh
      variables. It is the counterpart, for the re-entries of the
      comparison, of the hypothesis [Hterm] (L1 termination) of the main
      theorem; it is coinductive since the re-entries of the results are
      re-entries again.
    - [whd_reads], [atom_reads], [zip_reads] (with the fixpoints [W3fix],
      [Z3fix] and the levels [A3rel] of MAKEACCU closures; a variable atom
      reads as a foreign key or as the structural [RelKey n] of the atom
      table; a sort applied to an instance word, [A3sort_inst], as the
      instantiated sort): the head normal forms of
      Refine/ConvL3.v read as the L1 values, atoms and zippers of
      Lambda/Conv.v. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine PrimInt.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Repr Require Import ModelInst.
From VMC.Main Require Import Slice VrelMono Reentry ReentrySwitch.
From VMC.Lambda Require Import Syntax Eval Conv Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.
Coercion Machine.cwords : Machine.code >-> list.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

Section Aux.
(* without stdpp's coercion [Is_true]: ssreflect's [is_true] is the one in use *)
Import -(coercions) stdpp.base stdpp.list.

End Aux.

(** The fields [whd_val] reads in the block of a constructor of tag [tag]
    with the fields [vs]: [vs], preceded for a nested block (a tag from 245
    on, [Emit.block_val]) by the integer [tag - 245] of its field 0. The
    tag it reads is [Nat.min tag 245]. *)
Definition nest_fields (tag : nat) (vs : list value) : list value :=
  if tag <? last_non_constant_constructor_tag then vs
  else Vint (tag_int (tag - last_non_constant_constructor_tag)) :: vs.

(** ** The reloc table of a match and its branches *)

(** The branches [brs] of a match are those of the reloc table [rt] of
    its inductive type: genlambda builds one branch per constructor, at
    its tag, with the arity of the constructor for a constructor with
    arguments (genlambda.ml:718-735; [Translate.branches_const],
    [Translate.branches_block]). *)
Definition rtbl_brs (rt : reloc_table) (brs : lam_branches) : Prop :=
  forall tag ar, In (tag, ar) rt ->
    if ar =? 0 then tag < #|constant_branches brs|
    else 0 < tag /\ exists ids b,
      nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) /\ #|ids| = ar.

(** The tags and arities of a reloc table fit the VM's 63-bit immediates,
    in which the annotation of a match holds them ([value_of_reloc_table]):
    they then read back as themselves ([rtbl_imm_z]). *)
Definition rtbl_fits (rt : reloc_table) : Prop :=
  Forall (fun p => (Z.of_nat p.1 < 2 ^ 62 /\ Z.of_nat p.2 < 2 ^ 62)%Z) rt.

(** The compiler's checks on the code of a match ([SimCompile.wf_lam]:
    the numbers of entries of SWITCH, the operands of PUSHFIELDS) bound
    the reloc table of its inductive type. *)
Lemma rtbl_fits_brs rt brs :
  rtbl_brs rt brs ->
  (Z.of_nat #|constant_branches brs| < 2 ^ 24)%Z ->
  (Z.of_nat (S #|nonconstant_branches brs| - last_non_constant_constructor_tag) < 2 ^ 24)%Z ->
  (forall ids b, In (ids, b) (nonconstant_branches brs) -> (Z.of_nat (S #|ids|) < 2 ^ 31)%Z) ->
  rtbl_fits rt.
Proof.
move=> Hrb Hnc Hnb Har; apply/Forall_forall => -[tag ar] /Hrb /=.
rw /last_non_constant_constructor_tag in Hnb.
case: Nat.eqb_spec => [->|_]; first lia.
move=> [Ht [ids [b [Hb <-]]]].
have := Har _ _ (nth_error_In _ _ Hb).
have := nth_error_Some_length Hb; lia.
Qed.

Lemma rtbl_fits_tag rt tag ar : rtbl_fits rt -> In (tag, ar) rt -> (Z.of_nat tag < 2 ^ 62)%Z.
Proof. by move=> /Forall_forall H /H []. Qed.

(** ** L1 readiness of a value for the comparison *)

Section Ready.
Context {cf : checker_flags} (Σ : global_env_ext).
Context {UB : univs_bounded Σ}.
Local Abbreviation apply_ok := (apply_ok (ccode Σ)).
Local Abbreviation eval_ok := (eval_ok (ccode Σ)).
Local Abbreviation run_switch_ok := (run_switch_ok (ccode Σ)).

(** The arguments of an accumulator that the comparison reads as values:
    all of them, except the universe instance that is argument 0 of a
    sort, of a polymorphic constant or of a polymorphic inductive type
    ([whd_accu]'s sort case, [conv_arguments ~from:1]). *)
Definition accu_vargs (a : atom) (args : list value) : list value :=
  match a, args with
  | Asort _, Vuinst _ :: args' | Aconst _, Vuinst _ :: args' | Aind _, Vuinst _ :: args' => args'
  | _, _ => args
  end.

CoInductive conv_ready : nat -> value -> Prop :=
| cr_int k n : conv_ready k (Vint n)
| cr_block k tag vs :
    (forall v, In v vs -> conv_ready k v) -> conv_ready k (Vblock tag vs)
| cr_clos k ρ n b :
    (forall m, 0 < m -> m <= n -> exists w, apply_ok (Vclos ρ n b) (fresh k m) w) ->
    (forall m w, 0 < m -> m <= n -> apply_ok (Vclos ρ n b) (fresh k m) w ->
       conv_ready (k + m) w) ->
    conv_ready k (Vclos ρ n b)
| cr_accu k a args :
    atom_ready k a -> (forall v, In v (accu_vargs a args) -> conv_ready k v) ->
    (forall w, apply_ok (Vaccu a args) [fresh_var k] w -> conv_ready (S k) w) ->
    conv_ready k (Vaccu a args)
| cr_arr k es d :
    (forall v, In v es -> conv_ready k v) -> conv_ready k d -> conv_ready k (Varr es d)

with atom_ready : nat -> atom -> Prop :=
| ar_rel k n : atom_ready k (Arel n)
| ar_sort k s : atom_ready k (Asort s)
| ar_ind k ind : atom_ready k (Aind ind)
(** a constant without compiled body: nothing is re-entered *)
| ar_const k kn : atom_ready k (Aconst kn)
| ar_switch k a args ci ρ pt brs :
    conv_ready k (Vaccu a args) ->
    (exists vt, eval_ok ρ pt vt) ->
    (forall vt, eval_ok ρ pt vt -> conv_ready k vt) ->
    (forall tag ar, In (tag, ar) (Conv.rtbl Σ ci) ->
       exists w, run_switch_ok ρ brs (branch_arg k tag ar) w) ->
    (forall tag ar w, In (tag, ar) (Conv.rtbl Σ ci) ->
       run_switch_ok ρ brs (branch_arg k tag ar) w -> conv_ready (k + ar) w) ->
    rtbl_brs (Conv.rtbl Σ ci) brs ->
    atom_ready k (Aswitch (Vaccu a args) ci ρ pt brs)
(** a projection stuck on a ready accumulator: [Zproj] holds an index
    only, nothing is re-entered *)
| ar_proj k a args n :
    conv_ready k (Vaccu a args) -> atom_ready k (Aproj n (Vaccu a args)).

(** The clauses of [ar_switch] on a zipper. *)
Definition switch_ready (k : nat) (ci : case_info) (ρ : env) (pt : lambda) (brs : lam_branches)
    : Prop :=
  (exists vt, eval_ok ρ pt vt) /\
  (forall vt, eval_ok ρ pt vt -> conv_ready k vt) /\
  (forall tag ar, In (tag, ar) (Conv.rtbl Σ ci) ->
     exists w, run_switch_ok ρ brs (branch_arg k tag ar) w) /\
  (forall tag ar w, In (tag, ar) (Conv.rtbl Σ ci) ->
     run_switch_ok ρ brs (branch_arg k tag ar) w -> conv_ready (k + ar) w) /\
  rtbl_brs (Conv.rtbl Σ ci) brs.

Definition zip_ready (k : nat) (z : zipper) : Prop :=
  match z with
  | Zapp vs => forall v, In v vs -> conv_ready k v
  | Zswitch ci ρ pt brs => switch_ready k ci ρ pt brs
  | Zfix _ _ _ _ => False
  | Zproj _ => True
  end.

(** The stack [whd_accu] returns with the head atom [a]: ready, except
    the instance of a polymorphic constant or inductive type, argument 0
    of its first zipper. *)
Definition stack_ready (k : nat) (a : atom) (stk : list zipper) : Prop :=
  match a, stk with
  | (Aconst _ | Aind _), Zapp (Vuinst _ :: vs) :: stk' => Forall (zip_ready k) (Zapp vs :: stk')
  | _, _ => Forall (zip_ready k) stk
  end.

End Ready.

(** ** A side of the comparison *)

Record rside := mk_rside {
  rs_lam : lambda;
  rs_ak : nat -> nat;
  rs_acc : Z;
  rs_fw : nat -> Model.word;
  rs_gdp : Model.iroots;
  rs_stop : Z;
  rs_popstop : nat -> option Z }.

Section Side.
Variables (ge : glob_env) (D : odec).
(** The table of compiled constant bodies ([ccode Σ] in the main theorems). *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.

Definition rs_P (R : rside) : program := compile_program ge (rs_lam R).
Definition rs_prog (R : rside) : Machine.code := pg_code (rs_P R).

Definition rs_side (R : rside) : side :=
  mk_side (Machine.cwords (rs_prog R)) (Machine.clit (rs_prog R)) (rs_acc R) (rs_gdp R) (rs_stop R) (rs_popstop R) (makeaccu_pos (rs_P R)).

(** The L1–L2 relation of the side in the world [W], with the function
    slots [sl] of the copies of blocks of fixpoints that the comparison
    has made ([Sim.vr_slot], [Sim.vr_fix_body]; [noslot] at the top). *)
Definition rs_vrel (R : rside) (sl : nat -> Prop) (W : world) : value -> Values.value -> Prop :=
  vrelW ge (rs_prog R) (pg_globals (rs_P R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl W.
Definition rs_arel (R : rside) (sl : nat -> Prop) (W : world) : atom -> Values.value -> Prop :=
  arelW ge (rs_prog R) (pg_globals (rs_P R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl W.

(** The L2–L3 relation in the heap [h], for the location map of the
    snapshot [X] of [h] (World.v: the cofixpoint cells). *)
Definition rrepr (R : rside) (X : snap) (h : heap) : Values.value -> Model.word -> Prop :=
  Repr.repr_val (rs_acc R) (rs_fw R) (sn_m X) h.

(** [w] in [h] reads as the L1 value [v], in the snapshot [X] of [h]. *)
Definition rreads (R : rside) (sl : nat -> Prop) (X : snap) (h : heap) (w : Model.word) (v : value)
    : Prop :=
  exists x, rrepr R X h x w /\ rs_vrel R sl (sn_W X) v x.

(** [w] reads as the L1 value or universe instance [v]: an argument of an
    accumulator ([Sim.vrelU]). *)
Definition rreadsU (R : rside) (sl : nat -> Prop) (X : snap) (h : heap) (w : Model.word) (v : value)
    : Prop :=
  exists x, rrepr R X h x w /\ (rs_vrel R sl (sn_W X) v x \/ uinst_rel ge v x).

Lemma rreads_U (R : rside) sl X h w v : rreads R sl X h w v -> rreadsU R sl X h w v.
Proof. by move=> [x [Hr Hv]]; exists x; split => //; left. Qed.

Lemma Forall2_rreads_U (R : rside) sl X h ws vs :
  Forall2 (rreads R sl X h) ws vs -> Forall2 (rreadsU R sl X h) ws vs.
Proof. by apply: List.Forall2_impl => w v; exact: rreads_U. Qed.

Lemma rreadsU_rreads (R : rside) sl X h w v :
  rreadsU R sl X h w v -> (forall u, v <> Vuinst u) -> rreads R sl X h w v.
Proof. by move=> [x [Hr [Hv|[u [Ev _]]]]] N; [exists x|case: (N u)]. Qed.

Lemma rreads_not_uinst (R : rside) sl X h w v : rreads R sl X h w v -> forall u, v <> Vuinst u.
Proof. by move=> [x [_ Hv]]; exact: vrelW_not_uinst Hv. Qed.

(** [h] loads the global data of the program at [rs_gdp]. *)
Definition rgd (R : rside) (X : snap) (h : heap) : Prop :=
  repr_gd (rs_acc R) (rs_fw R) (pg_globals (rs_P R)) (rs_gdp R) (sn_m X) h.

(** [X] is a snapshot of [h] ([Slice.snap_inv]): the store of [X] holds
    in its world, its cells are in [h], the constants are linked in its
    world, and [h] loads the global data. *)
Definition rsnap (R : rside) (sl : nat -> Prop) (X : snap) (h : heap) : Prop :=
  snap_inv ge (rs_ak R) (rs_acc R) (rs_fw R) G (rs_lam R) (rs_gdp R) sl X h.

Lemma rsnap_gd (R : rside) sl X h : rsnap R sl X h -> rgd R X h.
Proof. exact: si_gd. Qed.

(** No value related to an L1 value is an empty array of tag 0. *)
Lemma rrepr_not_warray_nil (R : rside) sl X h v x q :
  rsnap R sl X h -> rs_vrel R sl (sn_W X) v x -> rrepr R X h x q -> warray h q = Some [] -> False.
Proof.
move=> /si_cells [_ Hc] Hv Hr; rw /rrepr in Hr.
have Hnf := vrel_not_foreign _ _ _ _ _ _ _ _ _ Hv.
case: Hr Hv Hnf => //=.
- move=> t Hv _; case: (Z.eq_dec t 0) => [Et|Ne]; last by rw decidable.bool_decide_false.
  subst t => _; apply: vrelW_not_atom0; exact: Hv.
- move=> t fs b ws -> _ Hf _ Hv _; case: (Z.eq_dec t 0) => [Et|Ne]; last by rw decidable.bool_decide_false.
  rw decidable.bool_decide_true //. move=> -[Ews]; subst t ws.
  inversion Hf; subst; apply: vrelW_not_atom0; exact: Hv.
- by move=> cp info env b c ws Hb _ _ _ _ _; rw Hb decidable.bool_decide_false.
- by move=> cp b c Hb _ _ _ _; rw Hb decidable.bool_decide_false.
- move=> cps env i b cs ws Hb _ _ _ _ _ _ _; rw /Model.ptr_word.
  case: (Z.eq_dec (3 * Z.of_nat i) 0) => [E|E].
  + by rw decidable.bool_decide_true //= Hb decidable.bool_decide_false.
  + by rw decidable.bool_decide_false.
- by move=> cps b cs Hb _ _ _ _; rw Hb decidable.bool_decide_false.
- move=> l b /Hc [c [wa [ws [_ [Hb _]]]]] _ _; by rw Hb decidable.bool_decide_false.
- by move=> es d b ws wd Hb _ _ _ _ _; rw Hb decidable.bool_decide_false.
- by move=> op b Hb _ _ _; rw Hb decidable.bool_decide_false.
Qed.

(** A word that reads as [v] and has the layout of an instance
    ([inst_words]) is the instance [Sim.inst_val u] of an L1 instance
    [v = Vuinst u]. *)
Lemma rreads_inst (R : rside) sl X h w v q ws :
  rsnap R sl X h -> rreadsU R sl X h w v -> inst_words h w = Some (q, ws) ->
  exists u, v = Vuinst u /\ Forall2 (fun l wl => rrepr R X h (level_val ge l) wl) u ws.
Proof.
move=> Hs [x [Hr Hv]].
case: w Hr => // b Hr; rw /inst_words.
case Hb: (base.lookup b h) => [[t fs]|] //; case: fs Hb => [|q0 [|l0 []]] // Hb.
case: (Z.eq_dec t 0) => [Et|Ne]; last by rw decidable.bool_decide_false.
subst t; rw decidable.bool_decide_true //.
case Hq: (warray h q0) => [[|? ?]|] //; case Hl: (warray h l0) => [ls|] // -[Eq Ews]; subst q0 ls.
have [xs [Ex Hxs]] : exists xs, x = Values.Vblock 0 xs /\ Forall2 (rrepr R X h) xs [q; l0].
{ move: Hs => /si_cells [_ Hc].
  have Hnf : Machine.is_opaque x = false.
    case: Hv => [Hv|[u [_ ->]]]; [exact: vrel_not_foreign Hv|done].
  rw /rrepr in Hr; inversion Hr; subst.
  - by move: H0 H2; rw Hb => -[-> <-]; exists fs.
  - by move: H0; rw Hb.
  - by [].
  - by move: H0; rw Hb.
  - move: H0 H; rw /Model.ptr_word; case: decidable.bool_decide => // + [Eb]; by rw Eb Hb.
  - by move: H0; rw Hb.
  - by case: (Hc _ _ H1) => c [wa [ws1 [_ [+ _]]]]; rw Hb.
  - by match goal with H : base.lookup b h = Some _ |- _ => move: H; rw Hb end.
  - by match goal with H : base.lookup b h = Some _ |- _ => move: H; rw Hb end. }
subst x; inversion Hxs as [|x0 q' xs' ws' Hx0 Hxs']; subst.
inversion Hxs' as [|x1 l1 xs1 ws1 Hx1 Hn]; subst; inversion Hn; subst.
case: Hv => [Hv|[u [-> E]]].
- exfalso; rw /rs_vrel in Hv; inversion Hv as [|t vs ws2 _ Hne Hf E| | | | | | | | | | |]; subst.
  move: H; rw /block_val; case: Nat.ltb => -[Et Ews].
  2: by move: Et; rw /last_non_constant_constructor_tag; lia.
  subst ws2; inversion Hf as [|v0 w0 vs0 ws0 H1]; subst.
  exact: rrepr_not_warray_nil Hs H1 Hx0 Hq.
- exists u; split => //.
  move: E; rw /inst_val /Values.inst_block => -[Ex Ex1].
  rw /rrepr Ex1 in Hx1.
  inversion Hx1 as [|t0 E1 E2|t0 fs b0 ws0 Hb0 _ Hf0 _ E1 E2| | | | | | | | | | ]; subst.
  + case: u H {Hr Hxs Hxs' Hx1} => // _; move: Hl => /= [<-] //.
  + move: Hl => /=; rw Hb0 /= => -[Ews]; subst ws0.
    elim: u ws Hf0 {Hr Hxs Hxs' Hx1 Hb0} => [|l u IH] ws /= Hf; inversion Hf; subst.
    * by [].
    * constructor => //; exact: IH.
Qed.

(** The word of an L1 instance: a block [[| |] | levels] of tag 0. *)
Lemma rreads_uinst_layout (R : rside) sl X h w u :
  rreadsU R sl X h w (Vuinst u) ->
  exists b q l ws, w = Model.WPtr b /\ base.lookup b h = Some (Model.Block 0 [q; l]) /\
    warray h l = Some ws.
Proof.
move=> [x [Hr [Hv|[u' [Eu Ex]]]]]; first by case: (vrelW_not_uinst _ _ _ _ _ _ _ _ _ Hv u).
case: Eu => Eu; subst x u'.
rw /rrepr /inst_val /Values.inst_block in Hr.
inversion Hr as [| |t fs b ws Hb _ Hf _ E1 E2| | | | | | | | | | ]; subst.
inversion Hf as [|x0 q fs0 ws0 Hx0 Hf']; subst.
inversion Hf' as [|x1 l fs1 ws1 Hx1 Hn]; subst; inversion Hn; subst.
exists b, q, l.
inversion Hx1 as [|t0 E1 E2|t0 fs b0 ws0 Hb0 _ Hf0 _ E1 E2| | | | | | | | | | ]; subst.
- by exists []; split => //; split => //.
- by exists ws0; split => //; split => //=; rw Hb0.
Qed.

(** [whd_val] reads a block of tag 0 with two fields as a product. *)
Lemma whd_val3_tag0 S h b q l d :
  base.lookup b h = Some (Model.Block 0 [q; l]) -> whd_val3 S h (Model.WPtr b) d -> d = W3prod q l.
Proof.
move=> Hb Hw; inversion Hw as [|t Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1
  |b1 c1 fs1 a1 stk1 Hb1 Hia Hwa|w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 d1 l1 Hb1]; subst.
all: try (by move: Hb1; rw Hb /Model.parray_tag => -[]).
all: try (by move: Hb1; rw Hb => -[-> ->]).
all: try (by move: Hb1; rw Hb => -[E1 E2]; subst; case: Hpt).
all: try (by move: Hb1; rw Hb => -[]).
all: by move: Hc1; rw /code_of Hb; case: (q).
Qed.

Lemma whd_val3_warray_fun S h l ws f : warray h l = Some ws -> whd_val3 S h l (W3fun f) -> False.
Proof.
move=> Ha Hw; inversion Hw as [| | | |b1 c1 fs1 Hb1 Hia Hk1| | | | | |]; subst.
by move: Ha; rw /= Hb1 decidable.bool_decide_false.
Qed.

(** An instance word is never compared by [conv3]: its whd is a product
    whose codomain, the array of levels, is not a function. In the VM an
    instance is only the argument 0 of the accumulator of a sort or of a
    polymorphic constant, which [whd_accu] and [conv_arguments ~from:1]
    skip. *)
Lemma conv_whd3_not_uinst_l sc S1 S2 pb k (R : rside) sl X h1 w1 d1 h2 d2 v :
  rreadsU R sl X h1 w1 v -> whd_val3 S1 h1 w1 d1 -> conv_whd3 sc D S1 S2 pb k h1 d1 h2 d2 ->
  forall u, v <> Vuinst u.
Proof.
move=> Hr Hw Hc u Ev; subst v.
have [b [q [l [ws [Ew [Hb Hl]]]]]] := rreads_uinst_layout _ _ _ _ _ _ Hr; subst w1.
have Ed := whd_val3_tag0 _ _ _ _ _ _ Hb Hw; subst d1.
inversion Hc; subst.
- match goal with Hf : conv_fun3 _ _ _ _ _ _ _ _ _ _ |- _ => inversion Hf; subst end.
  match goal with H : whd_val3 _ _ l (W3fun _) |- _ => exact: whd_val3_warray_fun Hl H end.
- match goal with H : apply_whd3 _ _ _ _ (W3prod _ _) _ _ |- _ => inversion H end.
Qed.

Lemma conv_whd3_not_uinst_r sc S1 S2 pb k (R : rside) sl X h1 d1 h2 w2 d2 v :
  rreadsU R sl X h2 w2 v -> whd_val3 S2 h2 w2 d2 -> conv_whd3 sc D S1 S2 pb k h1 d1 h2 d2 ->
  forall u, v <> Vuinst u.
Proof.
move=> Hr Hw Hc u Ev; subst v.
have [b [q [l [ws [Ew [Hb Hl]]]]]] := rreads_uinst_layout _ _ _ _ _ _ Hr; subst w2.
have Ed := whd_val3_tag0 _ _ _ _ _ _ Hb Hw; subst d2.
inversion Hc; subst.
- match goal with Hf : conv_fun3 _ _ _ _ _ _ _ _ _ _ |- _ => inversion Hf; subst end.
  match goal with H : whd_val3 _ _ l (W3fun _) |- _ => exact: whd_val3_warray_fun Hl H end.
- match goal with H : apply_whd3 _ _ _ _ (W3prod _ _) _ _ |- _ => inversion H end.
Qed.

(** A word compared by [conv3] that reads as a value or an instance reads
    as a value. *)
Lemma conv3_reads_l sc S1 S2 pb k (R : rside) sl X h1 w1 h2 w2 v :
  rreadsU R sl X h1 w1 v -> conv3 sc D S1 S2 pb k h1 w1 h2 w2 -> rreads R sl X h1 w1 v.
Proof.
move=> Hr Hc; apply: (rreadsU_rreads _ _ _ _ _ _ Hr); inversion Hc; subst.
by eapply conv_whd3_not_uinst_l; eassumption.
Qed.

Lemma conv3_reads_r sc S1 S2 pb k (R : rside) sl X h1 w1 h2 w2 v :
  rreadsU R sl X h2 w2 v -> conv3 sc D S1 S2 pb k h1 w1 h2 w2 -> rreads R sl X h2 w2 v.
Proof.
move=> Hr Hc; apply: (rreadsU_rreads _ _ _ _ _ _ Hr); inversion Hc; subst.
by eapply conv_whd3_not_uinst_r; eassumption.
Qed.

(** The result [r] of a re-entry, in the final heap [h1] of its run,
    reads as [v] in a snapshot [X'] of [h1] whose world extends that of
    the snapshot [X] the run started from. *)
Definition rpost (R : rside) (sl : nat -> Prop) (X : snap) (h1 : heap) (r : Model.word) (v : value)
    : Prop :=
  exists X', wle (sn_W X) (sn_W X') /\ rsnap R sl X' h1 /\ rreads R sl X' h1 r v.

Record side_ok (R : rside) : Prop := {
  so_acc : prog_acc (rs_acc R) (rs_prog R);
  so_int32 : prog_int32 (rs_prog R);
  so_stop : stop_at (rs_prog R) (rs_stop R);
  so_popstop : forall n p, rs_popstop R n = Some p -> popstop_at (rs_prog R) n p;
  so_rel_key : forall h key n, dec_rel D h (rs_fw R key) = Some n -> rs_ak R key = n;
  so_rel_fw : forall h p n, dec_rel D h p = Some n -> exists key, p = rs_fw R key /\ rs_ak R key = n;
  so_rel_blk : forall h bk z n, base.lookup bk h = Some (Model.Block Values.relkey_tag [Model.WInt z]) ->
    dec_rel D h (Model.WPtr bk) = Some n -> z = Z.of_nat n;
  so_fw_code : forall key c, rs_fw R key <> Model.WCode c;
  so_ind : forall ind i, dec_ind D (rs_fw R (ge_ind_key ge ind)) = Some i -> i = ind;
  so_sort : forall s s', dec_sort D (rs_fw R (ge_sort_key ge s)) = Some s' -> s' = s;
  so_level : forall m h l w l', Repr.repr_val (rs_acc R) (rs_fw R) m h (level_val ge l) w ->
    dec_level D h w = Some l' -> l' = l;
  so_const_norel : forall h kn n, dec_rel D h (rs_fw R (ge_const_key ge kn)) <> Some n;
  so_const : forall h kn c, dec_const D h (rs_fw R (ge_const_key ge kn)) = Some c -> c = kn;
  so_const_key : forall h key c, dec_const D h (rs_fw R key) = Some c -> key = ge_const_key ge c;
  so_const_blk : forall h bk z, base.lookup bk h = Some (Model.Block Values.relkey_tag [Model.WInt z]) ->
    dec_const D h (Model.WPtr bk) = None;
  (** in the empty world: the global data hold no cofixpoint cell *)
  so_const_slots :
    const_slotsW ge (rs_prog R) (pg_globals (rs_P R)) (prog_lpos ge (rs_lam R)) (rs_ak R) noslot G [];
  so_const_gd : const_gd_ok ge }.

(** The linking of the constants holds for any function slots, in any
    world. *)
Lemma so_const_slots_sl (R : rside) sl W : side_ok R ->
  const_slotsW ge (rs_prog R) (pg_globals (rs_P R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl G W.
Proof.
move=> Hok; apply: (const_slots_mono _ _ _ _ _ noslot sl (fun n (H : noslot n) => False_ind _ H)).
apply: (const_slotsW_mono _ _ _ _ _ _ _ [] W); first by exists W.
exact: so_const_slots Hok.
Qed.

(** ** Readings of head normal forms *)

Definition atom_reads (R : rside) (h : heap) (a3 : atom3) (a : atom) : Prop :=
  match a3, a with
  | A3id p, Arel n =>
      (exists key, p = rs_fw R key /\ rs_ak R key = n /\ forall kn, key <> ge_const_key ge kn) \/
      exists bk, p = Model.WPtr bk /\
        base.lookup bk h = Some (Model.Block Values.relkey_tag [Model.WInt (Z.of_nat n)])
  | A3rel z, Arel n => z = Z.of_nat n
  | A3ind p, Aind ind => p = rs_fw R (ge_ind_key ge ind)
  | A3sort p, Asort s => p = rs_fw R (ge_sort_key ge s)
  | A3sort_inst p w, Asort s' =>
      exists s u q ws, p = rs_fw R (ge_sort_key ge s) /\
        s' = subst_instance (Instance.of_level_instance u) s /\ inst_words h w = Some (q, ws) /\
        Forall2 (fun l wl => exists m, Repr.repr_val (rs_acc R) (rs_fw R) m h (level_val ge l) wl) u ws
  | A3id p, Aconst kn => p = rs_fw R (ge_const_key ge kn)
  | _, _ => False
  end.

(** The reading of a sort atom applied to a word is defined when the word
    has the layout of an instance: OCaml does not check it
    ([uni_instance] is an [Obj.magic]), [conv3] reads it where the sort is
    compared ([sort3], [dec_inst]). *)
Definition atom_inst_ok (h : heap) (a3 : atom3) : Prop :=
  match a3 with
  | A3sort_inst _ w => exists qws, inst_words h w = Some qws
  | _ => True
  end.

Lemma sort3_inst_ok h a s : sort3 D h a s -> atom_inst_ok h a.
Proof.
case=> [//|p w s0 ls _]; rw /dec_inst /=.
by case: (inst_words h w) => [qws|] // _; exists qws.
Qed.

Lemma conv_atom3_inst_ok sc S1 S2 pb k h1 a1 s1 h2 a2 s2 :
  conv_atom3 sc D S1 S2 pb k h1 a1 s1 h2 a2 s2 -> atom_inst_ok h1 a1 /\ atom_inst_ok h2 a2.
Proof.
case=> //; try (by move=> * /=; split); last first.
- by move=> _ _ ? ? _ ? ? _ ? ? H1 H2 _; split; [exact: sort3_inst_ok H1|exact: sort3_inst_ok H2].
- by move=> ? ? ? ? ? ? ? ? ? [? ? _|?] [? ? _|?].
Qed.

(** The levels of an instance word read as those of the L1 instance. *)
Lemma dec_levels_reads (R : rside) h u ws ls :
  side_ok R ->
  Forall2 (fun l wl => exists m, Repr.repr_val (rs_acc R) (rs_fw R) m h (level_val ge l) wl) u ws ->
  dec_levels (dec_level D) h ws = Some ls -> ls = u.
Proof.
move=> Hok H; elim: H ls => [|l wl u' ws' [m Hl] _ IH] ls /=; first by case.
case E: (dec_level D h wl) => [l'|] //; case E': (dec_levels _ h ws') => [ls'|] // [<-].
by rw (so_level _ Hok _ _ _ _ _ Hl E) (IH _ E').
Qed.

(** A word that reads as [v] and decodes as the instance [ls] is
    [Vuinst ls]. *)
Lemma rreads_dec_inst (R : rside) sl X h w v ls :
  side_ok R -> rsnap R sl X h -> rreadsU R sl X h w v ->
  dec_inst (dec_level D) h w = Some ls -> v = Vuinst ls.
Proof.
move=> Hok Hs Hr; rw /dec_inst; case E: (inst_words h w) => [[q ws]|] // Hd.
have [u [-> Hl]] := rreads_inst R sl X h w v q ws Hs Hr E.
congr Vuinst; symmetry; apply: (dec_levels_reads R h u ws ls Hok _ Hd).
by elim: Hl => [|l wl ? ? H _ IH]; constructor => //; exists (sn_m X).
Qed.

(** A sort atom reads as the sort [vconv.ml] decodes. *)
Lemma atom_reads_sort (R : rside) h a a' s :
  side_ok R -> atom_reads R h a a' -> sort3 D h a s -> a' = Asort s.
Proof.
move=> Hok + Hs; case: Hs => [p s0 Hp|p w s0 ls Hp Hi]; case: a' => //= s'.
- by move=> E; subst p; rw (so_sort _ Hok _ _ Hp).
- move=> [s1 [u [q [ws [Ep [-> [Hiw Hl]]]]]]]; subst p.
  rw (so_sort _ Hok _ _ Hp).
  by move: Hi; rw /dec_inst Hiw => /(dec_levels_reads _ _ _ _ _ Hok Hl) ->.
Qed.

(** The level a variable atom reads as is the one [vconv.ml] decodes. *)
Lemma atom_reads_rel (R : rside) h a l n :
  side_ok R -> atom_reads R h a (Arel l) -> id_level3 D h a n -> l = n.
Proof.
move=> Hok + Hl; case: Hl => [p n' Hp|n'] /=.
- move=> [[key [Ep [Ek _]]]|[bk [Ep Hbk]]]; subst p.
  + by rw -Ek; exact: so_rel_key _ Hok _ _ _ Hp.
  + by have := so_rel_blk _ Hok _ _ _ _ Hbk Hp; lia.
- by move/Nat2Z.inj.
Qed.

(** A payload that decodes as a constant reads as that constant. *)
Lemma atom_reads_const (R : rside) h p a c :
  side_ok R -> atom_reads R h (A3id p) a -> dec_const D h p = Some c -> a = Aconst c.
Proof.
move=> Hok; case: a => //= [n|kn].
- move=> [[key [-> [_ Hk]]]|[bk [-> Hbk]]] Hd.
  + by case: (Hk c); exact: so_const_key _ Hok _ _ _ Hd.
  + by rw (so_const_blk _ Hok _ _ _ Hbk) in Hd.
- by move=> -> /(so_const _ Hok) ->.
Qed.

Definition zip_reads (R : rside) (sl : nat -> Prop) (X : snap) (h : heap) (z3 : zip3) (z : zipper) : Prop :=
  match z3, z with
  | Z3app ws, Zapp vs => Forall2 (rreadsU R sl X h) ws vs
  | Z3fix f ws, Zfix ρ defs i vs =>
      rreads R sl X h f (Vfix ρ defs i []) /\ Forall2 (rreads R sl X h) ws vs
  | Z3proj n3, Zproj n => n3 = Z.of_nat n
  | Z3switch zw, Zswitch ci ρ pt brs =>
      exists acc xacc xz, rs_arel R sl (sn_W X) (Aswitch acc ci ρ pt brs)
                            (Values.Vblock Values.atom_switch_tag [xacc; xz]) /\
        rrepr R X h xz zw
  | _, _ => False
  end.

Definition whd_reads (R : rside) (sl : nat -> Prop) (X : snap) (h : heap) (d : whd3) (v : value) : Prop :=
  match d with
  (* An immediate reads as the L1 immediate of its 63 bits
     ([Sim.vr_int]): a constant constructor or a primitive integer. *)
  | W3const n => exists i, v = Vint i /\ n = PrimInt.imm_of_int i
  | W3prod dw cw =>
      exists vd vc, v = Vblock 0 [vd; vc] /\ rreads R sl X h dw vd /\ rreads R sl X h cw vc
  | W3block t fs =>
      exists tag vs, v = Vblock tag vs /\ 0 < tag /\ (Z.of_nat tag < 2 ^ 62)%Z /\
        t = Z.of_nat (Nat.min tag last_non_constant_constructor_tag) /\
        Forall2 (rreads R sl X h) fs (nest_fields tag vs)
  | W3fun f => rreads R sl X h f v /\ exists ρ n b, v = Vclos ρ n b
  | W3accu w a stk =>
      rreads R sl X h w v /\ exists la args lh lstk, v = Vaccu la args /\
        whd_accu la args [] = (lh, lstk) /\
        (atom_inst_ok h a -> atom_reads R h a lh /\ Forall2 (zip_reads R sl X h) stk lstk)
  | W3fix w f o =>
      rreads R sl X h w v /\ exists ρ defs i args, v = Vfix ρ defs i args /\
        rreads R sl X h f (Vfix ρ defs i []) /\
        match o with None => args = [] | Some ws => Forall2 (rreads R sl X h) ws args end
  (* A cofixpoint and its arguments: the accumulator [w] is a cell of the
     store of [X] ([Repr.RRef], [Sim.vr_cofix]). *)
  | W3cofix w cf o =>
      rreads R sl X h w v /\ exists ρ defs i args, v = Vcofix ρ defs i args /\
        match o with None => args = [] | Some ws => Forall2 (rreads R sl X h) ws args end
  (* An array handle: its elements and its default ([Sim.vr_array]). *)
  | W3array ws wd =>
      exists vs vd, v = Varr vs vd /\ Forall2 (rreads R sl X h) ws vs /\ rreads R sl X h wd vd
  end.

(** The table of a switch annotation as [read_annot] decodes it. *)
Definition rtbl_z (rt : reloc_table) : list (Z * Z) :=
  map (fun p => (Z.of_nat p.1, Z.of_nat p.2)) rt.

Lemma rtbl_z_inj rt1 rt2 : rtbl_z rt1 = rtbl_z rt2 -> rt1 = rt2.
Proof.
elim: rt1 rt2 => [|[t1 a1] rt1 IH] [|[t2 a2] rt2] //= [Et Ea /IH ->].
by rw (Nat2Z.inj _ _ Et) (Nat2Z.inj _ _ Ea).
Qed.

Lemma rtbl_z_cons rt t a rt' :
  (t, a) :: rt' = rtbl_z rt ->
  exists lt la lrt, rt = (lt, la) :: lrt /\ t = Z.of_nat lt /\ a = Z.of_nat la /\ rt' = rtbl_z lrt.
Proof. by case: rt => [|[lt la] lrt] //= [-> -> ->]; exists lt, la, lrt. Qed.

(** The table as the immediates of the annotation read. *)
Definition rtbl_imm (rt : reloc_table) : list (Z * Z) :=
  map (fun p => (PrimInt.imm_of_int (PrimInt.int_of_nat p.1),
                 PrimInt.imm_of_int (PrimInt.int_of_nat p.2))) rt.

Lemma rtbl_imm_z rt : rtbl_fits rt -> rtbl_imm rt = rtbl_z rt.
Proof.
elim=> [|[t a] rt' /= [Ht Ha] _ IH] //=.
by rw IH !PrimInt.imm_of_int_nat //; lia.
Qed.

End Side.

(** [inst_conv3] with the comparison of sorts of [Σ] is the equality of
    the instances in its constraints. *)
Lemma inst_conv3_cmp {cf : checker_flags} (Σ : global_env_ext) u1 u2 :
  inst_conv3 (compare_sort Σ) u1 u2 ->
  PCUICEquality.cmp_universe_instance (compare_universe Σ Conv)
    (Instance.of_level_instance u1) (Instance.of_level_instance u2).
Proof.
rw /inst_conv3 /PCUICEquality.cmp_universe_instance /Instance.of_level_instance.
elim=> [|l1 l2 v1 v2 H _ IH] //=.
by constructor => //; rw -compare_sort_type.
Qed.

End PrimTable.
