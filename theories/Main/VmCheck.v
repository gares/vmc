(** * The hypotheses of the top theorem hold, by computation

    [Top.vm_conv_sound] assumes, for each side, that the VM ran on the term
    ([Top.vm_ran]). For a concrete term and a concrete environment, this
    file proves it from computations: the translation of the term, the
    linker's check (Compile/Link.v), the loader's checks (Refine/Load.v),
    and a run:
    - [vm_ran_check] runs the abstract machine: there is a run of the
      memory-level machine from the loaded state ([Load.load_mem]), and its
      final state is not given; it adopts the array literals of the code,
      which needs the check [ProgCheck.lit_check] and an environment with
      no code pointer;
    - [vm_ran_exec] computes this run ([Exec.exec_run]): the conversion
      test can then be run on the final state (Test/ConvL3Run.v). It is
      slower.
    Both are for a closed term. [vm_ran_check_open] and [vm_ran_exec_open]
    are the same for a term in a context [Γ] and a machine environment
    [envv] that holds the free variables ([Slice.fv_loaded]); [fv_env]
    builds one, as [Vmsymtable.eval_to_patch] does, and [fv_loaded_env]
    proves that it is right. Test/TopApplicable.v applies the theorems for
    closed terms, Test/TypesApplicable.v [vm_ran_exec_open].

    The OCaml side is a concrete one. Each key has a foreign word ([fw]):
    - an integer for the names of the program: a variable, a constant of
      [cs], an inductive type of [ids], or a sort: [SProp], [Prop] or one of
      [ss] (the remainder of the key by 4 tells which; the sorts of [ss] and
      the inductive types share one, as their atoms have different tags,
      and so do the levels of [us], which are no atom payloads: the hash
      and the name of a level, [Emit.level_val]). A constant, inductive
      type, sort or level that is not listed gets the key [junk];
    - the block that holds [RelKey n] in the atom table for the keys
      [relkey_key n], which name nothing in the program. MAKEACCU makes a
      variable of a comparison of fixpoints out of this block. The blocks
      are known because [Load.load_mem] lays out the atom table first
      ([relkey_blk]), and they never move in the model.
    [dec] reads back the integers, and these blocks when they hold
    [RelKey n]; it reads [junk] and the other blocks as nothing: the
    theorems hold for any lists, but the conversion test recognises the
    listed names only. A level is read from its hash ([read_level]), but
    [Set], whose data is an immediate, from its layout: two distinct levels
    of [us] have distinct words, and an unlisted level other than [Set] is
    read as nothing, so that it is never compared with another one (the
    words of two unlisted global levels are equal). *)

(* Loads [PCUICExpandLetsCorrectness], which redeclares hint databases. *)
Set Warnings "-already-declared-rewrite-hint-db".
From Stdlib Require Import List ZArith Lia PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Primitive.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine CodeBound.
From VMC.Machine Require Import PrimInt.
From VMC.Compile Require Import Bytecodes Emit Bytegen SimCompile Sim SimProgram Link.
From VMC.Repr Require Model ModelInt63.
From VMC.Refine Require Repr Load Exec ProgCheck.
From VMC.Refine Require Import ConvL3.
From VMC.Lambda Require Import Syntax Translate Optimize Denote Ctable CtableSound VmInv Conv.
From VMC.Main Require Import Slice Reentry ConvL3Read World Top VmRan Popstop.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Spec Require Import PrimRed EtaDefs.
Set Warnings "already-declared-rewrite-hint-db".

Section PrimTable.
Context `{PT : prim_table}.

Section Keys.
Variables (cs : list kername) (ids : list inductive) (ss : list sort) (us : list Universes.Level.t).

Fixpoint index {A} `{ReflectEq A} (x : A) (l : list A) : option nat :=
  match l with
  | [] => None
  | y :: l => if x == y then Some 0 else option_map S (index x l)
  end.

Lemma index_nth {A} `{ReflectEq A} (x : A) l i : index x l = Some i -> nth_error l i = Some x.
Proof.
elim: l i => [|y l IH] i //=; case: eqb_spec => [-> [<-]|_] //.
by case E: index => [j|] // [<-] /=; exact: IH.
Qed.

Definition junk := 11.
Definition key {A} `{ReflectEq A} (r : nat) (l : list A) (x : A) : nat :=
  match index x l with Some i => 4 * i + r | None => junk end.
Definition sort_key (s : sort) : nat :=
  match s with sSProp => 3 | sProp => 7 | sType _ => key 2 ss s end.

(** The block of the payload [RelKey n] in the atom table of
    [Load.load_mem], and the key that stands for it. *)
Definition relkey_blk (n : nat) : Model.blk := Pos.of_succ_nat (2 * n).
Definition relkey_key (n : nat) : nat := 4 * n + 15.
Definition is_relkey (k : nat) : bool := (15 <=? k) && (k mod 4 =? 3).

Definition fw (k : nat) : Model.word :=
  if is_relkey k then Model.WPtr (relkey_blk ((k - 15) / 4)) else Model.WInt (Z.of_nat k).
Definition ak (k : nat) : nat := if is_relkey k then (k - 15) / 4 else k / 4.

(** The key an integer stands for. *)
Definition word_key (w : Model.word) : nat :=
  match w with Model.WInt z => if (0 <=? z)%Z then Z.to_nat z else junk | _ => junk end.

Arguments Nat.div : simpl never.
Arguments Nat.modulo : simpl never.

Lemma is_relkey_key n : is_relkey (relkey_key n) /\ (relkey_key n - 15) / 4 = n.
Proof.
rw /is_relkey /relkey_key; split; last first.
  by symmetry; apply (Nat.div_unique _ 4 _ 0); lia.
apply/andP; split; first by apply/Nat.leb_le; lia.
by apply/Nat.eqb_eq; symmetry; apply (Nat.mod_unique _ 4 (n + 3)); lia.
Qed.

Lemma is_relkey_mod k : k mod 4 <> 3 -> is_relkey k = false.
Proof. by move=> H; rw /is_relkey; case: Nat.eqb_spec => //; rw andbF. Qed.

Lemma fw_int k : is_relkey k = false -> fw k = Model.WInt (Z.of_nat k).
Proof. by rw /fw => ->. Qed.

Lemma word_key_fw k : word_key (fw k) = if is_relkey k then junk else k.
Proof. by rw /fw; case: is_relkey => //; rw /word_key; case: Z.leb_spec => H; lia. Qed.

Lemma fw_word_key z : word_key (Model.WInt z) mod 4 = 0 -> Model.WInt z = fw (word_key (Model.WInt z)).
Proof.
move=> H; have E : is_relkey (word_key (Model.WInt z)) = false by apply: is_relkey_mod; rw H.
by rw (fw_int _ E); move: H; rw /word_key; case: Z.leb_spec => // Hz _; congr Model.WInt; lia.
Qed.

Arguments word_key : simpl never.
Arguments fw : simpl never.
Arguments ak : simpl never.

Definition unkey {A} (r : nat) (l : list A) (k : nat) : option A :=
  if k mod 4 =? r then nth_error l (k / 4) else None.

Lemma unkey_key {A} `{ReflectEq A} r l (x y : A) : r < 3 ->
  unkey r l (key r l x) = Some y -> y = x.
Proof.
rw /unkey /key => Hr; case E: index => [i|]; last first.
  by have -> : (junk mod 4 =? r) = false by apply/Nat.eqb_neq; change (3 <> r); lia.
have -> : (4 * i + r) / 4 = i by symmetry; apply (Nat.div_unique _ 4 _ r); lia.
by rw (index_nth _ _ _ E); case: ifP => // _ [].
Qed.

(** The level of a payload [RelKey n] of the atom table: the block has the
    position and the contents that [Load.load_mem] gives it. *)
Definition dec_relkey (h : ConvL3.heap) (b : Model.blk) : option nat :=
  match base.lookup b h with
  | Some (Model.Block t [Model.WInt z]) =>
      if (t =? Values.relkey_tag)%Z && (0 <=? z)%Z && Pos.eqb b (relkey_blk (Z.to_nat z))
      then Some (Z.to_nat z) else None
  | _ => None
  end.

Lemma dec_relkey_inv h b n : dec_relkey h b = Some n ->
  base.lookup b h = Some (Model.Block Values.relkey_tag [Model.WInt (Z.of_nat n)]) /\ b = relkey_blk n.
Proof.
rw /dec_relkey; case: base.lookup => [[t [|[z|?|?|?|?|? ?] [|? ?]]]|] //.
case: ifP => // /andP [/andP [/Z.eqb_eq -> /Z.leb_le Hz] /Pos.eqb_eq Hb] [<-]; split => //.
by rw Z2Nat.id.
Qed.

(** [Level.t]: [Set] by its immediate data, another level by its hash. *)
Definition read_level (h : ConvL3.heap) (w : Model.word) : option Universes.Level.t :=
  match w with
  | Model.WPtr b =>
      match base.lookup b h with
      | Some (Model.Block _ [hw; d]) =>
          match d with Model.WInt _ => Some Universes.Level.lzero | _ => unkey 2 us (word_key hw) end
      | _ => None
      end
  | _ => None
  end.

Definition dec : odec := mk_odec
  (fun h w => match w with
     | Model.WInt _ => let k := word_key w in if k mod 4 =? 0 then Some (k / 4) else None
     | Model.WPtr b => dec_relkey h b
     | _ => None
     end)
  (fun _ w => let k := word_key w in
     match unkey 1 cs k with Some c => if key 1 cs c =? k then Some c else None | None => None end)
  (fun w => unkey 2 ids (word_key w))
  (fun w => let k := word_key w in
     if k =? 3 then Some sSProp else if k =? 7 then Some sProp else unkey 2 ss k)
  read_level.

(** [M] is the number of MAKEACCU fragments: the conversion test can
    compare fixpoints below the level [M] ([ge_makeaccu]). *)
Definition genv (M : nat) (Σ : global_env_ext) : glob_env :=
  mk_glob_env (fun ind => rtbl Σ (mk_case_info ind 0 Relevant)) sort_key (key 2 ids) (key 1 cs)
    (fun _ => Values.Vint 0) [] M (key 2 us) Global.

(** The decoder reads the same level in a larger heap. *)
Lemma dec_rel_mono h h' p n : base.subseteq h h' -> dec_rel dec h p = Some n -> dec_rel dec h' p = Some n.
Proof.
move=> Hs; case: p => //= b /dec_relkey_inv [Hb ?]; subst b; rw /dec_relkey.
have -> := fin_maps.lookup_weaken _ _ _ _ Hb Hs.
by rw /= Nat2Z.id Pos.eqb_refl; case: Z.leb_spec => // ?; lia.
Qed.

(** The integer that names the variable of level [n]: a payload of fresh
    variable for the conversion test. *)
Lemma is_relkey_var n : is_relkey (4 * n) = false.
Proof. by apply: is_relkey_mod; rw -(Nat.mod_unique (4 * n) 4 n 0); lia. Qed.

Lemma dec_rel_int h n : dec_rel dec h (fw (4 * n)) = Some n.
Proof.
have := word_key_fw (4 * n); rw (fw_int _ (is_relkey_var n)) is_relkey_var /= => ->.
have -> : (4 * n) mod 4 = 0 by symmetry; apply (Nat.mod_unique _ 4 n); lia.
by rw /=; congr Some; symmetry; apply (Nat.div_unique _ 4 _ 0); lia.
Qed.

Lemma key_mod {A} `{ReflectEq A} r l (x : A) : r < 3 -> key r l x mod 4 = r \/ key r l x = junk.
Proof.
rw /key => Hr; case: index => [i|]; last by right.
by left; symmetry; apply (Nat.mod_unique _ 4 i r); lia.
Qed.

Lemma key_int {A} `{ReflectEq A} r l (x : A) : r < 3 -> is_relkey (key r l x) = false.
Proof.
rw /key => Hr; case: index => [i|] //; apply: is_relkey_mod.
by have <- := Nat.mod_unique (4 * i + r) 4 i r ltac:(lia) ltac:(lia); lia.
Qed.

(** The level that a word of [Emit.level_val] reads as is that level. *)
Lemma read_level_ok M Σ tab vals acc m h l w l' (ge := link_env (genv M Σ) tab vals) :
  Repr.repr_val acc fw m h (level_val ge l) w -> read_level h w = Some l' -> l' = l.
Proof.
rw /ge /level_val /= /Values.set_level /Values.glob_level /Values.var_level.
have Hb2 t a d w0 : Repr.repr_val acc fw m h (Values.Vblock t [a; d]) w0 -> exists b wa wd,
    w0 = Model.WPtr b /\ base.lookup b h = Some (Model.Block t [wa; wd]) /\
    Repr.repr_val acc fw m h a wa /\ Repr.repr_val acc fw m h d wd.
  move=> H; inversion H as [| |t' fs b ws Hb Htg Hf Hc| | | | | | | | | | ]; subst.
  inversion Hf as [|x y fs1 ws1 Hx Hf1]; subst; inversion Hf1 as [|x' y' fs2 ws2 Hd Hf2]; subst.
  by inversion Hf2; subst; exists b, y, y'.
have Hf k w0 : Repr.repr_val acc fw m h (Values.Vforeign k) w0 -> w0 = fw k by move=> H; inversion H.
have Hu hw : hw = fw (key 2 us l) -> unkey 2 us (word_key hw) = Some l' -> l' = l.
  by move=> ->; rw word_key_fw (key_int 2 us l ltac:(lia)); apply: unkey_key; lia.
case: l Hu => [|s|n] Hu /Hb2 [b [wa [wd [-> [Hb [/Hf Ha Hd]]]]]]; rw /read_level Hb.
- by inversion Hd; move=> [<-].
- by inversion Hd; subst; apply: Hu.
- by inversion Hd; subst; apply: Hu.
Qed.

(** The hypotheses of the top theorem on one side ([side_ok]), from the
    checks of the linker and of the loader. *)
Lemma side_ok_dec M (Σ : global_env_ext) {UB : univs_bounded Σ} tab vals lam acc stop popstop efuel fuel nfv envv gdp
    (ge := link_env (genv M Σ) tab vals) (P := compile_program ge lam)
    (R := mk_rside lam ak acc fw gdp stop popstop)
    (Htab : ctab_of Σ = tab)
    (Hlink : link_check efuel fuel (genv M Σ) tab vals nfv lam)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) acc envv = true)
    (Hstop : stop_at (pg_code P) stop)
    (Hpopstop : forall n p, popstop n = Some p -> popstop_at (pg_code P) n p) :
  side_ok ge dec (ccode Σ) R.
Proof.
have [Hacc [H32 _]] := Load.load_check_ok _ _ _ _ _ Hload.
constructor => //.
- move=> h k n; rw /= /fw /ak; case: is_relkey => [/dec_relkey_inv [_]|].
    by rw /relkey_blk => ?; lia.
  by rw /word_key; case: Z.leb_spec => ?; last (exfalso; lia); rw Nat2Z.id; case: ifP => // _ [<-].
- move=> h p n /=; case: p => // [z|b].
  + case: Nat.eqb_spec => // Hm [<-]; exists (word_key (Model.WInt z)); split; first exact: fw_word_key.
    by have E : is_relkey (word_key (Model.WInt z)) = false by [apply: is_relkey_mod; rw Hm]; rw /ak E.
  + move=> /dec_relkey_inv [_ ->]; exists (relkey_key n); rw /fw /ak.
    by have [-> ->] := is_relkey_key n.
- by move=> h bk z n Hb /= /dec_relkey_inv [Hb' _]; move: Hb; rw Hb' => -[->].
- by move=> k c; rw /= /fw; case: (is_relkey k).
- by move=> ind i /=; rw word_key_fw (key_int 2 ids ind ltac:(lia)); apply: unkey_key; lia.
- move=> s s' /=; rw word_key_fw; case: s => [| |u] /=; [by move=> -[]|by move=> -[]|].
  rw (key_int 2 ss (sType u) ltac:(lia)).
  have [Hk|Hk] := key_mod 2 ss (sType u) ltac:(lia); last by rw Hk.
  do 2 (case: Nat.eqb_spec => [E|_]; first by rw E in Hk).
  by apply: unkey_key; lia.
- exact: read_level_ok.
- move=> h kn n /=; have E := key_int 1 cs kn ltac:(lia).
  have Ew : word_key (Model.WInt (Z.of_nat (key 1 cs kn))) = key 1 cs kn.
    by rw -(fw_int _ E) word_key_fw E.
  rw (fw_int _ E) Ew; case: Nat.eqb_spec => // H0.
  by case: (key_mod 1 cs kn ltac:(lia)) H0 => ->.
- move=> h kn c /=; rw word_key_fw (key_int 1 cs kn ltac:(lia)).
  by case E: unkey => [c'|] //; case: ifP => // _ [<-]; apply: unkey_key E; lia.
- move=> h k c /=; rw word_key_fw; case: is_relkey; first by [].
  by case E: unkey => [c'|] //; case: Nat.eqb_spec => // <- [<-].
- exact: (link_check_ccode _ _ _ _ _ _ _ Hlink).
- exact: (link_check_gd_ok _ _ _ _ _ _ _ Hlink).
Qed.

(** ** The free variables

    [Vmsymtable.eval_to_patch] (vmsymtable.ml:325-347) calls the machine
    with an array that looks like a closure: the integer 0 in place of the
    code, the integer 2, then the values of the free variables of the code,
    in the order of [pg_fv]. The variable of index [j] (from 1) of a
    context of length [k] is the accumulator of the level [k - j]
    ([slot_for_fv]); the context has no local definition. *)
Definition fv_val (k : nat) (v : fv_elem) : Values.value :=
  match v with
  | FVrel j => Values.accu_of (Values.atom_id (4 * (k - j))) []
  | FVuniv => Values.Vint 0
  end.
Definition fv_env (k : nat) (fvs : list fv_elem) : Values.value :=
  Values.Vblock Values.default_tag
    (Values.Vint 0 :: Values.Vint (int_of_imm Values.closure_info) :: map (fv_val k) fvs).

Lemma nth_error_fresh k n i : i < n -> nth_error (fresh k n) i = Some (fresh_var (k + i)).
Proof.
elim: n k i => [|n IH] k [|i] /= Hi; try lia.
- by rw Nat.add_0_r.
- by rw IH; [congr (Some (fresh_var _)); lia | lia].
Qed.

Lemma nth_error_rel_env k i : i < k -> nth_error (rel_env k) i = Some (fresh_var (k - S i)).
Proof.
move=> Hi; have Hl := length_fresh 0 k; rw /rel_env.
have := nth_error_rev (fresh 0 k) (k - S i) ltac:(lia); rw Hl nth_error_fresh; last by lia.
by have -> : k - S (k - S i) = i by lia.
Qed.

Lemma fv_loaded_env M Σ tab vals W lam k (ge := link_env (genv M Σ) tab vals) :
  wf_lam k lam -> fv_loaded ge ak W lam (rel_env k) (fv_env k (pg_fv (compile_program ge lam))).
Proof.
move=> Hwf P q j Hq.
have [Hj1 Hjk] : 1 <= j <= k.
  move: Hq; rw /P /compile_program /compile.
  case Ecl: (compile_lam ge empty_comp_env lam 0 [Kstop] init_cstate) => [code0 st] /=.
  case: to_memory => [code relocs] /= Hq.
  have := compile_lam_scope ge empty_comp_env lam 0 [Kstop] init_cstate code0 st k erefl Hwf Ecl
    ltac:(by []).
  have Hin : In (FVrel j) (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
  by move=> /Forall_forall /(_ _ Hin).
exists (fresh_var (k - j)), (fv_val k (FVrel j)); split; last split.
- by rw nth_error_rel_env; [congr (Some (fresh_var _)); lia | lia].
- by rw /= nth_error_map Hq.
- apply: vr_accu; last by constructor.
  have Hk := is_relkey_var (k - j); apply: Sim.ar_rel.
  + by rw /ak Hk; symmetry; apply: (Nat.div_unique _ 4 _ 0); lia.
  + move=> kn /= E; have E0 : (4 * (k - j)) mod 4 = 0.
      by symmetry; apply: (Nat.mod_unique _ 4 (k - j)); lia.
    by case: (key_mod 1 cs kn ltac:(lia)) => H; move: E0; rw E H.
Qed.

Lemma link_check_on_wf P efuel fuel ge0 tab vals n lam :
  link_check_on P efuel fuel ge0 tab vals n lam -> wf_lam n lam.
Proof. by rw /link_check_on => /andP [/andP [/andP [/andP [H _] _] _] _]. Qed.

(** All the hypotheses of one side ([Top.vm_ran]) for a term in a context
    [Γ], in an environment whose constants have at most [2 ^ 62] universe
    variables ([univs_bounded], decided by [univs_check_ok]). The run starts in the state [σ0] that the loader builds
    ([Load.load_mem]), with an atom table of length [N] and the machine
    environment [envv]. The result [r] represents the value [v] that the
    abstract machine computes. [ge], [P], [v], [gdp] and [σ0] are variables
    with an equation, so that applying the theorem does not unfold a large
    program; the linker's check takes [P] ([Link.link_check_on]), not to
    compile it again. *)
Theorem vm_ran_check_open M (Σ : global_env_ext) {UB : univs_bounded Σ} ge P Γ t lam tab vals efuel fuel N envv gdp σ0 s' v
    (R := mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hge : ge = link_env (genv M Σ) tab vals) (HP : P = compile_program ge lam)
    (Htab : ctab_of Σ = tab)
    (Htrans : vm_lambda_of_term Σ (ctab_get tab) t = Some lam)
    (Hlink : link_check_on P efuel fuel (genv M Σ) tab vals #|Γ| lam = true)
    (Hfv : fv_loaded ge ak [] lam (rel_env #|Γ|) envv)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) (accumulate_pos P) envv = true)
    (Hmem : Load.load_mem (accumulate_pos P) fw (pg_globals P) N envv = (gdp, σ0))
    (Hrun : Load.run_check fuel (pg_code P) (pg_globals P)
              (Machine.mkState (Values.Cpos 0) nil (Values.Vint 0) envv 0 nil) = Some s')
    (Hlit : ProgCheck.lit_check (pg_code P) (pg_globals P) = true)
    (Henv : CodeBound.vb (fun _ => false) envv = true)
    (Hv : Machine.st_accu s' = v) :
  exists σ1 r m',
    vm_ran Σ ge dec Γ t R σ0 σ1 r /\
    Repr.repr_val (accumulate_pos P) fw m' (Model.st_heap σ1) v r.
Proof.
subst ge v; move: Hlink; rw (link_check_on_ok _ _ _ _ _ _ _ _ HP) => Hlink; subst P.
have Hside := side_ok_dec (UB := UB) M Σ tab vals lam _ _ _ efuel fuel _ _ gdp Htab Hlink Hload
  (stop_pos_at _ _) (popstop_pos_at _ _).
have Hwf := link_check_wf _ _ _ _ _ _ _ Hlink.
have Htr : vm_lambda_of_term Σ (ccode Σ) t = Some lam.
  by rw -Htrans -Htab ctab_of_ccode.
have [σ1 [r [m' [H [Hr _]]]]] := vm_ran_load Σ _ dec Γ t lam ak _ fw _ _
  _ N fuel s' gdp σ0 Htr Hwf Hfv Hside Hload Hmem Hrun Hlit Henv erefl.
by exists σ1, r, m'.
Qed.

(** The same with the run computed on the memory. The conversion test needs
    [M <= N], for MAKEACCU to find its entry in the atom table. The result
    is the accumulator of the final state [σ1]. *)
Theorem vm_ran_exec_open M (Σ : global_env_ext) {UB : univs_bounded Σ} ge P Γ t lam tab vals efuel fuel N envv gdp σ0 σ1
    (R := mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hge : ge = link_env (genv M Σ) tab vals) (HP : P = compile_program ge lam)
    (Htab : ctab_of Σ = tab)
    (Htrans : vm_lambda_of_term Σ (ctab_get tab) t = Some lam)
    (Hlink : link_check_on P efuel fuel (genv M Σ) tab vals #|Γ| lam = true)
    (Hfv : fv_loaded ge ak [] lam (rel_env #|Γ|) envv)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) (accumulate_pos P) envv = true)
    (Hmem : Load.load_mem (accumulate_pos P) fw (pg_globals P) N envv = (gdp, σ0))
    (Hrun : Exec.exec_run (pg_code P) (Machine.clit (pg_code P)) (accumulate_pos P) gdp fuel σ0 = Some σ1) :
  vm_ran Σ ge dec Γ t R σ0 σ1 (Model.st_accu σ1).
Proof.
subst ge; move: Hlink; rw (link_check_on_ok _ _ _ _ _ _ _ _ HP) => Hlink; subst P.
have Hwf := link_check_wf _ _ _ _ _ _ _ Hlink.
have [_ [_ [_ [Hg He]]]] := Load.load_check_ok _ _ _ _ _ Hload.
have [Hs [Hgd _]] := Load.load_state _ _ _ _ _ _ _ Hg He Hmem.
have [Hr Hf] := Exec.exec_run_ok _ _ _ _ _ _ _ Hrun.
split => //.
- by rw -Htrans -Htab ctab_of_ccode.
- exists nil, (Values.Vint 0), envv, 0, snap0.
  by split; [exact: Hfv|split; [exact: store_invW_snap0|]].
- exact: (side_ok_dec M Σ tab vals lam _ _ _ efuel fuel _ _ gdp Htab Hlink Hload
    (stop_pos_at _ _) (popstop_pos_at _ _)).
Qed.

(** The two theorems for a closed term: the machine environment is the
    integer 0. *)
Corollary vm_ran_check M (Σ : global_env_ext) {UB : univs_bounded Σ} ge P t lam tab vals efuel fuel N gdp σ0 s' v
    (R := mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hge : ge = link_env (genv M Σ) tab vals) (HP : P = compile_program ge lam)
    (Htab : ctab_of Σ = tab)
    (Htrans : vm_lambda_of_term Σ (ctab_get tab) t = Some lam)
    (Hlink : link_check_on P efuel fuel (genv M Σ) tab vals 0 lam = true)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) (accumulate_pos P) (Values.Vint 0) = true)
    (Hmem : Load.load_mem (accumulate_pos P) fw (pg_globals P) N (Values.Vint 0) = (gdp, σ0))
    (Hrun : Load.run_check fuel (pg_code P) (pg_globals P)
              (Machine.mkState (Values.Cpos 0) nil (Values.Vint 0) (Values.Vint 0) 0 nil) = Some s')
    (Hlit : ProgCheck.lit_check (pg_code P) (pg_globals P) = true)
    (Hv : Machine.st_accu s' = v) :
  exists σ1 r m',
    vm_ran Σ ge dec [] t R σ0 σ1 r /\
    Repr.repr_val (accumulate_pos P) fw m' (Model.st_heap σ1) v r.
Proof.
have GG : ge_global ge by rw Hge; exact: _.
have Hfv : fv_loaded ge ak [] lam (rel_env 0) (Values.Vint 0).
  by apply: fv_loaded_closed; exact: (link_check_on_wf _ _ _ _ _ _ _ _ Hlink).
exact: (vm_ran_check_open M Σ ge P [] t lam tab vals efuel fuel N _ gdp σ0 s' v Hge HP Htab Htrans
  Hlink Hfv Hload Hmem Hrun Hlit erefl Hv).
Qed.

Corollary vm_ran_exec M (Σ : global_env_ext) {UB : univs_bounded Σ} ge P t lam tab vals efuel fuel N gdp σ0 σ1
    (R := mk_rside lam ak (accumulate_pos P) fw gdp (stop_pos P) (popstop_pos P))
    (Hge : ge = link_env (genv M Σ) tab vals) (HP : P = compile_program ge lam)
    (Htab : ctab_of Σ = tab)
    (Htrans : vm_lambda_of_term Σ (ctab_get tab) t = Some lam)
    (Hlink : link_check_on P efuel fuel (genv M Σ) tab vals 0 lam = true)
    (Hload : Load.load_check fw (pg_code P) (pg_globals P) (accumulate_pos P) (Values.Vint 0) = true)
    (Hmem : Load.load_mem (accumulate_pos P) fw (pg_globals P) N (Values.Vint 0) = (gdp, σ0))
    (Hrun : Exec.exec_run (pg_code P) (Machine.clit (pg_code P)) (accumulate_pos P) gdp fuel σ0 = Some σ1) :
  vm_ran Σ ge dec [] t R σ0 σ1 (Model.st_accu σ1).
Proof.
have GG : ge_global ge by rw Hge; exact: _.
have Hfv : fv_loaded ge ak [] lam (rel_env 0) (Values.Vint 0).
  by apply: fv_loaded_closed; exact: (link_check_on_wf _ _ _ _ _ _ _ _ Hlink).
exact: (vm_ran_exec_open M Σ ge P [] t lam tab vals efuel fuel N _ gdp σ0 σ1 Hge HP Htab Htrans
  Hlink Hfv Hload Hmem Hrun).
Qed.
End Keys.

End PrimTable.

(** Non-cumulative inductive types, by computation. *)
Definition noncumul_check (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
    | PCUICEnvironment.InductiveDecl m => match PCUICEnvironment.ind_variance m with None => true | _ => false end
    | _ => true end) (PCUICEnvironment.declarations Σ).

Lemma noncumul_check_ok (Σ : global_env_ext) : noncumul_check Σ.1 -> noncumul_inds Σ.
Proof.
move=> /forallb_forall H ind mdecl idecl [Hin _]; move: (H _ Hin) => /=.
by case: PCUICEnvironment.ind_variance.
Qed.

(** Fewer than [2 ^ 62] constructors per inductive type, by computation. *)
Definition ctors_check (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
    | PCUICEnvironment.InductiveDecl m =>
        forallb (fun o => Z.of_nat #|PCUICEnvironment.ind_ctors o| <? 2 ^ 62)%Z
          (PCUICEnvironment.ind_bodies m)
    | _ => true end) (PCUICEnvironment.declarations Σ).

Lemma ctors_check_ok (Σ : global_env_ext) : ctors_check Σ.1 -> ctors_bounded Σ.
Proof.
move=> /forallb_forall H ind mib oib /lookup_inductive_declared_gen /PCUICTyping.declared_inductive_from_gen [Hin Hn].
by move: (H _ Hin) => /= /forallb_forall /(_ _ (nth_error_In _ _ Hn)) /Z.ltb_lt.
Qed.

(** At most [2 ^ 62] universe variables per constant, by computation. *)
Definition univs_check (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
    | PCUICEnvironment.ConstantDecl cb =>
        Z.of_nat #|abstract_instance (PCUICEnvironment.cst_universes cb)| <=? 2 ^ 62
    | _ => true end)%Z (PCUICEnvironment.declarations Σ).

Lemma univs_check_ok (Σ : global_env) : univs_check Σ -> univs_bounded Σ.
Proof.
move=> /forallb_forall H kn cb; rw /lookup_env.
elim: (PCUICEnvironment.declarations Σ) H => [|[k d] decls IH] H //=.
case: (eqb_spec kn k) => [_ [Ed]|_ Hl]; last by apply: IH Hl => x Hx; apply: H; right.
by move: (H _ (or_introl erefl)); rw /= Ed => /Z.leb_le.
Qed.

(** Every registered primitive type is undeclared, by computation:
    MetaRocq quotes the registration of the primitive types with a
    program, but not their declarations when the program does not use
    them. *)
Definition prims_undeclared (Σ : global_env) : bool :=
  forallb (fun tag => if primitive_constant Σ tag is Some k then
      if lookup_env Σ k is None then true else false else true)
    [primInt; primFloat; primString; primArray].

Lemma prims_undeclared_ok (Σ : global_env_ext) : prims_undeclared Σ.1 -> prim_consts_wf Σ.
Proof.
move=> /forallb_forall H tag k cdecl Hk Hd.
have /H : In tag [primInt; primFloat; primString; primArray] by clear Hk Hd; case: tag => /=; auto.
rw Hk; case E: (lookup_env _ _) => // _; exfalso.
move: E; rw /lookup_env -lookup_global_None; apply.
exact: (in_map fst _ _ Hd).
Qed.

