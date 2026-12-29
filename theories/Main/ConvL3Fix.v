(** * Reading a block of fixpoints in the L3 conversion test

    [Vconv.conv_fix] (vconv.ml:204-212; Refine/ConvL3.v, [conv_fix3])
    reads the block of a fixpoint word ([read_fix]), compares the
    recursive arguments (the operands of the GRABREC of the functions),
    runs the types of the functions ([Vm.reduce_fix], [fixtype_st]) and
    compares the bodies of [mk_fix_body]'s copy ([mk_fix_body3]). For a
    word that reads as the L1 fixpoint [Vfix ρ defs i []] ([Sim.vr_fix]):

    - [read_fix_reads] (F1): the block is the one of [vr_fix]: its index,
      its number of functions, its info word, its code pointers and type
      vector, its free variables;
    - [fix_rarg_operand] (F2): the operand of the GRABREC of a function is
      its recursive argument ([lf_rarg]);
    - [fix_type_run] (F3): a run of a type that reaches STOP returns a word
      that reads as the L1 type, which evaluates if it does not go wrong
      ([fixtype_back], the converse of [ReentryFix.fixtype_reentry]);
    - [fix_bodies_read] (F4): the bodies of the copy read as
      [Conv.fix_bodies], with the functions of the copy as new slots
      ([ReadyFix.slots_fix]); a body of arity 0 has closure arity 0.

    ** Hypothesis on the foreign words

    F1, F3 and F4 assume that no foreign word ([rs_fw]) is a code pointer
    ([Model.WCode]). The number of functions of the block is the size of
    its type vector ([read_fix]); that it is not more than [#|defs|] comes
    from the fields [3 j] of the block being code pointers: beyond the
    functions they are the free variables of the block, which
    [Sim.vr_fix] does not relate to L1 values beyond those of the
    free-variable table, so they could be foreign values. *)

From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From VMC.Util Require StdppLists.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Values Machine.
From VMC.Machine Require Import Opcodes.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit SimCompile Sim SimProgram SimBack.
From VMC.Repr Require Model.
From VMC.Refine Require Repr.
From VMC.Refine Require Import ConvL3.
From VMC.Main Require Import Slice Reentry ReentrySwitch ConvL3Read ConvL3Reentry ConvL3Code ConvL3Back
  ReentryFix ReentryBack VrelMono ReadyFix ConvM ConvL3Whd.
From VMC.Lambda Require Import Syntax Eval Conv Ctable.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
Import ListNotations.
From VMC.Spec Require Import PrimRed.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.


(** ** The code of the functions of a block *)

(** The GRABREC of a function and its operand. *)
Lemma decode_grabrec (c : Machine.code) p r q :
  Machine.decode c (Values.Cpos p) = Some (Machine.Igrabrec r, q) ->
  Machine.fetch c p = Some (op Opcodes.GRABREC) /\ Machine.fetch_count c (p + 1) = Some r.
Proof.
rw /Machine.decode; case Hf: (Machine.fetch c p) => [w|] //=.
case Ho: (Machine.opcode_of_word w) => [o|] //=.
move: (opcode_of_word_inv _ _ Ho) => Ew; subst w.
destruct o => /=;
  repeat match goal with |- context [match ?x with _ => _ end] => let E := fresh "E" in case E: x => /= end;
  try discriminate.
all: move=> H; inversion H; subst; try (by split).
all: match goal with E : Machine.grab_instr _ = _ |- _ => move: E end.
all: rw /Machine.grab_instr; case: ifP => _ E1; inversion E1.
Qed.

Lemma fetch_count_operand (c : Machine.code) p n :
  Machine.fetch_count c p = Some n -> Model.operand c p = Some (Z.of_nat n).
Proof.
rw /Machine.fetch_count operand_fetch; case: Machine.fetch => [w|] //=.
by case: Z.ltb_spec => // Hw [<-]; rw Z2Nat.id.
Qed.

Lemma operand_fetch_count (c : Machine.code) p n :
  Model.operand c p = Some (Z.of_nat n) -> Machine.fetch_count c p = Some n.
Proof.
rw /Machine.fetch_count -operand_fetch => -> /=.
by case: Z.ltb_spec => H; [lia|rw Nat2Z.id].
Qed.

(** F2: the recursive argument of a function, the operand of its GRABREC
    ([unsafe_rec_arg]). *)
Lemma fix_rarg_operand {md} ge c gd lpos defs lbls tcs FVT j d l n i :
  fix_code ge c gd lpos md defs lbls tcs FVT -> nth_error defs j = Some d -> nth_error lbls j = Some l ->
  wf_lamM md n (Lfix i defs) ->
  Model.operand c (lpos l + 1) = Some (Z.of_nat (lf_rarg d)).
Proof.
move=> Hfc Hd Hl Hwf.
have Hj : j < #|defs| by apply/nth_error_Some; rw Hd.
have [ids [b [l' [_ [Hl' [Hdec _]]]]]] :=
  fix_layout ge c gd lpos id (fun _ => False) _ _ _ _ _ _ Hfc Hd _ (wf_fix_other _ _ _ _ Hwf Hj).
rw Hl in Hl'; case: Hl' => ?; subst l'.
have [_ Hc] := decode_grabrec _ _ _ _ Hdec.
exact: fetch_count_operand Hc.
Qed.

(** The code of a function slot of the copy ([relaccu_code]). *)
Lemma makeaccu_decode Sd (c : Machine.code) p n :
  makeaccu_at Sd p n -> Machine.cwords c = sd_prog Sd ->
  Machine.decode c (Values.Cpos p) = Some (Machine.Imakeaccu n, p + 1)%Z.
Proof.
move=> [_ [Hf Hc]] Ec; move: Hf Hc; rw -Ec => /is_op_fetch Hf /operand_fetch_count Hc.
by rw /Machine.decode Hf /= Hc.
Qed.

(** ** The types of a block, backward ([Vm.reduce_fix]) *)

Section FixBack.
Variables (ge : glob_env) (c : Machine.code) (gd : list Values.value) (lpos : label -> Z) (ak : nat -> nat).
Variable (sl : nat -> Prop).
(** The compiled bodies of the constants, the world of the store the
    run starts with, and the linking hypothesis in that world. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
Variable (W : world).
Hypothesis (Hcs : const_slotsW ge c gd lpos ak sl G W).

#[local] Abbreviation vrel := (vrelW ge c gd lpos ak sl W).
#[local] Abbreviation store_inv := (store_invW ge c gd lpos ak sl G).
#[local] Abbreviation wrong := (wrong G).
#[local] Abbreviation eval_sl := (eval_sl G).

(** L2 → L1: if the machine started by [Vm.reduce_fix] on the type of the
    function [j] reaches a state where it cannot continue, and the type
    does not go wrong in the environment of the block, then it
    evaluates. *)
Theorem fixtype_back md ρ defs i lbls tcs FVT fvs j d tc rest σ s' :
  fix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> ~ wrong sl ρ (lf_type d) ->
  store_inv W σ ->
  Machine.star c gd (fixtype_state tc (fixv lpos lbls fvs tcs (#|defs| - 1)) rest σ) s' ->
  SimBack.final c gd s' ->
  exists v, eval_sl sl ρ (lf_type d) v.
Proof.
move=> [Hlen [[Hj1 _] [_ Htys]]] Hmo Hwf HFV Huf Hd Htc Hnw Hσ Hs Hfin.
have [n Hn] := fin_of_star _ _ _ _ Hs Hfin.
have [tl [st1 [tcode [st2 [mx [Htl [Ok1 [[Hpre Hfuns] [Ec Hpl]]]]]]]]] := Htys _ _ Hd.
rw Htc in Htl; case: Htl => Etc; subst tc.
set R := mkRegs rest crazy_val (fixv lpos lbls fvs tcs (#|defs| - 1)) 0 σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=0) ge c gd lpos _ _ _ R Hpl (Nat.le_0_l _).
have Hn0 : 0 < #|lbls|.
{ rw Hlen. have : j < #|defs| by apply/nth_error_Some; rw Hd. lia. }
have Henv : env_relW (off:=0) ge c gd lpos ak sl W ρ comp_env_fix_type 0 FVT R.
{ split; first by rw /=; lia.
  split; first by move=> ? /= /Nat.nlt_0_r.
  split; first by move=> j0 /= /Nat.nlt_0_r.
  split.
    move=> q j0 Hq; split; first exact: Hj1 Hq.
    have [v0 [w0 [Hv0 [Hw0 Hvw0]]]] := HFV _ _ Hq.
    exists v0, w0; split; first by rw /=.
    split=> //. rw /R; cbn [r_env]; rw -Hlen (fixv_field_env lpos ak sl) // nth_error_app1 //.
    exact: nth_error_Some_length Hw0.
  split => // q /Huf [ι [Ei Hw0]]; exists ι; split => //.
  rw /R; cbn [r_env offset comp_env_fix_type]; rw -Hlen (fixv_field_env lpos ak sl) // nth_error_app1 //.
  exact: nth_error_Some_length Hw0. }
exact: (proj1 (back_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs n)) ρ (lf_type d) Hnw W md comp_env_fix_type 0
  [Kstop] tcode st1 st2 FVT 0 s1 R (wle_refl W) Hmo (wf_fix_type _ _ _ _ _ _ Hwf Hd) Ec Ok1 Hpre Hfuns
  cenv_ok_fix_type Hm1 Henv Hσ ltac:(rw /=; lia) (tail_ret_none [Kstop] 0 erefl)
  (shape_none [Kstop] R erefl) (fin_star _ _ _ _ _ Hn Hs1).
Qed.

(** Every ACCUMULATE of that run meets [Dyn.accu_env_ok]. *)
Lemma fixtype_back_accu_ok md ρ defs i lbls tcs FVT fvs j d tc rest σ :
  fix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lfix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> ~ wrong sl ρ (lf_type d) ->
  store_inv W σ ->
  VMC.Refine.Sim.accu_ok c gd (fixtype_state tc (fixv lpos lbls fvs tcs (#|defs| - 1)) rest σ).
Proof.
move=> H1 Hmo H2 H3 Huf H4 H5 Hnw Hσ.
apply: accu_ok_of_not_bad => s Hs Hb.
have [v Hv] := fixtype_back md ρ defs i lbls tcs FVT fvs j d tc rest σ s H1 Hmo H2 H3 Huf H4 H5 Hnw Hσ Hs
  (SimBack.final_bad _ _ _ Hb).
have [W' [s' [_ [Hs' [Hh _]]]]] := ReentryFix.fixtype_reentry_gs (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs md ρ defs i
  lbls tcs FVT fvs j d tc v rest σ H1 Hmo H2 H3 Huf H4 H5 Hv Hσ.
exact: not_bad_of_dyn _ _ _ _ (Dyn.gstar_halt_dyn _ _ _ _ Hs' Hh) Hs Hb.
Qed.

(** The same for the type of the cofixpoint [j] of a block of
    cofixpoints ([Vm.reduce_cofix]), run in the environment of the
    closure of a body of the block ([Sim.cofix_clos]): the converse of
    [ReentryFix.cofixtype_reentry]. *)
Theorem cofixtype_back md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc rest σ s' :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs j = Some tc -> ~ wrong sl ρ ty ->
  store_inv W σ ->
  Machine.star c gd (fixtype_state tc (cofix_clos lpos #|defs| l0 fvs tcs lb) rest σ) s' ->
  SimBack.final c gd s' ->
  exists v, eval_sl sl ρ ty v.
Proof.
move=> [Hlen [Hj1 [_ Htys]]] Hmo Hwf HFV Huf Hd Htc Hnw Hσ Hs Hfin.
have [n Hn] := fin_of_star _ _ _ _ Hs Hfin.
have [tl [st1 [tcode [st2 [mx [Htl [Ok1 [[Hpre Hfuns] [Ec Hpl]]]]]]]]] := Htys _ _ _ Hd.
rw Htc in Htl; case: Htl => Etc; subst tc.
set R := mkRegs rest crazy_val (cofix_clos lpos #|defs| l0 fvs tcs lb) 0 σ.
have [s1 [Hs1 Hm1]] := ens_step (off:=0) ge c gd lpos _ _ _ R Hpl (Nat.le_0_l _).
have Henv : env_relW (off:=0) ge c gd lpos ak sl W ρ (comp_env_cofix_type #|defs|) 0 FVT R.
{ split; first by rw /=; lia.
  split; first by move=> ? /= /Nat.nlt_0_r.
  split; first by move=> j0 /= /Nat.nlt_0_r.
  split.
    move=> q j0 Hq; split; first exact: Hj1 Hq.
    have [v0 [w0 [Hv0 [Hw0 Hvw0]]]] := HFV _ _ Hq.
    exists v0, w0; split; first by rw /=.
    split=> //. rw /R /cofix_clos; cbn [r_env Values.field offset comp_env_cofix_type Nat.add].
    have E : #|map Values.Vref (seq l0 #|defs|)| = #|defs| by rw length_map length_seq.
    rw nth_error_app2 E; try lia.
    rw (_ : #|defs| + q - #|defs| = q); try lia.
    by rw nth_error_app1 //; exact: nth_error_Some_length Hw0.
  split => // q /Huf [ι [Ei Hw0]]; exists ι; split => //.
  rw /R /cofix_clos; cbn [r_env Values.field offset comp_env_cofix_type Nat.add].
  have E : #|map Values.Vref (seq l0 #|defs|)| = #|defs| by rw length_map length_seq.
  rw nth_error_app2 E; try lia.
  rw (_ : #|defs| + q - #|defs| = q); try lia.
  by rw nth_error_app1 //; exact: nth_error_Some_length Hw0. }
exact: (proj1 (back_sl (off:=0) (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs n)) ρ ty Hnw W md (comp_env_cofix_type #|defs|) 0
  [Kstop] tcode st1 st2 FVT 0 s1 R (wle_refl W) Hmo (wf_cofix_type _ _ _ _ _ _ _ Hwf Hd) Ec Ok1 Hpre Hfuns
  (cenv_ok_cofix_type _) Hm1 Henv Hσ ltac:(rw /=; lia) (tail_ret_none [Kstop] 0 erefl)
  (shape_none [Kstop] R erefl) (fin_star _ _ _ _ _ Hn Hs1).
Qed.

Lemma cofixtype_back_accu_ok md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc rest σ :
  cofix_code ge c gd lpos md defs lbls tcs FVT -> mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) ->
     exists v w, nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ vrel v w) ->
  univ_fv ge ρ FVT fvs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs j = Some tc -> ~ wrong sl ρ ty ->
  store_inv W σ ->
  VMC.Refine.Sim.accu_ok c gd (fixtype_state tc (cofix_clos lpos #|defs| l0 fvs tcs lb) rest σ).
Proof.
move=> H1 Hmo H2 H3 Huf H4 H5 Hnw Hσ.
apply: accu_ok_of_not_bad => s Hs Hb.
have [v Hv] := cofixtype_back md ρ defs i lbls tcs FVT fvs l0 lb j ty bd tc rest σ s H1 Hmo H2 H3 Huf H4 H5 Hnw
  Hσ Hs (SimBack.final_bad _ _ _ Hb).
have [W' [s' [_ [Hs' [Hh _]]]]] := ReentryFix.cofixtype_reentry_gs (UB := UB) (GG := GG) ge c gd lpos ak sl G W Hcs md ρ defs
  i lbls tcs FVT fvs l0 lb j ty bd tc v rest σ H1 Hmo H2 H3 Huf H4 H5 Hv Hσ.
exact: not_bad_of_dyn _ _ _ _ (Dyn.gstar_halt_dyn _ _ _ _ Hs' Hh) Hs Hb.
Qed.

End FixBack.

(** ** The words of a block of fixpoints *)

Section Words.
Import -(coercions) stdpp.base stdpp.list.
Variables (acc : Z) (fw : nat -> Model.word).

Lemma repr_cps_pos ps cs : Forall2 (Repr.repr_cp acc) (map Values.Cpos ps) cs -> cs = ps.
Proof.
elim: ps cs => [|p ps IH] cs H; first by inversion H.
by inversion H as [|? c ? cs' Hc Hcs]; subst; rw (IH _ Hcs) Hc.
Qed.

Lemma repr_cps_map tcs' tcs :
  Forall2 (Repr.repr_cp acc) tcs' tcs ->
  (forall j, j < length tcs' -> exists p, nth_error tcs' j = Some (Values.Cpos p)) ->
  tcs' = map Values.Cpos tcs.
Proof.
elim=> [|cp c tcs1 tcs2 Hc _ IH] //= Hp.
have [p Ep] := Hp 0 ltac:(lia); case: Ep => Ep; subst cp.
move: Hc => /= ->; congr (_ :: _); apply: IH => j Hj.
exact: (Hp (S j) ltac:(rw /=; lia)).
Qed.

(** A value whose foreign words are not code pointers is not represented
    by a code pointer. *)
Lemma repr_not_code m h v w c :
  (forall key c, fw key <> Model.WCode c) -> Repr.repr_val acc fw m h v w -> w <> Model.WCode c.
Proof.
move=> Hfw H E; subst w; inversion H.
- by apply: Hfw; eassumption.
- by match goal with E : Model.ptr_word _ _ = _ |- _ => move: E end; rw /Model.ptr_word; case_bool_decide.
Qed.

Lemma reprs_not_code m h vs ws a c :
  (forall key c, fw key <> Model.WCode c) -> Forall2 (Repr.repr_val acc fw m h) vs ws ->
  ws !! a <> Some (Model.WCode c).
Proof.
move=> Hfw Hvs Ha.
have [v [_ Hv]] := Forall2_lookup_r _ _ _ _ _ Hvs Ha.
exact: repr_not_code Hfw Hv erefl.
Qed.

Lemma repr_cps_self ps : Forall2 (Repr.repr_cp acc) (map Values.Cpos ps) ps.
Proof. by elim: ps => [|p ps IH] /=; constructor. Qed.

(** ** The copy of [mk_fix_body] *)

(** Replacing the code pointer of a function of a block. *)
Lemma rec_funs_insert l ws j x :
  (j < length l)%nat ->
  <[(3 * j)%nat := Model.WCode x]> (Model.rec_funs l ++ ws) = Model.rec_funs (<[j := x]> l) ++ ws.
Proof.
move=> Hj; apply: list_eq => a.
have Hlen : length (Model.rec_funs l) = (3 * length l - 1)%nat by rw Model.length_rec_funs.
have Hlen' : length (Model.rec_funs (<[j := x]> l)) = (3 * length l - 1)%nat.
  by rw Model.length_rec_funs length_insert.
case: (Nat.eq_dec a (3 * j)) => [->|Ha].
- rw list_lookup_insert_eq; last by rw length_app; lia.
  rw lookup_app_l; last lia.
  rw Model.rec_funs_lookup length_insert; last lia.
  rw /Model.rec_word (_ : (3 * j) mod 3 = 0)%nat; last by rw Nat.mul_comm Nat.Div0.mod_mul.
  rw (_ : (3 * j) / 3 = j)%nat; last by rw Nat.mul_comm Nat.div_mul.
  by rw list_lookup_total_insert_eq.
- rw list_lookup_insert_ne; last lia.
  case: (Nat.lt_ge_cases a (3 * length l - 1)) => Hal.
  + rw !lookup_app_l; [|lia|lia].
    rw !Model.rec_funs_lookup ?length_insert; [|lia|lia].
    rw /Model.rec_word; case E: (a mod 3)%nat => [|[|m]] //.
    rw list_lookup_total_insert_ne //.
    move=> Ej; apply: Ha.
    have := Nat.div_mod_eq a 3; rw E; lia.
  + rw !lookup_app_r; [|lia|lia].
    by rw Hlen Hlen'.
Qed.

Lemma set_codes_rec_funs_gen ws : forall ps j l,
  (j + length ps = length l)%nat ->
  set_codes j ps (Model.rec_funs l ++ ws) = Model.rec_funs (take j l ++ ps) ++ ws.
Proof.
elim=> [|p ps IH] j l Hl /=.
- by move: Hl => /= Hl; rw app_nil_r firstn_all2 //; lia.
- move: Hl => /= Hl; rw rec_funs_insert; last lia.
  rw IH; last by rw length_insert /=; lia.
  congr (Model.rec_funs _ ++ _).
  rw (take_S_r _ j p); last by rw list_lookup_insert_eq //; lia.
  by rw take_insert_ge // -app_assoc.
Qed.

Lemma set_codes_rec_funs ps cs ws :
  length ps = length cs -> set_codes 0 ps (Model.rec_funs cs ++ ws) = Model.rec_funs ps ++ ws.
Proof. by move=> Hl; rw set_codes_rec_funs_gen. Qed.

End Words.

(** ** Reading a block of fixpoints *)

Section Fix.
Import -(coercions) stdpp.base stdpp.list.
Variables (ge : glob_env) (D : odec).
(** The table of compiled constant bodies. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.
#[local] Abbreviation wrong := (wrong G).
#[local] Abbreviation eval_sl := (eval_sl G).

(** F1: the block [read_fix] reads from a word related to [Vfix ρ defs i []]
    ([Sim.vr_fix]): its functions, type vector and info word, and the
    data of [vr_fix]. *)
Lemma read_fix_reads (R : rside) sl X h f ρ defs i b i' fs cs tcs inf :
  (forall key c, rs_fw R key <> Model.WCode c) ->
  rreads ge R sl X h f (Vfix ρ defs i []) -> read_fix h f b i' fs cs tcs inf ->
  i' = i /\ length tcs = #|defs| /\ inf = (3 * Z.of_nat #|defs| - 1)%Z /\
  exists md lbls FVT fvs ws,
    fix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls
      (map Values.Cpos tcs) FVT /\
    mode_ok md ρ /\ wf_lamM md #|ρ| (Lfix i defs) /\
    (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
       nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) /\
    univ_fv ge ρ FVT fvs /\
    cs = map (prog_lpos ge (rs_lam R)) lbls /\ fs = Model.rec_funs cs ++ ws /\
    Forall2 (rrepr R X h) (fvs ++ [Values.Vcodes (map Values.Cpos tcs)]) ws /\
    Repr.not_cell (sn_m X) b.
Proof.
move=> Hfw [x [Hx Hv]] Hrf.
move: Hv; rw /rs_vrel => Hv; inversion Hv as [| | | | |md ? ? ? lbls FVT ? tcs0 Hfc Hmo Hwf HFV Huf| | | | | | |]; subst => //.
have Hi := wf_fix_init _ _ _ Hwf.
have Hlen : #|lbls| = #|defs| := proj1 Hfc.
move: Hx; rw /rrepr /fixv => Hx.
inversion Hx as [| | | | | | |cps env i0 b0 cs0 ws Hb0 Hcps Hws Hi0 Hl0 Hnc0| | | | | ]; subst.
have Ecs0 := repr_cps_pos _ _ _ Hcps; subst cs0.
destruct Hrf as [b1 i1 fs1 tv tcs1 cs1 inf1 Hfp Hb Hlast Htv Hinf Hlc Hcs].
have [Eb Ei] : b1 = b0 /\ i1 = i.
{ move: Hfp; rw /Model.ptr_word; case_bool_decide as E0 => Hfp; inversion Hfp; subst.
  - by split => //; lia.
  - split => //; rw Z.mul_comm Z_div_mult; lia. }
subst b1 i1.
rw Hb0 in Hb; case: Hb => Efs; subst fs1.
(* the type vector *)
have [ws1 [ws2 [Hws1 [Hws2 Ews]]]] := List.Forall2_app_inv_l _ _ Hws; subst ws.
inversion Hws2 as [|? wt ? ? Hwt Hnil]; subst; inversion Hnil; subst.
inversion Hwt as [| | | | | | | |? bt cst Hbt Hcst _| | | | ]; subst.
move: Hlast; rw app_assoc last_snoc => -[Etv]; subst tv.
rw Hbt in Htv; case: Htv => /Model.fmap_code_inj Ecst; subst cst.
have Hlt0 : length tcs0 = length tcs1 by apply: Forall2_length Hcst.
have Htc0 : forall j, j < #|defs| -> exists p, nth_error tcs0 j = Some (Values.Cpos p).
{ move=> j Hj; case Ed: (nth_error defs j) => [d|]; last by move/nth_error_None: Ed; lia.
  have [tl [_ [_ [_ [_ [Htl _]]]]]] := (proj2 (proj2 (proj2 Hfc))) _ _ Ed.
  by eexists; exact: Htl. }
have Hge : #|defs| <= length tcs0.
{ case: (Nat.le_gt_cases #|defs| (length tcs0)) => // Hlt.
  have [p Ep] := Htc0 _ Hlt.
  by move: Ep; rw (proj2 (nth_error_None _ _)) // ; lia. }
have Hrl := Model.length_rec_funs (map (prog_lpos ge (rs_lam R)) lbls); rw length_map Hlen in Hrl.
have Hle : length tcs1 <= #|defs|.
{ case: (Nat.le_gt_cases (length tcs1) #|defs|) => // Hlt.
  have [c Ec] : is_Some (cs1 !! #|defs|) by apply: lookup_lt_is_Some_2; lia.
  have := Hcs _ _ Ec.
  rw lookup_app_r; last lia.
  have -> : (3 * #|defs| - length (Model.rec_funs (map (prog_lpos ge (rs_lam R)) lbls)) = 1)%nat by lia.
  by move=> E; exfalso; exact: reprs_not_code Hfw Hws E. }
have Hntc : length tcs1 = #|defs| by lia.
have Etcs0 : tcs0 = map Values.Cpos tcs1.
{ apply: repr_cps_map Hcst _ => j Hj; apply: Htc0; lia. }
subst tcs0.
(* the info word *)
have Einf : inf1 = (3 * Z.of_nat #|defs| - 1)%Z.
{ have := Model.rec_funs_info (map (prog_lpos ge (rs_lam R)) lbls) (ws1 ++ [Model.WPtr bt]) 0 ltac:(rw length_map; lia).
  rw /= in Hinf; rw Hinf length_map Hlen => -[->]; lia. }
(* the code pointers *)
have Ecs : cs1 = map (prog_lpos ge (rs_lam R)) lbls.
{ apply: list_eq => j.
  case: (Nat.lt_ge_cases j #|defs|) => Hj.
  - have [c Ec] : is_Some (cs1 !! j) by apply: lookup_lt_is_Some_2; lia.
    have := Hcs _ _ Ec.
    rw Model.rec_funs_code; last by rw length_map; lia.
    move=> -[Ec']; rw Ec -Ec'.
    by rw list_lookup_lookup_total_lt // length_map; lia.
  - by rw !lookup_ge_None_2 // ?length_map; lia. }
subst cs1.
split => //; split => //; split => //.
exists md, lbls, FVT, fvs, (ws1 ++ [Model.WPtr bt]); do 6 (split => //).
by rw -app_assoc; do 2 (split => //).
Qed.

(** The block of a fixpoint read by [read_fix] represents the function
    [#|defs| - 1] of the block ([fix_env], the environment of
    [Vm.reduce_fix]) at [ptr_word b (inf - 2)]. *)
Lemma read_fix_env (R : rside) sl X h f ρ defs i b i' fs cs tcs inf :
  (forall key c, rs_fw R key <> Model.WCode c) ->
  rreads ge R sl X h f (Vfix ρ defs i []) -> read_fix h f b i' fs cs tcs inf ->
  exists md lbls FVT fvs,
    fix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls
      (map Values.Cpos tcs) FVT /\
    mode_ok md ρ /\ wf_lamM md #|ρ| (Lfix i defs) /\
    (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
       nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) /\
    univ_fv ge ρ FVT fvs /\
    rrepr R X h (fixv (prog_lpos ge (rs_lam R)) lbls fvs (map Values.Cpos tcs) (#|defs| - 1))
      (Model.ptr_word b (inf - 2)).
Proof.
move=> Hfw Hrd Hrf.
have [_ [Hntc [Einf [md [lbls [FVT [fvs [ws [Hfc [Hmo [Hwf [HFV [Huf [Ecs [Efs [Hws Hnc]]]]]]]]]]]]]]]] :=
  read_fix_reads R sl X h f ρ defs i b i' fs cs tcs inf Hfw Hrd Hrf.
exists md, lbls, FVT, fvs; do 5 (split => //).
have Hi := wf_fix_init _ _ _ Hwf.
have Hlen : #|lbls| = #|defs| := proj1 Hfc.
have -> : (inf - 2 = 3 * Z.of_nat (#|defs| - 1))%Z by lia.
inversion Hrf as [? ? ? ? ? ? ? _ Hb]; subst.
apply: Repr.RInfix; first exact: Hb.
- exact: repr_cps_self.
- exact: Hws.
- by rw !length_map; lia.
- rw !length_map Hlen. exact: wf_fix_size _ _ _ Hwf.
- exact: Hnc.
Qed.

(** F3: a run of the type of the function [j] ([Vm.reduce_fix]) that
    reaches STOP returns a word that reads as the L1 type, if the type
    does not go wrong. *)
Lemma fix_type_run (R : rside) sl X h f ρ defs i b i' fs cs tcs inf j d tc h1 r :
  (forall key c, rs_fw R key <> Model.WCode c) ->
  side_ok ge D G R -> rreads ge R sl X h f (Vfix ρ defs i []) -> rsnap ge G R sl X h ->
  read_fix h f b i' fs cs tcs inf ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc ->
  run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) h1 r -> ~ wrong sl ρ (lf_type d) ->
  exists vt, eval_sl sl ρ (lf_type d) vt /\ rpost ge G R sl X h1 r vt.
Proof.
move=> Hfw Hok Hrd Hs Hrf Hd Htc [σ1 [Hrun [Hfin Eh]]] Hnw; subst h1.
have [md [lbls [FVT [fvs [Hfc [Hmo [Hwf [HFV [Huf He]]]]]]]]] :=
  read_fix_env R sl X h f ρ defs i b i' fs cs tcs inf Hfw Hrd Hrf.
have Htc' : nth_error (map Values.Cpos tcs) j = Some (Values.Cpos tc) by rw nth_error_map Htc.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X)
    (fixtype_st tc (Model.ptr_word b (inf - 2)) h)
    (fixtype_state (Values.Cpos tc)
       (fixv (prog_lpos ge (rs_lam R)) lbls fvs (map Values.Cpos tcs) (#|defs| - 1)) [] (sn_sto X)).
{ constructor => /=.
  - by [].
  - by [].
  - exact: Repr.RInt.
  - exact: He.
  - by [].
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hs. }
have Hcs := rsnap_consts ge G R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have Hacc := fixtype_back_accu_ok (UB := UB) (GG := GG) ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R))
  (rs_ak R) sl G (sn_W X) Hcs md ρ defs i lbls _ FVT fvs j d _ [] (sn_sto X) Hfc Hmo Hwf HFV Huf Hd Htc' Hnw
  Hsto.
have [s' [Hs' Hf]] := run_final ge D G R X _ _ _ _ Hok Hload (si_gd _ _ _ _ _ _ _ _ _ _ Hs) Hrun
  Hfin Hacc.
have [vt Hev] := fixtype_back ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R))
  (rs_ak R) sl G (sn_W X) Hcs md ρ defs i lbls _ FVT fvs j d _ [] (sn_sto X) s' Hfc Hmo Hwf HFV Huf Hd Htc' Hnw
  Hsto Hs' Hf.
have [X' [w [HW [Hs1 [Hw Hvw]]]]] := fixtype_reentry_l3 ge (rs_ak R) (rs_acc R) (rs_fw R) G
  (so_const_gd _ _ _ _ Hok) sl (rs_lam R) (rs_gdp R) X md ρ defs i lbls _ FVT fvs j d _ vt []
  (fixtype_st tc (Model.ptr_word b (inf - 2)) h) _ r Hs Hfc Hmo Hwf HFV Huf Hd Htc' Hev
  (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok) Hload Hrun Hfin.
by exists vt; split => //; exists X'; split => //; split => //; exists w.
Qed.

(** The type vector of a block of cofixpoints ([read_cofix]) from the
    closure [cf] of a body ([Sim.cofix_clos]): its code pointers are those
    of the L2 type vector, the type of each cofixpoint at its position. *)
Lemma read_cofix_types (R : rside) X h cf n l0 fvs tcs lb fs tcs3 cfs :
  rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) n l0 fvs tcs lb) cf ->
  read_cofix (rs_side ge R) h cf fs tcs3 cfs ->
  Forall2 (Repr.repr_cp (rs_acc R)) tcs tcs3 /\
  exists b ws, cf = Model.WPtr b /\ fs = Model.WCode (prog_lpos ge (rs_lam R) lb) ::
      Model.WInt Values.closure_info :: ws /\
    Forall2 (rrepr R X h) (map Values.Vref (seq l0 n) ++ fvs ++ [Values.Vcodes tcs]) ws.
Proof.
move=> Hx Hrc; rw /rrepr /cofix_clos in Hx.
inversion Hx as [| | |? ? ? b c ws Hb Hc Hws Hnc| | | | | | | | | ]; subst.
destruct Hrc as [b' fs tv tcs3 cfs Eb Hb' Hlast Htv Hlc Hcfs].
case: Eb => ?; subst b'.
rw Hb in Hb'; case: Hb' => Efs; subst fs.
move: Hc => /= Hc; subst c.
split; last by exists b, ws.
have [ws1 [ws2 [Hws1 [Hws2 Ews]]]] := List.Forall2_app_inv_l _ _ Hws; subst ws.
have [ws3 [ws4 [Hws3 [Hws4 Ews]]]] := List.Forall2_app_inv_l _ _ Hws2; subst ws2.
inversion Hws4 as [|? wt ? ? Hwt Hnil]; subst; inversion Hnil; subst.
inversion Hwt as [| | | | | | | |? bt cst Hbt Hcst _| | | | ]; subst.
move: Hlast; rw app_assoc !app_comm_cons last_snoc => -[Etv]; subst tv.
by rw Hbt in Htv; case: Htv => /Model.fmap_code_inj <-.
Qed.

(** F3 for cofixpoints: a run of the type of the cofixpoint [j]
    ([Vm.reduce_cofix], in the closure [cf] of a body of the block) that
    reaches STOP returns a word that reads as the L1 type, if the type
    does not go wrong ([cofixtype_back]). *)
Lemma cofix_type_run (R : rside) sl X h cf md ρ defs i lbls tcs FVT fvs l0 lb fs tcs3 cfs j ty bd tc
    h1 r :
  side_ok ge D G R -> rsnap ge G R sl X h ->
  cofix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls tcs FVT ->
  mode_ok md ρ -> wf_lamM md #|ρ| (Lcofix i defs) ->
  (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
     nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) ->
  univ_fv ge ρ FVT fvs ->
  rrepr R X h (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) cf ->
  read_cofix (rs_side ge R) h cf fs tcs3 cfs ->
  nth_error defs j = Some (ty, bd) -> nth_error tcs3 j = Some tc ->
  run3 (rs_side ge R) (fixtype_st tc cf h) h1 r -> ~ wrong sl ρ ty ->
  exists vt, eval_sl sl ρ ty vt /\ rpost ge G R sl X h1 r vt.
Proof.
move=> Hok Hs Hcc Hmo Hwf HFV Huf Hx Hrc Hd Htc [σ1 [Hrun [Hfin Eh]]] Hnw; subst h1.
have [Htcs _] := read_cofix_types R X h cf #|defs| l0 fvs tcs lb fs tcs3 cfs Hx Hrc.
have Htc' : nth_error tcs j = Some (Values.Cpos tc).
{ have [_ [_ [_ Htys]]] := Hcc.
  have [tl [_ [_ [_ [_ [Etl _]]]]]] := Htys _ _ _ Hd.
  have [c3 [Ec3 Hrc3]] := Forall2_nth_error_Some _ _ Htcs Etl.
  by move: Hrc3 => /=; rw Htc in Ec3; case: Ec3 => -> ->. }
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X) (fixtype_st tc cf h)
    (fixtype_state (Values.Cpos tc) (cofix_clos (prog_lpos ge (rs_lam R)) #|defs| l0 fvs tcs lb) []
       (sn_sto X)).
{ constructor => /=.
  - by [].
  - by [].
  - exact: Repr.RInt.
  - exact: Hx.
  - by [].
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hs. }
have Hcs := rsnap_consts ge G R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have Hacc := cofixtype_back_accu_ok (UB := UB) (GG := GG) ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R))
  (rs_ak R) sl G (sn_W X) Hcs md ρ defs i lbls tcs FVT fvs l0 lb j ty bd _ [] (sn_sto X) Hcc Hmo Hwf HFV Huf Hd
  Htc' Hnw Hsto.
have [s' [Hs' Hf]] := run_final ge D G R X _ _ _ _ Hok Hload (si_gd _ _ _ _ _ _ _ _ _ _ Hs) Hrun
  Hfin Hacc.
have [vt Hev] := cofixtype_back ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R))
  (rs_ak R) sl G (sn_W X) Hcs md ρ defs i lbls tcs FVT fvs l0 lb j ty bd _ [] (sn_sto X) s' Hcc Hmo Hwf HFV
  Huf Hd Htc' Hnw Hsto Hs' Hf.
have [X' [w [HW [Hs1 [Hw Hvw]]]]] := cofixtype_reentry_l3 ge (rs_ak R) (rs_acc R) (rs_fw R) G
  (so_const_gd _ _ _ _ Hok) sl (rs_lam R) (rs_gdp R) X md ρ defs i lbls tcs FVT fvs l0 lb j ty bd _ vt []
  (fixtype_st tc cf h) _ r Hs Hcc Hmo Hwf HFV Huf Hd Htc' Hev (so_acc _ _ _ _ Hok) (so_int32 _ _ _ _ Hok)
  Hload Hrun Hfin.
by exists vt; split => //; exists X'; split => //; split => //; exists w.
Qed.

(** A block whose field 0 is a code pointer to an instruction other than
    ACCUMULATE is not a cell ([Repr.store_inv]: the block of a cell starts
    with the [accumulate] code). *)
Lemma rsnap_not_cell_field0 (R : rside) sl X h b t fs c o :
  side_ok ge D G R -> rsnap ge G R sl X h -> base.lookup b h = Some (Model.Block t fs) ->
  fs !! 0%nat = Some (Model.WCode c) -> Machine.fetch (rs_prog ge R) c = Some (op o) ->
  o <> ACCUMULATE -> Repr.not_cell (sn_m X) b.
Proof.
move=> Hok Hs Hb Hf0 Hf Ho l Hl; case: (si_cells _ _ _ _ _ _ _ _ _ _ Hs) => _ Hcell.
have [cl [wa [ws [_ [Hb' _]]]]] := Hcell l b Hl.
move: Hb'; rw Hb => -[_ Efs]; subst fs.
case: Hf0 => Ec; subst c.
have := so_acc _ _ _ _ Hok; rw /prog_acc operand_fetch Hf => -[E].
by apply: Ho; apply: op_inj.
Qed.

(** F4: [mk_fix_body]'s bodies: in the heap of the copy, each body of
    arity 0 has closure arity 0, and each other body reads, with the
    functions of the copy as the slots [k .. k + #|defs| - 1], as the body
    of [Conv.fix_bodies k ρ defs]. *)
Lemma fix_bodies_read (R : rside) sl X h f ρ defs i b i' fs cs tcs inf k h' bs :
  (forall key c, rs_fw R key <> Model.WCode c) ->
  side_ok ge D G R -> rreads ge R sl X h f (Vfix ρ defs i []) -> rsnap ge G R sl X h ->
  read_fix h f b i' fs cs tcs inf ->
  mk_fix_body3 (rs_side ge R) h k fs cs inf h' bs ->
  rsnap ge G R sl X h' /\ length bs = #|defs| /\
  forall j d ids b0 w, nth_error defs j = Some d -> decompose_Llam (lf_body d) = (ids, b0) ->
    nth_error bs j = Some w ->
    (#|ids| = 0 -> closure_arity3 (rs_side ge R) h' w = Some 0%Z) /\
    (0 < #|ids| ->
       rreads ge R (slots_fix sl k #|defs|) X h' w (fix_body_val (List.rev (Conv.fresh k #|defs|) ++ ρ) d)).
Proof.
move=> Hfw Hok Hrd Hs Hrf Hmk.
have [_ [Hntc [Einf [md [lbls [FVT [fvs [ws [Hfc [Hmo [Hwf [HFV [Huf [Ecs [Efs [Hws _]]]]]]]]]]]]]]]] :=
  read_fix_reads R sl X h f ρ defs i b i' fs cs tcs inf Hfw Hrd Hrf.
have Hlen : #|lbls| = #|defs| := proj1 Hfc.
have Hlc : length cs = #|defs| by rw Ecs length_map.
have Hi := wf_fix_init _ _ _ Hwf.
destruct Hmk as [h0 ps b' bs Hsub Hlps Hps Hb' Hlbs Hbs].
subst fs.
rw set_codes_rec_funs in Hb'; last done.
have Hs0 : rsnap ge G R sl X h0 by apply: rsnap_weaken Hsub Hs.
split; first exact: Hs0.
split; first lia.
move=> j d ids b0 w Hd Hdec Hw.
have Hj : j < #|defs| by apply/nth_error_Some; rw Hd.
have [ids' [b1 [l [st [body [st' [mx [Hd' [Hl [_ [_ [_ [_ [q0 Hpl]]]]]]]]]]]]]] :=
  (proj1 (proj2 (proj2 Hfc))) _ _ Hd.
rw Hdec in Hd'; case: Hd' => ? ?; subst ids' b1.
have Hcj : cs !! j = Some (prog_lpos ge (rs_lam R) l) by rw -StdppLists.nth_error_lookup Ecs nth_error_map Hl.
have [bj [Ew Hbj]] := Hbs _ _ _ Hcj ltac:(by rw -StdppLists.nth_error_lookup).
subst w.
split.
- (* arity 0: GRAB after the RESTART at [l + 2] *)
  move=> H0.
  have [HR [HGG Ha]] := add_grabrec_words' _ _ _ _ _ _ _ _ _ Hpl ltac:(by rw H0).
  have HR' : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 2) Opcodes.RESTART = true
    by apply/is_op_fetch.
  have HGG' : is_op (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 3) Opcodes.GRAB = true
    by apply/is_op_fetch.
  have E1 : (prog_lpos ge (rs_lam R) l + 2 + 1 = prog_lpos ge (rs_lam R) l + 3)%Z by lia.
  have E2 : (prog_lpos ge (rs_lam R) l + 2 + 2 = prog_lpos ge (rs_lam R) l + 4)%Z by lia.
  rw /closure_arity3 /closure_of Hbj bool_decide_true //= /closure_arity HR' E1 HGG' E2.
  by rw operand_fetch Ha H0.
- (* a body: [Sim.vr_fix_body] on the copy *)
  move=> Hpos.
  set sl' := slots_fix sl k #|defs|.
  have Hsl : forall n, sl n -> sl' n by move=> n Hn; left.
  have HFV' : forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
      nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl' (sn_W X) v w.
  { move=> q j0 Hq; have [v0 [w0 [Hv0 [Hw0 Hvw0]]]] := HFV _ _ Hq.
    exists v0, w0; do 2 (split => //); exact: (vrel_mono _ _ _ _ _ _ _ Hsl) _ _ _ Hvw0. }
  have Hslots : slots_code (rs_prog ge R) sl' k #|defs| (map Values.Cpos ps).
  { split; first by rw length_map; lia.
    move=> j0 Hj0.
    have [p Ep] : is_Some (ps !! j0) by apply: lookup_lt_is_Some_2; lia.
    exists p, (p + 1)%Z; split; first by rw nth_error_map StdppLists.nth_error_lookup Ep.
    split; first exact: makeaccu_decode (Hps _ _ Ep) erefl.
    split; first by right; lia.
    (* the operand of MAKEACCU is a 32-bit word of the code *)
    have [_ [_ Hop]] := Hps _ _ Ep.
    have := VMC.Refine.Sim.operand_int32 _ (so_int32 _ _ _ _ Hok) _ _ Hop. lia. }
  have [_ Hv] := fix_body_vrel ge (rs_lam R) (rs_ak R) sl' (sn_W X) md ρ defs i lbls FVT fvs _ j d ids b0 l k _
    Hfc Hmo Hwf HFV' Huf Hd Hdec Hl Hpos Hslots.
  (* neither the closure nor the copy is a cell: their codes are RESTART and MAKEACCU *)
  have Hrs : Machine.fetch (rs_prog ge R) (prog_lpos ge (rs_lam R) l + 2) = Some (op RESTART).
  { case E: ((#|ids| =? 1) && (lf_rarg d <? #|ids|)).
    - exact: (add_grabrec_short _ _ _ _ _ _ _ _ _ Hpl E).1.
    - exact: (add_grabrec_words' _ _ _ _ _ _ _ _ _ Hpl ltac:(by rw E)).1. }
  have Hncj : Repr.not_cell (sn_m X) bj.
    by apply: (rsnap_not_cell_field0 R sl X h0 bj _ _ _ RESTART Hok Hs0 Hbj erefl Hrs).
  have [p0 Ep0] : is_Some (ps !! 0) by apply: lookup_lt_is_Some_2; lia.
  have Hncb : Repr.not_cell (sn_m X) b'.
  { apply: (rsnap_not_cell_field0 R sl X h0 b' _ _ p0 MAKEACCU Hok Hs0 Hb' _ _) => //.
    - rw (Model.rec_funs_code ps ws 0); last lia.
      by rw (list_lookup_total_correct _ _ _ Ep0).
    - by have [_ [/is_op_fetch H _]] := Hps _ _ Ep0. }
  eexists; split; last exact: Hv.
  apply: Repr.RClos; [exact: Hbj|by []| |exact: Hncj].
  constructor; last by constructor.
  have -> : (inf - 2 = 3 * Z.of_nat (#|defs| - 1))%Z by lia.
  apply: Repr.RInfix; first exact: Hb'.
  + exact: repr_cps_self.
  + exact: Repr.repr_vals_weaken Hsub Hws.
  + by rw length_map; lia.
  + have := wf_fix_size _ _ _ Hwf. rw length_map; lia.
  + exact: Hncb.
Qed.

End Fix.

(** ** Head normal forms of words read as L1 values

    [whd_val3] (Refine/ConvL3.v, [Vmvalues.whd_val]) on a word that
    represents an L1 value reads as that value ([whd_reads]), with the
    readings of fixpoints ([W3fix], [Z3fix]) and of the functions of
    [mk_fix_body]'s copies ([A3rel]). The only readiness needed is that
    the scrutinees of the stuck matches, fixpoints and projections of an
    accumulator are accumulators, not bare slots ([scrut_ok]): [whd_accu3]
    goes through them. *)

Fixpoint scrut_ok (sl : nat -> Prop) (a : atom) {struct a} : Prop :=
  match a with
  | Aswitch acc _ _ _ _ =>
      ~ slot sl acc /\ (match acc with Vaccu a' _ => scrut_ok sl a' | _ => False end)
  | Afix acc _ _ _ _ =>
      ~ slot sl acc /\ (match acc with Vaccu a' _ => scrut_ok sl a' | _ => False end)
  | Aproj _ acc =>
      ~ slot sl acc /\ (match acc with Vaccu a' _ => scrut_ok sl a' | _ => False end)
  | Arel _ => True
  | Asort _ => True
  | Aind _ => True
  | Aconst _ => True
  end.

(** The kinds of the codes of closures ([rocq_kind_of_closure]). *)
Lemma fetch_kind_fix (prog : Machine.code) l : Machine.fetch prog l = Some (op GRABREC) ->
  kind_of_closure prog l = VCfix /\ is_accumulate prog l = false.
Proof.
move=> Hg; split; last by rw /is_accumulate (is_op_fetch_false _ _ _ ACCUMULATE Hg).
rw /kind_of_closure (is_op_fetch_false _ _ _ GRAB Hg) // (is_op_fetch_false _ _ _ RESTART Hg) //.
by rw (proj2 (is_op_fetch _ _ _) Hg).
Qed.

Lemma fetch_kind_partial (prog : Machine.code) l : Machine.fetch prog (l - 1) = Some (op RESTART) ->
  Machine.fetch prog l = Some (op GRABREC) ->
  kind_of_closure prog (l - 1) = VCfix_partial /\ is_accumulate prog (l - 1) = false.
Proof.
move=> Hr Hg; split; last by rw /is_accumulate (is_op_fetch_false _ _ _ ACCUMULATE Hr).
have E : (l - 1 + 1 = l)%Z by lia.
rw /kind_of_closure (is_op_fetch_false _ _ _ GRAB Hr) // (proj2 (is_op_fetch _ _ _) Hr) E.
by rw (proj2 (is_op_fetch _ _ _) Hg).
Qed.

Lemma fetch_kind_makeaccu (prog : Machine.code) p : Machine.fetch prog p = Some (op MAKEACCU) ->
  kind_of_closure prog p = VCaccu /\ is_accumulate prog p = false.
Proof.
move=> Hm; split; last by rw /is_accumulate (is_op_fetch_false _ _ _ ACCUMULATE Hm).
rw /kind_of_closure (is_op_fetch_false _ _ _ GRAB Hm) // (is_op_fetch_false _ _ _ RESTART Hm) //.
by rw (is_op_fetch_false _ _ _ GRABREC Hm) // (proj2 (is_op_fetch _ _ _) Hm).
Qed.

Lemma fetch_kind_acc (prog : Machine.code) a : Model.operand prog a = Some (op ACCUMULATE) ->
  kind_of_closure prog a = VCfun /\ is_accumulate prog a = true.
Proof.
move=> Ha; have Hf : Machine.fetch prog a = Some (op ACCUMULATE) by rw -operand_fetch.
split; last by apply/is_op_fetch.
rw /kind_of_closure (is_op_fetch_false _ _ _ GRAB Hf) // (is_op_fetch_false _ _ _ RESTART Hf) //.
by rw (is_op_fetch_false _ _ _ GRABREC Hf) // (is_op_fetch_false _ _ _ MAKEACCU Hf).
Qed.

(** The words of [add_grabrec]: GRABREC at the label, and the RESTART
    before it when the body is not of arity 1 with recursive argument 0. *)
Lemma add_grabrec_entry ge c gd lpos r N lbl X q :
  SimEmit.placed ge c gd lpos q (emit_code (add_grabrec r N lbl X)) ->
  Machine.fetch c (lpos lbl) = Some (op GRABREC) /\
  (~~ ((N =? 1) && (r <? N)) -> Machine.fetch c (lpos lbl - 1) = Some (op RESTART)).
Proof.
rw /add_grabrec; case: ifP => H /=.
- by move=> [El [Hg _]]; rw El; split => // /negP.
- move=> [Hr [El [Hg _]]]; rw El; split => //.
  by move=> _; have -> : (q + 1 - 1 = q)%Z by lia.
Qed.

Lemma code_of_ptr h b t c fs c' :
  base.lookup b h = Some (Model.Block t (Model.WCode c :: fs)) ->
  code_of h (Model.WPtr b) = Some c' -> c' = c /\ t = Model.Closure_tag.
Proof. by rw /code_of => ->; case: stdpp.decidable.bool_decide_reflect => // ? [<-]. Qed.

Section Reads.
Variables (ge : glob_env) (D : odec).
(** The table of compiled constant bodies. *)
Variable (G : ctable).
Context {UB : ctable_univs_bounded G}.
Context {GG : ge_global ge}.

Lemma whd_accu3_reads_gen (R : rside) sl X h w stk3 a3 stk3' :
  rsnap ge G R sl X h ->
  whd_accu3 h w stk3 a3 stk3' ->
  forall la args x stk, rrepr R X h x w -> rs_vrel ge R sl (sn_W X) (Vaccu la args) x ->
  (forall cps env j, x <> Values.Vinfix cps env j) -> scrut_ok sl la ->
  Forall2 (zip_reads ge R sl X h) stk3 stk ->
  atom_inst_ok h a3 ->
  atom_reads ge R h a3 (whd_accu la args stk).1 /\
  Forall2 (zip_reads ge R sl X h) stk3' (whd_accu la args stk).2.
Proof.
move=> Hsn; elim=> [b f0 f1 ba args3 s3 p Hb Hba|b f0 f1 ba args3 s3 p Hb Hba
       |b f0 f1 ba args3 s3 p Hb Hba Hnil|b f0 f1 ba args3 s3 p wi Hb Hba Hst
       |b f0 f1 ba args3 s3 a' z a0 s3' Hb Hba _ IH
       |b f0 f1 ba args3 s3 a' bf fc fi f fargs a0 s3' Hb Hba Hbf _ IH
       |b f0 f1 ba args3 s3 np a' a0 s3' Hb Hba _ IH]
  la args x stk Hx Hv Hni Hsc Hs Hok;
  have [wa [Ha [Hwa Hargs]]] := accu_fields ge R sl X h x b la args f0 f1 ba args3 Hx Hv Hni Hb;
  have := atom_shape_of ge R sl X h la wa ba _ _ Ha Hwa Hba;
  have Hp := push_reads ge R sl X h args3 args s3 stk Hargs Hs;
  case: la Hsc Ha {Hv} => [n|acc ci ρ pt brs|s|ind|acc ρ defs i fargs'|n' acc|kn] Hsc Ha //=
    [Ht Hsh] //.
- case: Hsh => [[key [[->] [Hk Hc]]]|[bk [[->] Hbk]]];
    (split; [by [left; exists key|right; exists bk] | exact: Hp]).
- (* a constant: [Aid (ConstKey kn)] *)
  case: Hsh => ->. by split => //; exact: Hp.
- case: Hsh => ->. by split => //; exact: Hp.
- case: Hsh => ->. rw Hnil in Hp.
  move: Hp; rw /push_args; case: (match args with [] => stk | _ :: _ => Zapp args :: stk end) => [|? ?] Hp;
    last by inversion Hp.
  by split => //; exact: Hp.
- (* a sort applied to an instance *)
  case: Hsh => ->. rw Hst in Hp. case: Hok => -[q ws] Hiw.
  move: Hp; rw /push_args; case: (match args with [] => stk | _ :: _ => Zapp args :: stk end) => [|z st] Hp;
    first by inversion Hp.
  inversion Hp as [|? ? ? ? Hz Hn]; subst; inversion Hn; subst; clear Hp Hn.
  case: z Hz => //= vs Hz; inversion Hz as [|? va ? ? Hva Hn']; inversion Hn'; subst.
  have [u [-> Hl]] := rreads_inst ge G R sl X h _ _ _ _ Hsn Hva Hiw.
  split => //=; exists s, u, q, ws; do 3 (split => //).
  by elim: Hl => [|l wl ? ? H _ IH]; constructor => //; exists (sn_m X).
- move: Hsh => [wacc [xz [a1 [z1 [Ez [Hacc [Hwacc [Hxz Hsw]]]]]]]].
  case: Ez => ? ?; subst a1 z1.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + constructor => //=. by exists (Vaccu a'' args''), wacc, xz.
- move: Hsh => [wacc [a1 [bf' [c0 [inf [wf [fa [Efs [Hacc [Hwacc [Hbf' [Hwf Hfa]]]]]]]]]]]].
  case: Efs => ? ?; subst a1 bf'.
  move: Hbf; rw Hbf' => H; injection H => *; subst.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + by constructor.
- (* a projection stuck on an accumulator: the [Z3proj] zipper *)
  move: Hsh => [wacc [a1 [Efs [Hacc Hwacc]]]].
  case: Efs => En ?; subst a1 np.
  move: Hsc => /= [Hns Hsc'].
  destruct acc as [| | |a'' args''| | | |]; try by case: Hsc'.
  apply: (IH a'' args'' wacc) => //.
  + exact: vrel_accu_not_infix ge R sl X _ _ _ Hacc Hns.
  + by constructor.
Qed.

(** A word pointing to an array handle reads as an array, of the
    elements and the default of the handle. *)
Lemma rrepr_handle (R : rside) sl X h x v b d l :
  rsnap ge G R sl X h -> rrepr R X h x (Model.WPtr b) -> rs_vrel ge R sl (sn_W X) v x ->
  base.lookup b h = Some (Model.Block ParrayWords.parray_tag (d :: l)) ->
  exists vs vd xs xd, v = Varr vs vd /\ x = Values.Varray xs xd /\
    Forall2 (rrepr R X h) xs l /\ rrepr R X h xd d /\
    Forall2 (rs_vrel ge R sl (sn_W X)) vs xs /\ rs_vrel ge R sl (sn_W X) vd xd.
Proof using ge G.
move=> Hs; rw /rrepr /rs_vrel => Hx Hv Hb.
inversion Hx; subst.
all: try (match goal with H0 : base.lookup ?b ?h = Some ?x, H1 : base.lookup ?b ?h = Some ?y |- _ =>
  tryif (unify x y) then fail
  else (by move: H0; rw H1 /ParrayWords.parray_tag /Model.Closure_tag /Model.Abstract_tag => -[]) end).
- (* a block: its tag is below 245 *)
  match goal with Hl : base.lookup b h = Some {| Model.blk_tag := ?t |} |- _ =>
    move: Hl; rw Hb => -[Et _]; subst t end.
  inversion Hv; subst.
  match goal with H : block_val _ _ = _ |- _ => move: H end.
  rw /block_val /ParrayWords.parray_tag /last_non_constant_constructor_tag.
  by case: Nat.ltb_spec => ? [] ?; lia.
- (* a foreign word is no value *)
  inversion Hv; subst.
  by match goal with H : block_val _ _ = _ |- _ => move: H end; rw /block_val; case: Nat.ltb.
- (* an infix pointer *)
  match goal with H : Model.ptr_word _ _ = _ |- _ => move: H end.
  rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => // _ [Eb]; subst b0.
  by match goal with H : base.lookup b h = Some {| Model.blk_tag := Model.Closure_tag |} |- _ =>
    move: H; rw Hb /ParrayWords.parray_tag /Model.Closure_tag => -[] end.
- (* a cell: its block is an accumulator *)
  case: (si_cells _ _ _ _ _ _ _ _ _ _ Hs) => _ Hcell.
  match goal with H : base.lookup _ (sn_m X) = Some b |- _ =>
    have [cl [wa [ws [_ [Hb' _]]]]] := Hcell _ _ H end.
  by move: Hb'; rw Hb /ParrayWords.parray_tag /Model.Closure_tag => -[].
- move: Hb; match goal with H : base.lookup b h = Some _ |- _ => rw H => -[<- <-] end.
  inversion Hv as [| | | | | | | | | | | |vs vd ws' w' Hvs Hvd]; subst.
  + by match goal with H : block_val _ _ = _ |- _ => move: H end; rw /block_val; case: Nat.ltb.
  + by exists vs, vd, es, d0.
Qed.

Lemma rreads_handle (R : rside) sl X h w v b d l :
  rsnap ge G R sl X h -> rreads ge R sl X h w v -> w = Model.WPtr b ->
  base.lookup b h = Some (Model.Block ParrayWords.parray_tag (d :: l)) ->
  exists vs vd, v = Varr vs vd /\ Forall2 (rreads ge R sl X h) l vs /\ rreads ge R sl X h d vd.
Proof using ge G.
move=> Hs [x [Hx Hv]] Ew Hb; subst w.
have [vs [vd [xs [xd [-> [_ [Hxs [Hxd [Hvs Hvd]]]]]]]]] := rrepr_handle R sl X h x v b d l Hs Hx Hv Hb.
exists vs, vd; split => //; split; first exact: reads_of ge R sl X h _ _ _ Hvs Hxs.
by exists xd.
Qed.

Lemma whd_val3_reads_arr (R : rside) sl X h w es e d :
  side_ok ge D G R -> rsnap ge G R sl X h -> rreads ge R sl X h w (Varr es e) ->
  whd_val3 (rs_side ge R) h w d -> whd_reads ge R sl X h d (Varr es e).
Proof using ge D G.
move=> Hok Hs Hrd Hw; have [x [Hx Hv]] := Hrd.
move: Hx Hv; rw /rrepr /rs_vrel => Hx Hv.
inversion Hv as [| | | | | | | | | | | |vs vd ws w' Hvs Hvd]; subst.
inversion Hx; subst.
match goal with Hl : base.lookup b h = Some _ |- _ => rename Hl into Hb end.
inversion Hw; subst.
all: try (match goal with H0 : base.lookup ?b ?h = Some ?x, H1 : base.lookup ?b ?h = Some ?y |- _ =>
  tryif (unify x y) then fail
  else (move: H0; rw H1 /ParrayWords.parray_tag /Model.Closure_tag => -[] //) end).
- (* not an OCaml tag *)
  move=> Et; match goal with H : plain_tag _ |- _ => case: H => _ [_ [_ [_ [_ [_]]]]] end.
  by rw Et /ParrayWords.parray_tag; lia.
- match goal with H : code_of _ _ = Some _ |- _ => move: H end.
  rw /code_of Hb. by case: (wd) => //= ?; rw stdpp.decidable.bool_decide_false.
- match goal with H : code_of _ _ = Some _ |- _ => move: H end.
  rw /code_of Hb. by case: (wd) => //= ?; rw stdpp.decidable.bool_decide_false.
- move=> ? ?; subst; exists es, e; split => //.
  match goal with H : base.lookup b h = Some _ |- _ =>
    by have [vs [vd [[-> ->] ?]]] := rreads_handle R sl X h _ _ _ _ _ Hs Hrd erefl H end.
Qed.

Lemma whd_val3_reads_gen (R : rside) sl X h w v d :
  side_ok ge D G R -> rsnap ge G R sl X h -> rreads ge R sl X h w v ->
  (forall la args, v = Vaccu la args -> scrut_ok sl la) -> (forall u, v <> Vuinst u) ->
  whd_val3 (rs_side ge R) h w d -> whd_reads ge R sl X h d v.
Proof.
move=> Hok Hs Hrd Hsc Hni Hw.
have [[l0 [d0 Ed]]|Nd] : (exists l0 d0, d = W3array l0 d0) \/ (forall l0 d0, d <> W3array l0 d0)
  by case: (d) => *; [right..|left; do 2 eexists].
{ (* an array handle *)
  subst d; inversion Hw as [| | | | | | | | | |b1 d1 l1 Hb1]; subst.
  have [vs [vd [-> H]]] := rreads_handle R sl X h _ _ _ _ _ Hs Hrd erefl Hb1.
  by exists vs, vd. }
have [x [Hx Hv]] := Hrd.
have [Kacc Aacc] := fetch_kind_acc _ _ (so_acc _ _ _ _ Hok).
case: v Hv Hsc Hrd Hni => [ρ n b|n|t vs|la args|ρ defs i args|ρ defs i args|?|? ?] Hv Hsc Hrd Hni.
- (* a closure *)
  have [p [info [env Ex]]] := vrel_clos_shape ge R sl X ρ n b x Hv. subst x.
  have [ρ' [n' [b' [Ev [Hn [Hacc [Hk _]]]]]]] := vrel_clos_pos ge R sl X h _ p info env w Hv Hx
    ltac:(by move=> ????).
  move: (Hx); rw /rrepr => Hx'.
  inversion Hx' as [| | |cp info' env' b0 c ws Hb Hc Hws Hncb| | | | | | | | | ]; subst.
  move: Hc => /= ?; subst c.
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
  + by move: Hb1; rw Hb => H; inversion H.
  + by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
  + move: Hb1; rw Hb => H; injection H => *; subst; split; first by eexists; split; eassumption.
    by exists ρ, n, b.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Hacc.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Hk.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Hk.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Hk.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Hacc.
- (* an integer *)
  move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv; subst. inversion Hx; subst.
  inversion Hw; subst => //.
  by eexists.
- (* a block *)
  move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  have Hbnd := Sim.vrel_block_bound _ _ _ _ _ _ _ _ _ _ Hv.
  have [ws [Ex [Hne Hvs]]] := Sim.vrel_block_inv _ _ _ _ _ _ _ _ _ _ Hv; subst x.
  move: Hx; rw /block_val; case: Nat.ltb_spec; rw /last_non_constant_constructor_tag => Ht Hx.
  { inversion Hx as [|t0|t0 fs b0 ws' Hb Hws Hncb| | | | | | | | | | ]; subst.
  + by inversion Hvs; subst.
  + have Hrd' := reads_of ge R sl X h _ _ _ Hvs Hws.
    have Htc : Z.of_nat t <> Model.Closure_tag by rw /Model.Closure_tag; lia.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl));
      subst; try (move: Hb1; rw Hb => -[*]; subst).
    * have -> : t = 0 by lia.
      inversion Hrd' as [|? vd ? vs1 Hd Hrd1]; subst.
      inversion Hrd1 as [|? vc ? vs2 Hc Hrd2]; subst. inversion Hrd2; subst.
      by exists vd, vc.
    * exists t, vs; split => //; split; first by case: Hpt => ? _; lia.
      split => //; split; first by rw /last_non_constant_constructor_tag Nat.min_l //; lia.
      by rw /nest_fields /last_non_constant_constructor_tag (proj2 (Nat.ltb_lt _ _) Ht).
    * by case: Htc.
    * by case: Htc.
    * move: Hc1; rw /code_of Hb; case: (ws') => [|w0 ws1] //; case: w0 => //= c2.
      by rw (stdpp.decidable.bool_decide_false _ Htc).
    * by case: Htc.
    * move: Hc1; rw /code_of Hb; case: (ws') => [|w0 ws1] //; case: w0 => //= c2.
      by rw (stdpp.decidable.bool_decide_false _ Htc).
    * by case: Htc. }
  (* a nested block: tag 245, the tag in field 0 *)
  inversion Hx as [|t0|t0 fs b0 ws' Hb Hws Hncb| | | | | | | | | | ]; subst.
  inversion Hws as [|? w0 ? ws'' Hw0 Hws']; subst.
  inversion Hw0; subst.
  have Hrd' := reads_of ge R sl X h _ _ _ Hvs Hws'.
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl));
    subst; try (by move: Hb1; rw Hb).
  + move: Hb1; rw Hb => -[*]; subst.
    exists t, vs; split => //; split; first lia.
    split => //; split; first by rw /last_non_constant_constructor_tag Nat.min_r //; lia.
    rw /nest_fields /last_non_constant_constructor_tag (proj2 (Nat.ltb_ge _ _) Ht).
    constructor => //.
    exists (Values.Vint (PrimInt.int_of_nat (t - 245))); split; first exact: Repr.RInt.
    exact: Sim.vr_int.
  + by move: Hc1; rw /code_of Hb.
  + by move: Hc1; rw /code_of Hb.
- (* an accumulator *)
  have Hx0 := Hx. move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [| | | |a' args' wa ws Ha Hargs| | | |n0 cps env j p q Hsn Hb31 Hj Hdec| | | |]; subst.
  + move: Hx; rw /Values.accu_of => Hx.
    inversion Hx as [| | |cp info env b0 c ws' Hb Hc Hws Hncb| | | | | | | | | ]; subst.
    move: Hc => /= ?; subst c.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by move: Hb1; rw Hb => H; inversion H.
    * by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Aacc.
    * have H12 := whd_accu3_reads_gen R sl X h _ _ _ _ Hs Hwa la args _ [] Hx0 Hv
        ltac:(by move=> ????) (Hsc _ _ erefl) (Forall2_nil _).
      split; first by eexists; split; eassumption.
      exists la, args, (whd_accu la args []).1, (whd_accu la args []).2.
      by rw -surjective_pairing; split.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Kacc.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
    * (* the atom of an accumulator of the relation is not a cofixpoint atom *)
      move: Hb1; rw Hb => H; injection H => *; subst.
      have [wa' [Ha' [Hwa' _]]] := accu_fields ge R sl X h _ _ la args _ _ _ _ Hx0 Hv
        ltac:(by move=> ????) Hb.
      have := atom_shape_of ge R sl X h la wa' ba1 _ _ Ha' Hwa' Hba1.
      by case: (la) => /= [?|? ? ? ? ?|?|?|? ? ? ? ?|? ?|?] [ET _]; subst t1;
        case: Ht1; rw /Model.Atom_cofix_tag /Model.Atom_cofixevaluated_tag.
  + (* a function slot: its code is MAKEACCU, read as [Aid (RelKey n)] *)
    have [Hf Hfc] := decode_makeaccu _ _ _ _ Hdec.
    have [Km Am] := fetch_kind_makeaccu _ _ Hf.
    have Hop := fetch_count_operand _ _ _ Hfc.
    have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs.
    have Hcode : forall c, code_of h w = Some c -> c = p.
      move=> c Hc; have [cp [Ecp Hcp]] := code_of_repr R X h _ _ _ Hsi Hx0
        ltac:(by move=> ? ? E; discriminate E) Hc.
      move: Ecp; rw /= Hj => -[Ecp]; subst cp; by rw /Repr.repr_cp in Hcp.
    have Hptr : exists b2 k2, w = Model.ptr_word b2 k2.
      by move: Hx0; rw /rrepr => Hx1; inversion Hx1; do 2 eexists.
    have Htag : forall b1 t fs, w = Model.WPtr b1 -> base.lookup b1 h = Some (Model.Block t fs) ->
        t = Model.Closure_tag.
      move=> b1 t fs Ew Hb1; move: Hx0; rw Ew /rrepr => Hx1.
      inversion Hx1 as [| | | | | | |cps' env' j' b cs ws' Hb Hcs Henv Hi Hl31 Hnc E1 E2| | | | | ]; subst.
      move: E2; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => // _ [Eb].
      by move: Hb1; rw -Eb Hb => -[].
    have Hfield0 : forall b0 c fs, w = Model.WPtr b0 ->
        base.lookup b0 h = Some (Model.Block Model.Closure_tag (Model.WCode c :: fs)) -> c = p.
      move=> b0 c fs Ew Hb0; apply: Hcode; rw Ew /code_of Hb0.
      by rw stdpp.decidable.bool_decide_eq_true_2.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by move: (Htag _ _ _ erefl Hb1); rw /Model.Closure_tag.
    * by have Et := Htag _ _ _ erefl Hb1; subst t1; case: Hpt => _ [Hc0 _].
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Km.
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Am.
    * by move: Hk1; rw /rs_side /= (Hcode _ Hc1) Km.
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Km.
    * move: Hn1; rw /rs_side /= (Hcode _ Hc1) Hop => -[<-].
      split; first by eexists; split; eassumption.
      by exists (Arel n0), [], (Arel n0), [].
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Am.
- (* a fixpoint *)
  have Hx0 := Hx. move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs.
  inversion Hv as [| | | | |? ? ? ? lbls FVT fvs tcs Hfc Hmo Hwf HFV Huf
                   |? ? ? ? ? lbls FVT fvs tcs ws dd l Hfc Hmo Hwf HFV Huf Hd Hl Hne Hle Hws| | | | | |]; subst.
  + (* the function [i] of a block: its code is GRABREC *)
    have [d0 [l0 [Hd0 Hl0]]] : exists d l, nth_error defs i = Some d /\ nth_error lbls i = Some l.
      by apply: fix_code_lbl Hfc (wf_fix_init _ _ _ Hwf).
    have [_ [_ [Hall _]]] := Hfc.
    have [ids [b0 [l' [st [body [st' [mx [_ [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd0.
    rw Hl0 in Hl'; case: Hl' => ?; subst l'.
    have [Hg _] := add_grabrec_entry _ _ _ _ _ _ _ _ _ Hpl.
    have [Kf Af] := fetch_kind_fix _ _ Hg.
    have Hcode : forall c, code_of h w = Some c -> c = prog_lpos ge (rs_lam R) l0.
      move=> c Hc; have [cp [Ecp Hcp]] := code_of_repr R X h _ _ _ Hsi Hx0
        ltac:(by move=> ? ? E; discriminate E) Hc.
      move: Ecp; rw /fixv /= !nth_error_map Hl0 => -[Ecp]; subst cp; by rw /Repr.repr_cp in Hcp.
    have Hptr : exists b2 k2, w = Model.ptr_word b2 k2.
      by move: Hx0; rw /rrepr => Hx1; inversion Hx1; do 2 eexists.
    have Htag : forall b1 t fs, w = Model.WPtr b1 -> base.lookup b1 h = Some (Model.Block t fs) ->
        t = Model.Closure_tag.
      move=> b1 t fs Ew Hb1; move: Hx0; rw Ew /rrepr => Hx1.
      inversion Hx1 as [| | | | | | |cps' env' j' b cs ws' Hb Hcs Henv Hi Hl31 Hnc E1 E2| | | | | ]; subst.
      move: E2; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect => // _ [Eb].
      by move: Hb1; rw -Eb Hb => -[].
    have Hfield0 : forall b0 c fs, w = Model.WPtr b0 ->
        base.lookup b0 h = Some (Model.Block Model.Closure_tag (Model.WCode c :: fs)) ->
        c = prog_lpos ge (rs_lam R) l0.
      move=> b1 c fs Ew Hb0; apply: Hcode; rw Ew /code_of Hb0.
      by rw stdpp.decidable.bool_decide_eq_true_2.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by case: Hptr => b2 [k2]; rw /Model.ptr_word; case: stdpp.decidable.bool_decide_reflect.
    * by move: (Htag _ _ _ erefl Hb1); rw /Model.Closure_tag.
    * by have Et := Htag _ _ _ erefl Hb1; subst t1; case: Hpt => _ [Hc0 _].
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Kf.
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Af.
    * split => //; by exists ρ, defs, i, [].
    * by move: Hk1; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Kf.
    * by move: Hk1; rw /rs_side /= (Hcode _ Hc1) Kf.
    * by move: Hia; rw /rs_side /= (Hfield0 _ _ _ erefl Hb1) Af.
  + (* a partial application: the closure of the RESTART before the code *)
    move: Hx; rw /rrepr => Hx.
    inversion Hx as [| | |cp info env b c0 ws0 Hb Hc Hws0 Hncb| | | | | | | | | ]; subst.
    rw /= in Hc; subst c0.
    have [_ [_ [Hall _]]] := Hfc.
    have [ids [b0 [l' [st [body [st' [mx [Hdec [Hl' [_ [_ [_ [_ [q Hpl]]]]]]]]]]]]]] := Hall _ _ Hd.
    rw Hl in Hl'; case: Hl' => ?; subst l'.
    have [Hg Hr] := add_grabrec_entry _ _ _ _ _ _ _ _ _ Hpl.
    have Hr' : Machine.fetch (rs_prog ge R) (prog_lpos ge (rs_lam R) l - 1) = Some (op RESTART).
      apply: Hr; apply/negP => /andP [/Nat.eqb_eq E1 /Nat.ltb_lt E2].
      have : 0 < #|args| by case: (args) Hne => [|? ?] //= _; lia.
      lia.
    have [Kp Ap] := fetch_kind_partial _ _ Hr' Hg.
    inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
    * by move: Hb1; rw Hb => H; inversion H.
    * by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Kp.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Ap.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kp.
    * move: Hb1; rw Hb => H; injection H => *; subst.
      inversion Hws0 as [|? wf ? wargs Hwf0 Hwargs]; subst.
      split; first by exists (Values.Vclos (Values.Cpos (prog_lpos ge (rs_lam R) l - 1)) Values.closure_info
        (fixv (prog_lpos ge (rs_lam R)) lbls fvs tcs i :: ws)); split => //.
      exists ρ, defs, i, args; split => //; split.
      -- eexists; split; [exact: Hwf0|by apply: vr_fix Hfc Hmo Hwf _ Huf].
      -- exact: reads_of ge R sl X h _ _ _ Hws Hwargs.
    * by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kp.
    * by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Ap.
- (* a cofixpoint: the block of its cell ([Repr.store_inv]), read by [wv_cofix] whether it is
     forced or not *)
  move: Hv Hx; rw /rs_vrel /rrepr => Hv Hx.
  inversion Hv as [| | | | | | | | | |l ρ' defs' i' args' Hl| |]; subst.
  inversion Hx as [| | | | | | | | |l' b Hlb| | | ]; subst.
  have [cl0 [wa [ws [Hcl0 [Hb [Hwat Hws]]]]]] :=
    Repr.si_cell _ _ _ _ _ (si_cells _ _ _ _ _ _ _ _ _ _ Hs) _ _ Hlb.
  have [md [cl [lbls [FVT [fvs [tcs [l0 [lb [Hcl [Hargs [_ [_ [_ [_ [_ [_ [_ Hat]]]]]]]]]]]]]]]]] :=
    cell_cofix ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) (rs_ak R) sl G
      (sn_W X) (sn_sto X) l ρ defs i args (si_sto _ _ _ _ _ _ _ _ _ _ Hs) Hl.
  rw Hcl in Hcl0; case: Hcl0 => ?; subst cl0.
  have [bat [tat [wsat [Ewa [Hbat Etat]]]]] : exists bat tat wsat, wa = Model.WPtr bat /\
      base.lookup bat h = Some (Model.Block tat wsat) /\ (tat = 6 \/ tat = 7)%Z.
  { case: Hat => [E|[r [w0 [E _]]]]; rw E in Hwat;
      inversion Hwat as [| |t0 fs0 b0 ws0 Hb0 _ _| | | | | | | | | | ]; subst.
    - by exists b0, Values.atom_cofix_tag, ws0; split => //; split => //; left.
    - by exists b0, Values.atom_cofixevaluated_tag, ws0; split => //; split => //; right. }
  subst wa.
  inversion Hw as [nw|t1 Hpt|b1 d1 c1 Hb1|b1 t1 fs1 Hb1 Hpt|b1 c1 fs1 Hb1 Hia Hk1|b1 c1 fs1 a1 stk1 Hb1 Hia Hwa
                  |w1 c1 Hc1 Hk1|b1 c1 f1 f fargs Hb1 Hk1|w1 c1 n1 Hc1 Hk1 Hn1
                  |b1 c1 f1 ba1 args1 t1 cf1 fa1 Hb1 Hia Hba1 Ht1|b1 da1 la1 Hb1]; try (by subst; case: (Nd _ _ erefl)); subst.
  + by move: Hb1; rw Hb => H; inversion H.
  + by move: Hb1; rw Hb => H; inversion H; subst; case: Hpt => _ [Hc0 _]; exfalso; apply: Hc0.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hia; rw /rs_side /= Aacc.
  + (* [whd_accu] reads no cofixpoint atom *)
    exfalso.
    inversion Hwa as [b2 f0 f2 ba2 args2 stk2 p2 Hb2 Hba2|b2 f0 f2 ba2 args2 stk2 p2 Hb2 Hba2
       |b2 f0 f2 ba2 args2 stk2 p2 Hb2 Hba2 _|b2 f0 f2 ba2 args2 stk2 p2 wi2 Hb2 Hba2 _
       |b2 f0 f2 ba2 args2 stk2 a2 z2 a3 stk3 Hb2 Hba2 _
       |b2 f0 f2 ba2 args2 stk2 a2 bf fc fi f2' fargs a3 stk3 Hb2 Hba2 _ _
       |b2 f0 f2 ba2 args2 stk2 n2 a2 a3 stk3 Hb2 Hba2 _]; subst;
      move: Hb2; rw Hb => -[*]; subst; move: Hba2; rw Hbat => -[Et' _]; subst; lia.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
  + by move: Hb1; rw Hb => H; injection H => *; subst; move: Hk1; rw /rs_side /= Kacc.
  + by have [Ec _] := code_of_ptr _ _ _ _ _ _ Hb Hc1; subst c1; move: Hk1; rw /rs_side /= Kacc.
  + move: Hb1; rw Hb => H; injection H => *; subst.
    split; first exact: Hrd.
    exists ρ, defs, i, args; split => //.
    have Hra := reads_of ge R sl X h _ _ _ Hargs Hws.
    by case: (args1) Hra => [|w0 ws0] Hra /=; [inversion Hra|].
- by case: (Hni _ erefl).
- exact: whd_val3_reads_arr Hok Hs Hrd Hw.
Qed.

End Reads.

End PrimTable.
