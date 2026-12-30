(** * The precondition of the C loop at the re-entries that apply a closure

    The runs of [apply_fresh3] (a function or an η-expansion applied to
    fresh variables: [fun_side_pre], [eta_side_pre], from [apply_pre]) and
    of the types of a block of fixpoints ([fix_types_pre], from
    [fixtype_pre]) start from a state satisfying [run3_pre] when the words
    they start from are [wok] in a heap satisfying [rgood]; their results
    are [wok] in a snapshot of their final heap satisfying [rgood]
    ([rpost_good]). The copies of a block of fixpoints ([mk_fix_body3]),
    whose closures run the MAKEACCU fragments when applied, are [wok]
    ([fix_bodies_good]).

    The readings of the words compared are [rreads_fgn]; the foreign words
    after a run are given by [ForeignKeep.fgn_star] (ConvL3PreRun.v). *)
From Stdlib Require Import List PeanoNat ZArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From VMC.Machine Require Values Machine StackCheck CodeBound Dyn.
From VMC.Machine Require Import Capacity.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile Sim SimProgram.
From VMC.Compile Require StaticSyn Static.
From VMC.Repr Require Model GC.
From VMC.Refine Require Repr SimSwitch SimInt63 Boundary ProgCheck.
From VMC.Refine Require Import ConvL3 ReprGood.
From VMC.Main Require Import Slice Reentry ReentryFix ConvM ConvL3Read ConvL3Reentry ReadyDefs
  ReadyClos ReadyFix ConvL3Back ConvL3Fix ConvL3Typed ConvL3Pre ReentryPre ConvL3PreRun.
From VMC.Refine Require Import ForeignKeep.
From VMC.Machine Require Import Opcodes.
From VMC.Compile Require Import SimEmit SimBack.
From VMC.Main Require Import ReentrySwitch ConvL3Code ReentryBack VrelMono ConvL3Whd.
From VMC.Util Require StdppLists.
From VMC.Lambda Require Import Syntax Eval Conv Denote Ctable CtableSound.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Main Require Import World.
From VMC.Util Require Import Lists.
Import ListNotations.
From VMC.Spec Require Import PrimRed RewRules RewTyping RewPrim RewMeta RewMetaProved.

Section PrimTable.
Context `{PT : prim_table}.

(** ** Readings whose foreign words are inert

    [ConvL3Reentry.fresh_repr], [ConvL3Fix.read_fix_reads],
    [ConvL3Fix.read_fix_env] and [ConvL3Fix.fix_bodies_read] for
    [rreads_fgn]: the readings they build have the foreign words of the
    reading they start from, or the payloads of fresh variables. *)

Lemma rreads_of_fgn ge R sl X h w v : rreads_fgn ge R sl X h w v -> rreads ge R sl X h w v.
Proof. by move=> [x [Hx [Hv _]]]; exists x. Qed.

Section Fgn.
Import -(coercions) stdpp.base stdpp.list.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.

Lemma fresh_repr_fgn (R : rside) sl X h k ws :
  pay_inert D -> side_ok ge D G R -> rsnap ge G R sl X h -> fresh_ok D (rs_side ge R) h k ws ->
  exists xs, Forall2 (rrepr R X h) xs ws /\ Forall2 (rs_vrel ge R sl (sn_W X)) (Conv.fresh k #|ws|) xs /\
    Forall (fgn_inert (rs_fw R) h) xs.
Proof.
move=> Hpay Hok Hs; elim: ws k => [|w ws IH] k /=; first by exists [].
move=> [[b [ba [p [-> [Hb [Hba [Hp Hpok]]]]]]] /IH [xs [Hxs [Hvs Hfs]]]].
have Hin := Hpay _ _ _ Hp Hpok.
have [key [Ep Ek]] := so_rel_fw _ _ _ _ Hok _ _ _ Hp; subst p.
exists (Values.accu_of (Values.atom_id key) [] :: xs); split; [|split].
- constructor => //.
  have Hnb := rel_accu_not_cell _ _ _ _ _ _ _ _ _ Hs Hb Hba.
  have Hnba := rsnap_not_cell_tag _ _ _ _ _ _ _ _ _ Hs Hba ltac:(by []).
  apply: Repr.repr_clos Hb _ _ _ Hnb => //.
  constructor => //.
  apply: Repr.RBlock Hba _ _ Hnba; first by vm_compute.
  constructor => //; apply: Repr.RForeign.
  move: Hpok; rw /rel_payload_ok /Repr.fgn_ok.
  case: (rs_fw R key) => //= bp [bl [Hbl Ht]]; split; first by exists bl.
  by case: bl Hbl Ht => t fs /= Hbl Ht; exact: rsnap_not_cell_tag Hs Hbl Ht.
- constructor => //.
  apply: Sim.vr_accu => //; apply: Sim.ar_rel => // kn Ekn; subst key.
  exact: so_const_norel _ _ _ _ Hok _ _ _ Hp.
- constructor => //.
  by move=> k' /= [<-|[]].
Qed.

Lemma read_fix_reads_fgn (R : rside) sl X h f ρ defs i b i' fs cs tcs inf :
  (forall key c, rs_fw R key <> Model.WCode c) ->
  rreads_fgn ge R sl X h f (Vfix ρ defs i []) -> read_fix h f b i' fs cs tcs inf ->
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
    Repr.not_cell (sn_m X) b /\
    (forall key, In key (flat_map fkeys fvs) -> inert h (rs_fw R key)).
Proof.
move=> Hfw [x [Hx [Hv Hfx]]] Hrf.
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
rw -app_assoc; do 3 (split => //).
move=> key Hk; apply: Hfx => /=; rw !flat_map_app !in_app_iff /=; tauto.
Qed.

Lemma read_fix_env_fgn (R : rside) sl X h f ρ defs i b i' fs cs tcs inf :
  (forall key c, rs_fw R key <> Model.WCode c) ->
  rreads_fgn ge R sl X h f (Vfix ρ defs i []) -> read_fix h f b i' fs cs tcs inf ->
  exists md lbls FVT fvs,
    fix_code ge (rs_prog ge R) (pg_globals (rs_P ge R)) (prog_lpos ge (rs_lam R)) md defs lbls
      (map Values.Cpos tcs) FVT /\
    mode_ok md ρ /\ wf_lamM md #|ρ| (Lfix i defs) /\
    (forall q j, nth_error FVT q = Some (FVrel j) -> exists v w,
       nth_error ρ (j - 1) = Some v /\ nth_error fvs q = Some w /\ rs_vrel ge R sl (sn_W X) v w) /\
    univ_fv ge ρ FVT fvs /\
    rrepr R X h (fixv (prog_lpos ge (rs_lam R)) lbls fvs (map Values.Cpos tcs) (#|defs| - 1))
      (Model.ptr_word b (inf - 2)) /\
    fgn_inert (rs_fw R) h
      (fixv (prog_lpos ge (rs_lam R)) lbls fvs (map Values.Cpos tcs) (#|defs| - 1)).
Proof.
move=> Hfw Hrd Hrf.
have [_ [Hntc [Einf [md [lbls [FVT [fvs [ws [Hfc [Hmo [Hwf [HFV [Huf [Ecs [Efs [Hws [Hnc Hff]]]]]]]]]]]]]]]]] :=
  read_fix_reads_fgn R sl X h f ρ defs i b i' fs cs tcs inf Hfw Hrd Hrf.
exists md, lbls, FVT, fvs; do 5 (split => //).
have Hi := wf_fix_init _ _ _ Hwf.
have Hlen : #|lbls| = #|defs| := proj1 Hfc.
split; last by move=> key Hk; apply: Hff; move: Hk => /=; rw !flat_map_app !in_app_iff /=; tauto.
have -> : (inf - 2 = 3 * Z.of_nat (#|defs| - 1))%Z by lia.
inversion Hrf as [? ? ? ? ? ? ? _ Hb]; subst.
apply: Repr.RInfix; first exact: Hb.
- exact: repr_cps_self.
- exact: Hws.
- by rw !length_map; lia.
- rw !length_map Hlen. exact: wf_fix_size _ _ _ Hwf.
- exact: Hnc.
Qed.

Lemma fix_bodies_read_fgn (R : rside) sl X h f ρ defs i b i' fs cs tcs inf k h' bs :
  (forall key c, rs_fw R key <> Model.WCode c) ->
  side_ok ge D G R -> rreads_fgn ge R sl X h f (Vfix ρ defs i []) -> rsnap ge G R sl X h ->
  read_fix h f b i' fs cs tcs inf ->
  mk_fix_body3 (rs_side ge R) h k fs cs inf h' bs ->
  rsnap ge G R sl X h' /\ length bs = #|defs| /\
  forall j d ids b0 w, nth_error defs j = Some d -> decompose_Llam (lf_body d) = (ids, b0) ->
    nth_error bs j = Some w ->
    (#|ids| = 0 -> closure_arity3 (rs_side ge R) h' w = Some 0%Z) /\
    (0 < #|ids| ->
       rreads_fgn ge R (slots_fix sl k #|defs|) X h' w (fix_body_val (List.rev (Conv.fresh k #|defs|) ++ ρ) d)).
Proof.
move=> Hfw Hok Hrd Hs Hrf Hmk.
have [_ [Hntc [Einf [md [lbls [FVT [fvs [ws [Hfc [Hmo [Hwf [HFV [Huf [Ecs [Efs [Hws [_ Hff]]]]]]]]]]]]]]]]] :=
  read_fix_reads_fgn R sl X h f ρ defs i b i' fs cs tcs inf Hfw Hrd Hrf.
have Hlen : #|lbls| = #|defs| := proj1 Hfc.
have Hlc : length cs = #|defs| by rw Ecs length_map.
have Hi := wf_fix_init _ _ _ Hwf.
destruct Hmk as [h0 ps b' bs Hsub Hhp Hlps Hps Hb' Hlbs Hbs].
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
    by apply: (rsnap_not_cell_field0 ge D G R sl X h0 bj _ _ _ RESTART Hok Hs0 Hbj erefl Hrs).
  have [p0 Ep0] : is_Some (ps !! 0) by apply: lookup_lt_is_Some_2; lia.
  have Hncb : Repr.not_cell (sn_m X) b'.
  { apply: (rsnap_not_cell_field0 ge D G R sl X h0 b' _ _ p0 MAKEACCU Hok Hs0 Hb' _ _) => //.
    - rw (Model.rec_funs_code ps ws 0); last lia.
      by rw (list_lookup_total_correct _ _ _ Ep0).
    - by have [_ [/is_op_fetch H _]] := Hps _ _ Ep0. }
  eexists; split; last split; [|exact: Hv|].
  2: { move=> key Hk; apply: inert_weaken Hsub (Hff _ _); move: Hk => /=.
       rw !flat_map_app !in_app_iff /=; tauto. }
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


End Fgn.

(** [Sim.cofix_cell_apply] for a cell whose atom may be evaluated: the
    memo is that of the saturated prefix of the arguments. *)
Lemma cofix_cell_apply_any ge c gd lpos ak sl G W0 σ ρ defs i args vs cl ws :
  cofix_cellW ge c gd lpos ak sl G W0 σ (Vcofix ρ defs i args) cl ->
  Forall2 (vrelW ge c gd lpos ak sl W0) vs ws ->
  cofix_cellW ge c gd lpos ak sl G W0 σ (Vcofix ρ defs i (args ++ vs))
    (Values.mkCell (Values.cell_atom cl) (Values.cell_args cl ++ ws)).
Proof.
move=> [md [ρ' [defs' [i' [args' [lbls [FVT [fvs [tcs [l0 [lb
  [[<- <- <- <-] [Hfa [Hcc [Hmo [Hwf [HFV [Huf [Hcyc [Hlb [Hat Hbl]]]]]]]]]]]]]]]]]]]]] Hf.
exists md, ρ, defs, i, (args ++ vs), lbls, FVT, fvs, tcs, l0, lb; split => //.
split; first exact: Forall2_app.
do 6 (split => //); split => //; split => //.
case: Hat => [Ha|[r [w [E [Hu Hr]]]]]; first by left.
right; exists r, w; split => //; split => //.
move: Hu => [ρ1 [defs1 [i1 [args1 [ty [bd [ids [b [[<- <- <- <-] [Hd [Hb [Hle Hev]]]]]]]]]]]].
exists ρ, defs, i, (args ++ vs), ty, bd, ids, b; do 3 (split => //).
rw length_app firstn_app; split; first lia.
by rw (_ : #|ids| - #|args| = 0) /=; [rw app_nil_r|lia].
Qed.

Section Run.
Variables (ge : glob_env) (D : odec) (G : ctable).
Context {UB : ctable_univs_bounded G} {GG : ge_global ge}.
Variables (R : rside) (na : nat).
Hypotheses (HR : side_ok ge D G R) (Hpre : pre_ok ge R na).
Hypothesis (Hpay : pay_inert D).

#[local] Abbreviation B := (rs_B ge R).
#[local] Abbreviation prog := (rs_prog ge R).
#[local] Abbreviation gd := (pg_globals (rs_P ge R)).
#[local] Abbreviation fw := (rs_fw R).

Lemma B_lcheck q : B q -> CodeBound.lcheck (rs_Bc ge R) na gd prog q.
Proof. by move=> /andP [Hq _]; exact: pre_lcheck. Qed.

Lemma live_of_store m σ s :
  Repr.repr_state (rs_acc R) fw m σ s -> SimSwitch.repr_gd_n gd (rs_acc R) fw (rs_gdp R) na m (Model.st_heap σ) ->
  (forall v, In v (root_vals s) -> fgn_inert fw (Model.st_heap σ) v) ->
  fgn_store fw m (Model.st_heap σ) (Machine.st_store s) -> fgn_live fw gd (Model.st_heap σ) s.
Proof.
exact: (fgn_live_of_store prog gd (rs_acc R) fw (rs_gdp R) (so_acc _ _ _ _ HR) (so_int32 _ _ _ _ HR)
  (compile_program_tailcall ge (so_const_gd _ _ _ _ HR) _) (na := na)).
Qed.

Lemma rgood_weaken X h h' : stdpp.base.subseteq h h' -> GC.heap_ptrs h' ->
  rgood ge R na X h -> rgood ge R na X h'.
Proof.
move=> Hs Hhp [Hc [Hst [Hfc [Hfg [Hgd _]]]]]; split; first exact: cells_ok_weaken Hs Hc.
split=> //; split.
  move=> l c Hl Hcl; have [Ha Hargs] := Hfc l c Hl Hcl.
  split; first exact: fgn_inert_weaken Hs Ha.
  by move=> y Hy; apply: fgn_inert_weaken Hs (Hargs y Hy).
split; first by elim: Hfg => // v vs Hv _ IH; constructor => //; exact: fgn_inert_weaken Hs Hv.
split; [exact: SimSwitch.repr_gd_weaken Hs Hgd|exact: Hhp].
Qed.

#[local] Abbreviation rpost_good := (rpost_good ge G R na).
#[local] Abbreviation reentry_post_fgn := (reentry_post_fgn ge D G R na HR Hpre).

(** A closure applied to fresh variables. *)
Lemma apply_pre sl X h f vf k m h1 r w :
  rreads_fgn ge R sl X h f vf -> rsnap ge G R sl X h -> rgood ge R na X h -> wok B (sn_m X) h f ->
  apply_fresh3 D (rs_side ge R) h f k m h1 r -> apply_sl G sl vf (fresh k m) w ->
  apply_fresh3_with run3_safe D (rs_side ge R) h f k m h1 r /\ rpost_good sl X h1 r w.
Proof.
move=> [x [Hx [Hvx Hfx]]] Hs Hg Hf Haf Happ.
destruct Haf as [h0 ws c h1 r Hsub Hhp Hfr Hlen Hm Hcl Hrun]; subst m.
have Hs0 := rsnap_weaken ge G _ _ _ _ _ Hsub Hs.
have Hg0 := rgood_weaken _ _ _ Hsub Hhp Hg.
have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs0.
have Hx0 := Repr.repr_val_weaken Hsub Hx.
have [xs [Hxs [Hvs Hfxs]]] := fresh_repr_fgn ge D G _ sl X _ _ _ Hpay HR Hs0 Hfr.
have Exs := Forall2_length Hxs.
have [cp [Ecp Hcp]] := code_of_repr R X h0 x f c Hsi Hx0
  (fun t fs E => vrel_block_tag ge R sl (sn_W X) vf t fs ltac:(by rw -E)) Hcl.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X)
    (apply_st (rs_side ge R) c f ws h0) (apply_state (rs_stop R) x xs [] (sn_sto X)).
{ constructor => /=.
  - by rw /fun_code_of Ecp.
  - apply: Forall2_app; first by apply/Repr.repr_stack_vals.
    by repeat constructor.
  - exact: Hx0.
  - exact: Hx0.
  - by rw Exs; lia.
  - exact: Hsi. }
have Hcs := rsnap_consts ge G R sl X h0 Hs0.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs0.
have [W' [s' [HW [Hst [Hh [Hvw Hsto']]]]]] := apply_reentry_sl (UB := UB) (GG := GG) ge _ _ _
  (rs_ak R) sl G (sn_W X) Hcs vf _ w x xs (rs_stop R) [] (sn_sto X) Happ Hvx Hvs Hsto
  (so_stop _ _ _ _ HR).
have [sf [Hgs Hhf]] := apply_reentry_gs (UB := UB) (GG := GG) ge _ _ _ (rs_ak R) sl G (sn_W X)
  Hcs vf _ w x xs (rs_stop R) [] (sn_sto X) Happ Hvx Hvs Hsto (so_stop _ _ _ _ HR).
have E := halt_unique _ _ _ _ _ Hst Hh (Dyn.gstar_star _ _ _ _ Hgs) Hhf; subst sf.
have Hxsv : forallb (CodeBound.vb B) xs.
{ apply: (forall2_vb B (sn_m X) h0 _ ws);
    last exact: fresh_wok Hpay (po_acc _ _ _ Hpre) (RelationClasses.reflexivity _) Hfr.
  have Hxs' := Hxs.
  elim: Hxs' => [|y wy ys wys Hy _ IH]; constructor=> // Hw.
  exact: wok_wgood Hw _ Hy. }
have Hb := binv_apply_state B (rs_stop R) x xs [] (sn_sto X)
  (wok_wgood _ _ _ _ _ _ (wok_weaken _ _ _ _ _ Hsub Hf) _ Hx0) Hxsv (po_stop _ _ _ Hpre) erefl
  (proj1 (proj2 Hg0)).
have Hfs : fgn_live fw gd h0 (apply_state (rs_stop R) x xs [] (sn_sto X)).
{ have Hfx0 := fgn_inert_weaken _ _ _ _ Hsub Hfx.
  apply: live_of_store Hload (proj1 (proj2 (proj2 (proj2 (proj2 Hg0))))) _ _; last by case: Hg0 => _ [_ [H _]].
  move=> y /=; rw flat_map_app /= => -[<-|[<-|]] //.
  rw in_app_iff => -[|[<-|[]]]; last by move=> ? [].
  elim: Hfxs => //= z zs Hz _ IH [<-|]; [exact: Hz|exact: IH]. }
have [_ [_ [_ [_ [Hgd _]]]]] := Hg0.
have Hpre0 := reentry_pre ge D G R na (sn_m X) (apply_st (rs_side ge R) c f ws h0) _ _ HR Hpre
  Hgd Hhp Hload Hb Hgs Hhf.
split; first by econstructor; eauto; split.
exact: (reentry_post_fgn sl X (apply_st (rs_side ge R) c f ws h0) _ _ W' w h1 r Hs0 Hg0 Hload Hfs
  Hb Hgs Hhf HW Hvw Hsto' Hrun).
Qed.

(** η on a cofixpoint ([Vm.apply_whd] on [Vcofix]): ACCUMULATE copies
    the cell with the fresh variable appended, then STOP. *)
Lemma cofix_app_pre sl X h k w cf o h' r ρ defs i args :
  rreads_fgn ge R sl X h w (Vcofix ρ defs i args) -> rsnap ge G R sl X h -> rgood ge R na X h ->
  wok B (sn_m X) h w ->
  apply_whd3 D (rs_side ge R) h k (W3cofix w cf o) h' r ->
  apply_whd3_with run3_safe D (rs_side ge R) h k (W3cofix w cf o) h' r /\
  rpost_good sl X h' r (Vcofix ρ defs i (args ++ [fresh_var k])).
Proof.
move=> [x [Hx [Hvx Hfx]]] Hs Hg Hf Ha.
have {Ha} Haf : apply_fresh3 D (rs_side ge R) h w k 1 h' r by inversion Ha.
have Haf' := Haf.
destruct Haf' as [h0 ws c h1 r Hsub Hhp Hfr Hlen Hm Hcl Hrun].
have [l [Ex Hl]] := vrel_cofix_inv _ _ _ _ _ _ _ _ _ _ _ _ Hvx; subst x.
case: ws Hfr Hlen Hrun => [|wx [|? ?]] // Hfr _ Hrun.
have Hs0 := rsnap_weaken ge G _ _ _ _ _ Hsub Hs.
have Hg0 := rgood_weaken _ _ _ Hsub Hhp Hg.
have Hsi := si_cells _ _ _ _ _ _ _ _ _ _ Hs0.
have Hx0 := Repr.repr_val_weaken Hsub Hx.
have [xs [Hxs [Hvs Hfxs]]] := fresh_repr_fgn ge D G _ sl X _ _ _ Hpay HR Hs0 Hfr.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs0.
have [cl [Hcl0 Hok]] := store_invW_nth _ _ _ _ _ _ _ _ _ _ _ Hsto Hl.
case: Hok => [Hok|[E _]]; last by [].
case: xs Hxs Hvs Hfxs => [|xf [|? ?]] Hxs Hvs Hfxs; try by inversion Hxs;
  match goal with H : Forall2 _ _ _ |- _ => inversion H end.
have [cp [Ecp Hcp]] := code_of_repr R X h0 (Values.Vref l) w c Hsi Hx0
  (fun t fs E => ltac:(by [])) Hcl.
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X)
    (apply_st (rs_side ge R) c w [wx] h0) (apply_state (rs_stop R) (Values.Vref l) [xf] [] (sn_sto X)).
{ constructor => /=.
  - by move: Ecp Hcp => /= -[<-]; inversion 1.
  - have Hst : Forall2 (Repr.repr_item (rs_acc R) fw (sn_m X) h0) (map Values.SVal [xf]) [wx]
      by apply/Repr.repr_stack_vals.
    by inversion Hst; constructor => //; repeat constructor.
  - exact: Hx0.
  - exact: Hx0.
  - by [].
  - exact: Hsi. }
have Hca : Values.is_cofix_atom (Values.cell_atom cl) = true.
{ case: (Hok) => [md [ρ1 [defs1 [i1 [args1 [lbls [FVT [fvs [tcs [l0 [lb H1]]]]]]]]]]].
  by case: H1 => _ [_ [_ [_ [_ [_ [_ [_ [_ [[->|[r0 [w0 [-> _]]]] _]]]]]]]]]. }
set cl1 := Values.mkCell (Values.cell_atom cl) (Values.cell_args cl ++ [xf]).
set s1 := Machine.mkState (Values.Cpos (rs_stop R)) [] (Values.Vref #|sn_sto X|) val_unit 0
  (sn_sto X ++ [cl1]).
have Hst1 : Machine.step_rel prog gd (apply_state (rs_stop R) (Values.Vref l) [xf] [] (sn_sto X))
    (Machine.Continue s1).
{ apply: Machine.SR_accumulate.
  all: try reflexivity.
  all: try (by rw /= Hcl0).
  by rw /= Hca. }
have Hgs : @Dyn.gstar 0 prog gd (apply_state (rs_stop R) (Values.Vref l) [xf] [] (sn_sto X)) s1.
{ apply: Dyn.gstar_step Hst1 _ (Dyn.gstar_refl _ _ _).
  apply: (Dyn.gdyn_at _ _ _ Machine.Iaccumulate); [by []|by []|rw /Dyn.pending /=; lia]. }
have Hh : Machine.step_rel prog gd s1 (Machine.Halt s1).
{ have [q Hq] := so_stop _ _ _ _ HR.
  exact: (Machine.SR_stop _ _ s1 q Hq). }
set v' := Vcofix ρ defs i (args ++ [fresh_var k]).
set W' := sn_W X ++ [v'].
have HW : wle (sn_W X) W' by exists [v'].
have EWl := store_invW_length _ _ _ _ _ _ _ _ _ Hsto.
have Hvw : rs_vrel ge R sl W' v' (Machine.st_accu s1).
  by apply: vr_cofix; rw /W' /= -EWl nth_error_app2 // Nat.sub_diag.
have Hsto' : store_invW ge prog gd (prog_lpos ge (rs_lam R)) (rs_ak R) sl G W' (Machine.st_store s1).
{ apply: store_invW_app Hsto _; constructor => //; left.
  apply: cofix_cell_apply_any; first exact: cofix_cellW_mono HW (sto_le_app _ _) Hok.
  constructor => //; apply: vrelW_mono HW _; by inversion Hvs. }
have Hxsv : forallb (CodeBound.vb B) [xf].
{ apply: (forall2_vb B (sn_m X) h0 _ [wx]);
    last exact: fresh_wok Hpay (po_acc _ _ _ Hpre) (RelationClasses.reflexivity _) Hfr.
  have Hxs' := Hxs.
  elim: Hxs' => [|y wy ys wys Hy _ IH]; constructor=> // Hw.
  exact: wok_wgood Hw _ Hy. }
have Hb := binv_apply_state B (rs_stop R) (Values.Vref l) [xf] [] (sn_sto X)
  (wok_wgood _ _ _ _ _ _ (wok_weaken _ _ _ _ _ Hsub Hf) _ Hx0) Hxsv (po_stop _ _ _ Hpre) erefl
  (proj1 (proj2 Hg0)).
have Hlv : fgn_live fw gd h0 (apply_state (rs_stop R) (Values.Vref l) [xf] [] (sn_sto X)).
{ have Hfx0 := fgn_inert_weaken _ _ _ _ Hsub Hfx.
  apply: live_of_store Hload (proj1 (proj2 (proj2 (proj2 (proj2 Hg0))))) _ _; last by case: Hg0 => _ [_ [H _]].
  move=> y /=.
  by case=> [<-|[<-|[<-|[<-|[]]]]] //; inversion Hfxs. }
split.
  apply: aw_cofix; econstructor; [exact: Hsub|exact: Hhp|exact: Hfr|by []|exact: Hm|exact: Hcl|split=> //].
  have [_ [_ [_ [_ [Hgd _]]]]] := Hg0.
  exact: (reentry_pre ge D G R na (sn_m X) (apply_st (rs_side ge R) c w [wx] h0) _ _ HR Hpre
    Hgd Hhp Hload Hb Hgs Hh).
exact: (reentry_post_fgn sl X (apply_st (rs_side ge R) c w [wx] h0) _ _ W' v' h1 r Hs0 Hg0 Hload Hlv
  Hb Hgs Hh HW Hvw Hsto' Hrun).
Qed.

(** The type of the function [j] of a block of fixpoints
    ([Vm.reduce_fix]). *)
Lemma fixtype_pre sl X h f ρ defs i b i' fs cs tcs inf j d tc h1 r vt :
  rreads_fgn ge R sl X h f (Vfix ρ defs i []) -> rsnap ge G R sl X h -> rgood ge R na X h ->
  wok B (sn_m X) h f -> read_fix h f b i' fs cs tcs inf ->
  nth_error defs j = Some d -> nth_error tcs j = Some tc -> eval_sl G sl ρ (lf_type d) vt ->
  run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) h1 r ->
  run3_pre (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) /\
  rpost_good sl X h1 r vt.
Proof.
move=> Hrd Hs Hg Hwf Hrf Hd Htc Hev Hrun.
have [md [lbls [FVT [fvs [Hfc [Hmo [Hwf' [HFV [Huf [He Hfe]]]]]]]]]] :=
  read_fix_env_fgn ge R sl X h f ρ defs i b i' fs cs tcs inf (so_fw_code _ _ _ _ HR) Hrd Hrf.
have Htc' : nth_error (map Values.Cpos tcs) j = Some (Values.Cpos tc) by rw nth_error_map Htc.
set et := fixv (prog_lpos ge (rs_lam R)) lbls fvs (map Values.Cpos tcs) (#|defs| - 1).
have Hload : Repr.repr_state (rs_acc R) (rs_fw R) (sn_m X)
    (fixtype_st tc (Model.ptr_word b (inf - 2)) h)
    (fixtype_state (Values.Cpos tc) et [] (sn_sto X)).
{ constructor => /=.
  - by [].
  - by [].
  - exact: Repr.RInt.
  - exact: He.
  - by [].
  - exact: si_cells _ _ _ _ _ _ _ _ _ _ Hs. }
have Hcs := rsnap_consts ge G R sl X h Hs.
have Hsto := si_sto _ _ _ _ _ _ _ _ _ _ Hs.
have [W' [s' [HW [Hgs [Hh [Hvw Hsto']]]]]] := fixtype_reentry_gs ge _ _ _ (rs_ak R) sl G
  (sn_W X) Hcs md ρ defs i lbls _ FVT fvs j d _ vt [] (sn_sto X) Hfc Hmo Hwf' HFV Huf Hd Htc'
  Hev Hsto.
have [Hfs [Hcfs [_ Htcs]]] := read_fix_wok B (sn_m X) h f b i' fs cs tcs inf (proj1 Hg) Hwf Hrf.
have Hb : CodeBound.binv B (fixtype_state (Values.Cpos tc) et [] (sn_sto X)).
{ apply: binv_fixtype_state => //.
  - apply: Htcs. apply/base.list_elem_of_In. exact: nth_error_In Htc.
  - have Hb0 : base.lookup b h = Some (Model.Block Model.Closure_tag fs) by case: Hrf.
    exact: (wok_wgood _ _ _ _ _ _ (wok_ptr B (sn_m X) h b (inf - 2) _ _ Hb0 Hfs Hcfs) _ He).
  - exact: (proj1 (proj2 Hg)). }
have Hlv : fgn_live fw gd h (fixtype_state (Values.Cpos tc) et [] (sn_sto X)).
{ apply: live_of_store Hload (proj1 (proj2 (proj2 (proj2 (proj2 Hg))))) _ _; last by case: Hg => _ [_ [H _]].
  by move=> y /= [<-|[<-|[]]] //; move=> ? []. }
have [_ [_ [_ [_ [Hgd Hhp]]]]] := Hg.
split; first exact: (reentry_pre ge D G R na (sn_m X)
  (fixtype_st tc (Model.ptr_word b (inf - 2)) h) _ _ HR Hpre Hgd Hhp Hload Hb Hgs Hh).
exact: (reentry_post_fgn sl X (fixtype_st tc (Model.ptr_word b (inf - 2)) h) _ _ W' vt h1 r Hs Hg
  Hload Hlv Hb Hgs Hh HW Hvw Hsto' Hrun).
Qed.

(** The copy of a block of fixpoints and the closures of its functions
    ([mk_fix_body3]): their code is the RESTART after the GRABREC of each
    function, and the code of the copy the MAKEACCU fragments. *)
Lemma fix_bodies_good sl X h f ρ defs i b i' fs cs tcs inf k h' bs :
  rreads_fgn ge R sl X h f (Vfix ρ defs i []) -> rgood ge R na X h -> wok B (sn_m X) h f ->
  read_fix h f b i' fs cs tcs inf -> mk_fix_body3 (rs_side ge R) h k fs cs inf h' bs ->
  rgood ge R na X h' /\ forall w, base.elem_of w bs -> wok B (sn_m X) h' w.
Proof.
move=> /rreads_of_fgn Hrd Hg Hwf Hrf Hmb.
have [_ [_ [_ [md [lbls [FVT [fvs [ws [Hfc [_ [Hwfl [_ [_ [Ecs _]]]]]]]]]]]]]] :=
  read_fix_reads ge R sl X h f ρ defs i b i' fs cs tcs inf (so_fw_code _ _ _ _ HR) Hrd Hrf.
have [Hfs [Hcfs [Hcs _]]] := read_fix_wok B (sn_m X) h f b i' fs cs tcs inf (proj1 Hg) Hwf Hrf.
have HM : forall p n, makeaccu_at (rs_side ge R) p n -> B p.
  move=> p n Hp.
  case: Hp => Hp _; apply: (pre_entry ge R na Hpre); last by apply/in_app_iff; right; exact: makeaccu_pos_bounds Hp.
  rw /rs_Bc /CodeBound.with_frags; apply/orP; right; apply/existsb_exists.
  by exists p; split; [exact: makeaccu_pos_bounds Hp|exact: Z.eqb_refl].
have Hc2 : forall c, base.elem_of c cs -> B (c + 2).
{ move=> c Hc; have HBc := Hcs _ Hc.
  move: Hc; rw Ecs => /base.list_elem_of_In /in_map_iff [l [El Hl]]; subst c.
  have [j Hj] := In_nth_error _ _ Hl.
  have Hjd : j < #|defs| by rw -(proj1 Hfc); apply/nth_error_Some; rw Hj.
  have [d Hd] : exists d, nth_error defs j = Some d.
    by case E: (nth_error defs j) => [d|]; [exists d|move/nth_error_None: E; lia].
  have [ids [b0 [l' [_ [Hl' [Hdec _]]]]]] := fix_layout ge prog gd (prog_lpos ge (rs_lam R)) id
    (fun _ => False) _ _ _ _ _ _ Hfc Hd _ (wf_fix_other _ _ _ _ Hwfl Hjd).
  rw Hj in Hl'; case: Hl' => ?; subst l'.
  have := B_lcheck _ HBc; rw /CodeBound.lcheck Hdec => -[_ [Hc _]].
  rw /rs_B Hc /=; apply: LitBound.target_goodB (po_lit _ _ _ Hpre) (proj2 (andP HBc)) Hdec _.
  by rw /=; tauto. }
have [Hsub Hbs] := mk_fix_body_wok B _ (sn_m X) h k fs cs inf h' bs HM Hc2 Hfs Hcfs Hmb.
have Hhp : GC.heap_ptrs h' by case: Hmb.
split; [exact: rgood_weaken Hsub Hhp Hg|exact: Hbs].
Qed.

End Run.

(** The word whose reading an η-expansion applies. *)
Definition whd_head (d : whd3) : option Model.word :=
  match d with
  | W3fun f => Some f
  | W3accu w _ _ | W3fix w _ _ | W3cofix w _ _ => Some w
  | _ => None
  end.

Section Typed.
Context {cf : checker_flags} (Σ : global_env_ext) (wfΣ : wf Σ).
Context (Hmk : masks_ok Σ) (HPT : prim_table_wf Σ).
Context {CB : ctors_bounded Σ} {UB : univs_bounded Σ}.
Context {MB : rew_meta prim_rules} {SR : rew_sr prim_rules}.
(** As in [ConvL3Typed.fun_side_r]: the side runs in [ge], the [machine_*]
    facts are about programs compiled in [gem]. *)
Variables (ge gem : glob_env) (D : odec).
Context {GG : ge_global ge} {GGm : ge_global gem}.
Hypotheses (Hgem : const_gd_ok gem) (Hpay : pay_inert D).
Variables (R : rside) (na : nat).
Hypotheses (HR : side_ok ge D (ccode Σ) R) (Hpre : pre_ok ge R na).

#[local] Abbreviation B := (rs_B ge R).
#[local] Abbreviation Am :=
  (fun f vs v => apply_ok (ccode Σ) f vs v /\ machine_apply gem Σ f vs v).
#[local] Abbreviation rpost_good := (rpost_good ge (ccode Σ) R na).
#[local] Abbreviation apply_pre :=
  (apply_pre (UB := ccode_univs_bounded Σ UB) ge D (ccode Σ) R na HR Hpre Hpay).

(** [ConvL3Typed.fun_side_r] with the precondition of the run. *)
Lemma fun_side_pre sl X h k f ρ n b m h' r :
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> wok B (sn_m X) h f ->
  vready Σ sl k (Vclos ρ n b) -> rreads_fgn ge R sl X h f (Vclos ρ n b) -> 0 < m -> m <= n ->
  apply_fresh3 D (rs_side ge R) h f k m h' r ->
  apply_fresh3_with run3_safe D (rs_side ge R) h f k m h' r /\
  exists w, Am (Vclos ρ n b) (fresh k m) w /\ rpost_good sl X h' r w /\
    vready Σ sl (k + m) w.
Proof.
move=> Hs Hg Hwf Hy Hf Hm Hmn Haf.
inversion Hy as [ρ' n' b' Hc| | | | | | |]; subst.
have [Hnw Hres] := clos_reentry Σ wfΣ Hmk HPT sl k ρ n b m Hc Hm Hmn.
have [w Hw] := back_apply3 ge D (ccode Σ) R sl X h f _ k m h' r HR (rreads_of_fgn _ _ _ _ _ _ _ Hf)
  Hs Haf Hm Hnw.
have [Ha Hp] := apply_pre sl X h f _ k m h' r w Hf Hs Hg Hwf Haf Hw.
have Hw' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw.
split=> //; exists w; split.
  by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
by split => //; apply: Hres.
Qed.

(** [ConvL3Typed.eta_side_r] with the precondition of the run. *)
Lemma eta_side_pre sl X h k d h' r v :
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> whd_wok B (sn_m X) h d ->
  vready Σ sl k v -> whd_reads ge R sl X h d v ->
  (forall w, whd_head d = Some w -> rreads_fgn ge R sl X h w v) -> eta_ok v ->
  apply_whd3 D (rs_side ge R) h k d h' r ->
  apply_whd3_with run3_safe D (rs_side ge R) h k d h' r /\
  exists w, Am v [fresh_var k] w /\ rpost_good sl X h' r w /\
    vready Σ sl (S k) w /\ is_fun3 d = is_clos v.
Proof.
move=> Hs Hg Hwd Hy Hd Hfg Heta Ha.
have Hgen : forall f h1 r1, rreads_fgn ge R sl X h f v -> wok B (sn_m X) h f ->
    apply_fresh3 D (rs_side ge R) h f k 1 h1 r1 ->
    (exists w, apply_sl (ccode Σ) sl v [fresh_var k] w /\ vready Σ sl (S k) w) ->
    apply_fresh3_with run3_safe D (rs_side ge R) h f k 1 h1 r1 /\
    exists w, Am v [fresh_var k] w /\ rpost_good sl X h1 r1 w /\ vready Σ sl (S k) w.
{ move=> f h1 r1 Hf Hw Haf [w [Hok Hy']].
  have [Ha' Hp] := apply_pre sl X h f v k 1 h1 r1 w Hf Hs Hg Hw Haf Hok.
  split=> //; exists w; split; last by [].
  have Hok' := (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hok.
  by split => //; apply: (machine_apply_of_ok gem Σ Hgem (UB := UB) (GG := GGm)). }
case: Ha Hd Hwd Hfg => [f h1 r1 Haf|w0 a stk h1 r1 Haf|w0 f0 o h1 r1 Haf|w0 cf0 o h1 r1 Haf] /=.
- move=> [Hr [ρ [n [b Ev]]]] Hw Hfg; subst v.
  inversion Hy as [ρ' n' b' Hc| | | | | | |]; subst.
  have [Hnw Hres] := clos_reentry Σ wfΣ Hmk HPT sl k ρ n b 1 Hc ltac:(lia) ltac:(case: Hc; lia).
  have [w Hw'] := back_apply3 ge D (ccode Σ) R sl X h f _ k 1 h1 r1 HR Hr Hs Haf ltac:(lia) Hnw.
  have Hy1 : vready Σ sl (S k) w.
    by rw -Nat.add_1_r; apply: Hres; exact: (eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw'.
  have [Ha' Hp] := Hgen f h1 r1 (Hfg _ erefl) Hw Haf (ex_intro _ w (conj Hw' Hy1)).
  split; first exact: aw_fun.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
- move=> [Hr [la [args [lh [lstk [Ev _]]]]]] [Hw _] Hfg; subst v.
  have Hex : exists w, apply_sl (ccode Σ) sl (Vaccu la args) [fresh_var k] w /\
      vready Σ sl (S k) w.
  { exists (Vaccu la (args ++ [fresh_var k])); split; first by apply: sl_apply_accu.
    inversion Hy as [| | |a' args' Ha' Hargs| | | |]; subst.
    rw -Nat.add_1_r; apply: rd_accu; first exact: (vready_weaken_all Σ wfΣ HPT sl k 1).2.
    move=> v; rw in_app_iff => -[Hv|[<-|//]].
      exact: (vready_weaken Σ wfΣ HPT sl _ _ _ (Hargs _ Hv)).
    exact: vready_fresh. }
  have [Ha' Hp] := Hgen w0 h1 r1 (Hfg _ erefl) Hw Haf Hex.
  split; first exact: aw_accu.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
- move=> [Hr [ρ [defs [i [args [Ev _]]]]]] [Hw _] Hfg; rw Ev in Hy Hr Hgen Hfg *.
  inversion Hy as [| | | |? ? ? ? Hft _| | |]; subst.
  have [Hnw Hres] := fix_eta_reentry Σ wfΣ Hmk HPT sl k ρ defs i args Hft.
  have [w Hw'] := back_apply3 ge D (ccode Σ) R sl X h w0 _ k 1 h1 r1 HR Hr Hs Haf ltac:(lia) Hnw.
  have [Ha' Hp] := Hgen w0 h1 r1 (Hfg _ erefl) Hw Haf
    (ex_intro _ w (conj Hw' (Hres w ((eval_sl_ok (ccode Σ) sl).2.2 _ _ _ Hw')))).
  split; first exact: aw_fix.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
- move=> [Hr [ρ [defs [i [args [Ev _]]]]]] [Hw _] Hfg; rw Ev in Hy Hr Heta Hgen Hfg *.
  inversion Hy as [| | | | |? ? ? ? Hct Hya| |]; subst.
  have Hcp := Heta _ _ _ _ erefl.
  have [ty [bd [ids [b [Hd [Hb Hlt]]]]]] := Hcp.
  have Hex : exists w, apply_sl (ccode Σ) sl (Vcofix ρ defs i args) [fresh_var k] w /\
      vready Σ sl (S k) w.
  { exists (Vcofix ρ defs i (args ++ [fresh_var k])); split.
    + apply: sl_apply_cofix Hd Hb _ => //; rw length_app /=; lia.
    + exact: cofix_fresh_vready. }
  have [Ha' Hp] := Hgen w0 h1 r1 (Hfg _ erefl) Hw Haf Hex.
  split; first exact: aw_cofix.
  by case: Hp => w' [H1 [H2 H3]]; exists w'.
Qed.

#[local] Abbreviation Tm :=
  (fun ρ t v => eval_ok (ccode Σ) ρ t v /\ machine_fixtype gem Σ ρ t v).

(** The types of a block of fixpoints ([ConvL3Typed.cfix3_typed]) with
    the precondition of their runs. *)
Lemma fix_types_pre sl X h k f ρ defs i0 args b i fs cs tcs inf tys :
  rsnap ge (ccode Σ) R sl X h -> rgood ge R na X h -> wok B (sn_m X) h f ->
  rreads_fgn ge R sl X h f (Vfix ρ defs i0 []) -> read_fix h f b i fs cs tcs inf ->
  fix_typed Σ sl k ρ defs i0 args ->
  Forall2 (fun tc hr =>
    run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2) tcs tys ->
  Forall2 (fun tc hr =>
    run3_safe (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2) tcs tys /\
  exists vts, Forall2 (fun d vt => Tm ρ (lf_type d) vt) defs vts /\
    Forall2 (fun hr vt => rpost_good sl X hr.1 hr.2 vt /\ vready Σ sl k vt) tys vts.
Proof.
move=> Hs Hg Hwf Hr Hrf Hft Hty.
have [_ [Hl _]] := read_fix_reads ge R sl X h f ρ defs i0 b i fs cs tcs inf
  (so_fw_code _ _ _ _ HR) (rreads_of_fgn _ _ _ _ _ _ _ Hr) Hrf.
have Hone : forall j tc hr, nth_error tcs j = Some tc ->
    run3 (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) hr.1 hr.2 ->
    exists d, nth_error defs j = Some d /\
      run3_pre (rs_side ge R) (fixtype_st tc (Model.ptr_word b (inf - 2)) h) /\
      exists vt, Tm ρ (lf_type d) vt /\ rpost_good sl X hr.1 hr.2 vt /\ vready Σ sl k vt.
{ move=> j tc hr Etc Hrun.
  have [d Ed] : exists d, nth_error defs j = Some d.
    case E: (nth_error defs j) => [d|]; first by exists d.
    by move/nth_error_None: E; have := nth_error_Some_length Etc; lia.
  have [Hnw Hvr] := fix_type_reentry Σ wfΣ Hmk HPT sl k ρ defs i0 args j d Hft Ed.
  have [vt [Hev _]] := fix_type_run ge D (ccode Σ) R sl X h f ρ defs i0 b i fs cs tcs inf
    j d tc hr.1 hr.2 (so_fw_code _ _ _ _ HR) HR (rreads_of_fgn _ _ _ _ _ _ _ Hr) Hs Hrf Ed Etc Hrun Hnw.
  have [Hp Hpost] := fixtype_pre (UB := ccode_univs_bounded Σ UB) ge D (ccode Σ) R na
    HR Hpre sl X h f ρ defs i0 b i fs cs tcs inf j d tc hr.1 hr.2 vt Hr Hs Hg Hwf Hrf Ed Etc Hev
    Hrun.
  have Hev' := (eval_sl_ok (ccode Σ) sl).1 _ _ _ Hev.
  exists d; do 2 (split => //); exists vt; split.
    by split => //; apply: (machine_fixtype_of_ok gem Σ Hgem (UB := UB) (GG := GGm)).
  by split => //; apply: Hvr. }
split.
- apply: Forall2_of_nth; first exact: Forall2_length Hty.
  move=> j tc hr Etc Ehr.
  have [tc' [Etc' Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  rw Etc in Etc'; case: Etc' => E; subst tc'.
  have [d [_ [Hp _]]] := Hone j tc hr Etc Hrun.
  by split.
- apply: Forall2_build2; first by rw -(Forall2_length Hty) Hl.
  move=> j d hr Ed Ehr.
  have [tc [Etc Hrun]] := Forall2_nth_error_Some_r _ _ _ _ _ _ _ Ehr Hty.
  have [d' [Ed' [_ [vt H]]]] := Hone j tc hr Etc Hrun.
  rw Ed in Ed'; case: Ed' => E; subst d'.
  by exists vt.
Qed.

End Typed.

End PrimTable.
