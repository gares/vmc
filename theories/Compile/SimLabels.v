(** * Labels of the compiled code are defined once

    Every label defined ([Klabel]) in the code segments produced by
    [compile] (Bytegen.v) is defined in exactly one place. The compiler
    allocates fresh labels from a counter ([new_label]) and threads its
    continuation linearly (each continuation occurs once in the code it is
    prepended to, up to [discard_dead_code]), so no label definition is
    duplicated. The whole-program correctness theorem (SimProgram.v) needs
    this to resolve labels by position ([assoc_label]). *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimCompile.
From Stdlib Require Import Permutation.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

(** The labels defined in a symbolic code, in order. *)
Fixpoint deflabels (c : bytecodes) : list label :=
  match c with
  | [] => []
  | Klabel l :: c => l :: deflabels c
  | _ :: c => deflabels c
  end.

(** ** Labels of code pieces

    The proof tracks, for each piece of the compilation, the labels defined
    by the code it prepends and by the function codes it pushes ([Lab], up
    to permutation) and shows they are distinct and allocated during that
    piece ([fresh]); [CL] packs both. The pieces compose ([CL_comp]), except
    in a match, whose switch label is allocated before the branches but
    placed after them ([CL_mid]). *)

Lemma deflabels_app a b : deflabels (a ++ b) = deflabels a ++ deflabels b.
Proof. by elim: a => [|i a IH] //; case: i => * /=; rw IH. Qed.

Lemma deflabels_cons i c : deflabels (i :: c) = deflabels [i] ++ deflabels c.
Proof. exact: (deflabels_app [i] c). Qed.

Lemma deflabels_dd c : deflabels (dd c) = deflabels c.
Proof. by elim: c => [|i c IH] //; case: i => * //=. Qed.

Lemma deflabels_esc m c : deflabels (ensure_stack_capacity m c) = deflabels c.
Proof. by rw /ensure_stack_capacity; case: Nat.ltb. Qed.

Lemma deflabels_add_grab ar l c : deflabels (add_grab ar l c) = l :: deflabels c.
Proof. by rw /add_grab; case: Nat.eqb. Qed.

Lemma deflabels_add_grabrec rk ar l c : deflabels (add_grabrec rk ar l c) = l :: deflabels c.
Proof. by rw /add_grabrec; case: (_ && _). Qed.

Lemma deflabels_add_pop n c : deflabels (add_pop n c) = deflabels c.
Proof.
elim: c n => [|i c IH] n /=; first by case: Nat.eqb.
by case: i => * /=; try case: Nat.eqb.
Qed.

Lemma entry_nolabel i : entry_instr i -> deflabels [i] = [].
Proof. by case: i. Qed.

(** The dead code [dd] drops defines no label. *)
Lemma dd_lab c : exists Y, c = Y ++ dd c /\ deflabels Y = [].
Proof.
have [Y EY] := dd_suffix c; exists Y; split => //.
have := f_equal deflabels EY; rw deflabels_app deflabels_dd -{1}(app_nil_l (deflabels c)).
by move/app_inv_tail.
Qed.

Lemma dd_app_lab X c : exists Z, dd (X ++ dd c) = Z ++ dd c /\ deflabels Z = deflabels X.
Proof.
have [Z EZ] := dd_app X c; exists Z; split => //.
have := f_equal deflabels EZ; rw deflabels_dd !deflabels_app.
by move/app_inv_tail.
Qed.

(** [Lab cont code fs L]: [code] prepends [X] to the live part of [cont],
    and the labels defined by [X] and by the function codes [fs] are [L]
    (up to permutation). *)
Definition Lab (cont code : bytecodes) (fs : list bytecodes) (L : list label) : Prop :=
  exists X, code = X ++ dd cont /\ Permutation (deflabels X ++ concat (map deflabels fs)) L.

Lemma Lab_comp c' code fs2 L2 cont fs1 L1 :
  Lab c' code fs2 L2 -> Lab cont c' fs1 L1 -> Lab cont code (fs2 ++ fs1) (L2 ++ L1).
Proof.
move=> [X2 [-> P2]] [X1 [-> P1]]; have [Z [EZ DZ]] := dd_app_lab X1 cont.
exists (X2 ++ Z); split; first by rw EZ app_assoc.
apply: Permutation_trans (Permutation_app P2 P1).
rw deflabels_app DZ map_app concat_app -!app_assoc.
apply: Permutation_app_head; exact: Permutation_app_swap_app.
Qed.

Lemma Lab_perm cont code fs L L' : Lab cont code fs L -> Permutation L L' -> Lab cont code fs L'.
Proof. by move=> [X [E P]] P'; exists X; split => //; apply: Permutation_trans P P'. Qed.

Lemma Lab_app P cont fs : Lab cont (P ++ cont) fs (deflabels P ++ concat (map deflabels fs)).
Proof.
have [Y [EY DY]] := dd_lab cont; exists (P ++ Y); split; first by rw -app_assoc -EY.
by rw deflabels_app DY app_nil_r.
Qed.

Lemma Lab_dd cont c fs L : Lab cont c fs L -> Lab cont (dd c) fs L.
Proof.
move=> [X [-> P]]; have [Z [EZ DZ]] := dd_app_lab X cont.
by exists Z; rw EZ DZ.
Qed.

(** Labels in [[a, b)], each defined once. *)
Definition fresh (a b : nat) (L : list label) : Prop :=
  a <= b /\ NoDup L /\ Forall (fun l => a <= l < b) L.

Lemma fresh_nil a : fresh a a [].
Proof. by split => //; split; constructor. Qed.

Lemma fresh_one a : fresh a (S a) [a].
Proof. split; first lia. by split; repeat constructor => //; lia. Qed.

Lemma fresh_app a b c L1 L2 : fresh b c L2 -> fresh a b L1 -> fresh a c (L2 ++ L1).
Proof.
move=> [Hbc [N2 F2]] [Hab [N1 F1]]; split; first lia.
split.
  apply: NoDup_app => // x Hx2 Hx1.
  move: F2 => /Forall_forall /(_ x Hx2); move: F1 => /Forall_forall /(_ x Hx1); lia.
by apply: app_Forall; [apply: (Forall_impl F2)|apply: (Forall_impl F1)]; move=> x /=; lia.
Qed.

Lemma fresh_perm a b L L' : fresh a b L -> Permutation L L' -> fresh a b L'.
Proof.
move=> [Hab [N F]] P; split => //; split; first exact: Permutation_NoDup P N.
exact: Permutation_Forall P F.
Qed.

(** [CL cont code st st']: the step from [st] to [st'] pushed function
    codes and produced [code] from [cont], defining fresh labels only. *)
Definition CL (cont code : bytecodes) (st st' : cstate) : Prop :=
  exists fs L, cs_funs st' = fs ++ cs_funs st /\ Lab cont code fs L /\
    fresh (cs_lbl st) (cs_lbl st') L.

Lemma CL_comp c' code s1 s2 cont s0 :
  CL c' code s1 s2 -> CL cont c' s0 s1 -> CL cont code s0 s2.
Proof.
move=> [fs2 [L2 [F2 [B2 R2]]]] [fs1 [L1 [F1 [B1 R1]]]].
exists (fs2 ++ fs1), (L2 ++ L1); split; first by rw F2 F1 app_assoc.
by split; [exact: Lab_comp B2 B1|exact: fresh_app R2 R1].
Qed.

Lemma CL_st cont code s0 s1 s0' s1' :
  cs_funs s0' = cs_funs s0 -> cs_lbl s0' = cs_lbl s0 ->
  cs_funs s1' = cs_funs s1 -> cs_lbl s1' = cs_lbl s1 ->
  CL cont code s0 s1 -> CL cont code s0' s1'.
Proof. by move=> E1 E2 E3 E4; rw /CL E1 E2 E3 E4. Qed.

Lemma CL_app P cont s : deflabels P = [] -> CL cont (P ++ cont) s s.
Proof.
move=> DP; exists [], []; split => //; split; last exact: fresh_nil.
by have := Lab_app P cont []; rw DP.
Qed.

Lemma CL_refl cont s : CL cont cont s s.
Proof. exact: (CL_app []). Qed.

Lemma CL_dd cont c s s' : CL cont c s s' -> CL cont (dd c) s s'.
Proof. by move=> [fs [L [F [B R]]]]; exists fs, L; split => //; split => //; exact: Lab_dd. Qed.

Lemma CL_label cont st st' :
  cs_funs st' = cs_funs st -> cs_lbl st' = S (cs_lbl st) ->
  CL cont (Klabel (cs_lbl st) :: cont) st st'.
Proof.
move=> E1 E2; exists [], [cs_lbl st]; split; first by rw E1.
split; first exact: (Lab_app [Klabel (cs_lbl st)] cont []).
by rw E2; exact: fresh_one.
Qed.

Lemma CL_sfx c code s : sfx c code -> deflabels code = deflabels c -> CL c code s s.
Proof.
move=> [X ->]; rw deflabels_app deflabels_dd -{2}(app_nil_l (deflabels c)) => /app_inv_tail DX.
have [Y [EY DY]] := dd_lab c.
exists [], []; split => //; split; last exact: fresh_nil.
by exists X; rw DX.
Qed.

Lemma CL_add_pop n c s : CL c (add_pop n c) s s.
Proof. apply: CL_sfx; [exact: add_pop_sfx|exact: deflabels_add_pop]. Qed.

Lemma CL_esc c mx s : CL c (ensure_stack_capacity mx c) s s.
Proof. by rw /ensure_stack_capacity; case: Nat.ltb; [exact: (CL_app [_])|exact: CL_refl]. Qed.

(** A code [P] defining one label, allocated by the step. *)
Lemma CL_label_P P cont st st' :
  deflabels P = [cs_lbl st] -> cs_funs st' = cs_funs st -> cs_lbl st' = S (cs_lbl st) ->
  CL cont (P ++ cont) st st'.
Proof.
move=> DP E1 E2; exists [], [cs_lbl st]; split; first by rw E1.
split; first by have := Lab_app P cont []; rw DP.
by rw E2; exact: fresh_one.
Qed.

(** [CL [] [] st st']: the step only pushed function codes (with fresh
    labels). Pushing the code [fc] produced from a label-free
    continuation [c]. *)
Lemma CL_push_fun c fc s1 s2 s3 :
  CL c fc s1 s2 -> deflabels c = [] ->
  cs_funs s3 = fc :: cs_funs s2 -> cs_lbl s3 = cs_lbl s2 -> CL [] [] s1 s3.
Proof.
move=> [fs [L [F [[X [EX PX]] R]]]] Dc F3 L3.
exists (fc :: fs), L; split; first by rw F3 F.
split; last by rw L3.
exists []; split => //=.
by rw EX deflabels_app deflabels_dd Dc app_nil_r.
Qed.

Lemma CL_funs P cont s s' : CL [] [] s s' -> deflabels P = [] -> CL cont (P ++ cont) s s'.
Proof.
move=> [fs [L [F [[X [EX PX]] R]]]] DP.
have EX0 : X = [] by move: EX; rw /= app_nil_r => <-.
subst X; exists fs, L; split => //; split => //.
by apply: Lab_perm (Lab_app P cont fs) _; rw DP.
Qed.

(** ** Steps that keep the function codes and the label counter *)

Definition kfl {A} (m : M A) : Prop :=
  forall st a st', m st = (a, st') -> cs_funs st' = cs_funs st /\ cs_lbl st' = cs_lbl st.

Lemma CL_pre {A} (m : M A) st a s1 cont code s2 :
  m st = (a, s1) -> kfl m -> CL cont code s1 s2 -> CL cont code st s2.
Proof. by move=> E /(_ _ _ _ E) [E1 E2]; apply: CL_st. Qed.

Lemma CL_post {A} (m : M A) s2 a s3 cont code s1 :
  m s2 = (a, s3) -> kfl m -> CL cont code s1 s2 -> CL cont code s1 s3.
Proof. by move=> E /(_ _ _ _ E) [E1 E2]; apply: CL_st. Qed.

Lemma kfl_ret {A} (a : A) : kfl (ret a).
Proof. by move=> st a' st' [_ <-]. Qed.

Lemma kfl_bind {A B} (m : M A) (f : A -> M B) :
  kfl m -> (forall a, kfl (f a)) -> kfl (bind m f).
Proof.
move=> Hm Hf st b st' /(bind_inv m f) [a [st1 [E1 E2]]].
have [-> ->] := Hf _ _ _ _ E2; exact: Hm _ _ _ E1.
Qed.

Lemma kfl_set_max_stack_size n : kfl (set_max_stack_size n).
Proof.
move=> st a st'; rw /set_max_stack_size /bind /get_max.
by case: Nat.ltb => [[_ <-]|[_ <-]].
Qed.

Lemma kfl_pos_instance r sz : kfl (pos_instance r sz).
Proof.
move=> st a st'; rw /pos_instance; case: toplevel_univs; first by move=> [_ <-].
by rw /bind /get_fv /=; case: find_at => [p [_ <-]|[_ <-]].
Qed.

Lemma kfl_pos_rel i r sz : kfl (pos_rel i r sz).
Proof.
move=> st a st'; rw /pos_rel; case: Nat.leb; first by move=> [_ <-].
case: Nat.leb; first by move=> [_ <-].
by rw /bind /get_fv /=; case: find_at => [p [_ <-]|[_ <-]].
Qed.
Lemma Lab_fun cont code fs L fm :
  Lab cont code fs L -> Lab cont code (fm ++ fs) (concat (map deflabels fm) ++ L).
Proof.
move=> [X [E P]]; exists X; split => //=.
rw map_app concat_app.
exact: Permutation_trans (Permutation_app_swap_app _ _ _) (Permutation_app_head _ P).
Qed.

(** [CLx E cont code st st']: as [CL], for a step whose code also defines
    the labels [E], allocated before it (the labels of the nested switch of
    a match, [lbl_eblocks], allocated before the branches that define
    them). *)
Definition CLx (E : list label) (cont code : bytecodes) (st st' : cstate) : Prop :=
  exists fs L, cs_funs st' = fs ++ cs_funs st /\ Lab cont code fs (E ++ L) /\
    fresh (cs_lbl st) (cs_lbl st') L.

Lemma CLx_comp E2 E1 c' code s1 s2 cont s0 :
  CLx E2 c' code s1 s2 -> CLx E1 cont c' s0 s1 -> CLx (E2 ++ E1) cont code s0 s2.
Proof.
move=> [fs2 [L2 [F2 [B2 R2]]]] [fs1 [L1 [F1 [B1 R1]]]].
exists (fs2 ++ fs1), (L2 ++ L1); split; first by rw F2 F1 app_assoc.
split; last exact: fresh_app R2 R1.
apply: Lab_perm (Lab_comp _ _ _ _ _ _ _ B2 B1) _.
rw -!app_assoc; apply: Permutation_app_head; exact: Permutation_app_swap_app.
Qed.

Lemma CLx_CL_l E c' code s1 s2 cont s0 :
  CL c' code s1 s2 -> CLx E cont c' s0 s1 -> CLx E cont code s0 s2.
Proof. exact: (CLx_comp []). Qed.

Lemma CLx_CL_r E c' code s1 s2 cont s0 :
  CLx E c' code s1 s2 -> CL cont c' s0 s1 -> CLx E cont code s0 s2.
Proof.
by move=> H1 H2; have := CLx_comp _ _ _ _ _ _ _ _ H1 (H2 : CLx [] _ _ _ _); rw app_nil_r.
Qed.

Lemma CLx_label l P cont s : deflabels P = [] -> CLx [l] cont (Klabel l :: P ++ cont) s s.
Proof.
move=> DP; exists [], []; split => //; split; last exact: fresh_nil.
by have := Lab_app (Klabel l :: P) cont []; rw /= DP.
Qed.

(** The code of a match: [P] defines a label [lsw] allocated, with the
    function codes [fm] (the return-type code and the functions it
    pushes) and the labels [E] of the nested switch, between the pieces
    [cont -> c1] and [c1 -> c2]; the latter defines the labels [E]. *)
Lemma CL_mid cont c1 c2 code s0 s1 s2 s3 s4 fm P lsw E :
  CL cont c1 s0 s1 ->
  cs_funs s2 = fm ++ cs_funs s1 ->
  fresh (cs_lbl s1) (cs_lbl s2) (lsw :: E ++ concat (map deflabels fm)) ->
  CLx E c1 c2 s2 s3 -> deflabels P = [lsw] -> CL (P ++ c2) code s3 s4 ->
  CL cont code s0 s4.
Proof.
move=> [fs1 [L1 [F1 [B1 R1]]]] Ef Rf [fs2 [L2 [F2 [B2 R2]]]] DP [fs3 [L3 [F3 [B3 R3]]]].
exists (fs3 ++ fs2 ++ fm ++ fs1),
  (L3 ++ (lsw :: (E ++ L2) ++ (concat (map deflabels fm) ++ L1))).
split; first by rw F3 F2 Ef F1 -!app_assoc.
split.
  have B4 : Lab c2 (P ++ c2) [] [lsw] by have := Lab_app P c2 []; rw DP.
  exact: (Lab_comp _ _ _ _ _ _ _ B3 (Lab_comp _ _ _ _ _ _ _ B4
            (Lab_comp _ _ _ _ _ _ _ B2 (Lab_fun _ _ _ _ _ B1)))).
apply: fresh_perm (fresh_app _ _ _ _ _ R3 (fresh_app _ _ _ _ _ R2 (fresh_app _ _ _ _ _ Rf R1))) _.
apply: Permutation_app_head.
apply: Permutation_trans (Permutation_sym (Permutation_middle _ _ _)) _.
apply: perm_skip; rw -!app_assoc.
change (Permutation (L2 ++ (E ++ concat (map deflabels fm)) ++ L1)
          (E ++ L2 ++ concat (map deflabels fm) ++ L1)).
by rw -!app_assoc; exact: Permutation_app_swap_app.
Qed.

Lemma kfl_get_max : kfl get_max.
Proof. by move=> st a st' [_ <-]. Qed.

Lemma kfl_set_max n : kfl (set_max n).
Proof. by move=> st a st' [_ <-]. Qed.

(** ** The pieces of [compile_lam] *)

(** Inversion of the binds of a computation. *)
Local Ltac binv H :=
  let x := fresh "x" in let s := fresh "s" in let E := fresh "E" in
  apply bind_inv in H as [x [s [E H]]];
  repeat match goal with p : (_ * _)%type |- _ => destruct p as [? ?] end;
  cbv beta iota zeta in H.

Lemma compile_fv_CL cenv l sz cont st code st' :
  rec_ok cenv -> compile_fv cenv l sz cont st = (code, st') -> CL cont code st st'.
Proof.
move=> Hr; elim: l sz cont st code st' => [|d [|fv l] IH] sz cont st code st' /=.
- by case=> <- <-; exact: CL_refl.
- move=> H; binv H; rw /compile_fv_elem in H; case: d H => [i|] H; binv H; move: H => [<- <-].
  + have Hk := entry_nolabel _ (pos_rel_entry _ _ _ _ _ _ Hr E0).
    apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_pos_rel _ _ _) _.
    exact: (CL_app [_]).
  + have Hk := entry_nolabel _ (pos_instance_entry _ _ _ _ _ E0).
    apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_pos_instance _ _) _.
    exact: (CL_app [_]).
- move=> H; binv H; rw /compile_fv_elem in H; case: d H => [i|] H; binv H; move: H => [<- <-].
  + have Hk := entry_nolabel _ (pos_rel_entry _ _ _ _ _ _ Hr E0).
    apply: CL_comp (IH _ _ _ _ _ E); apply: CL_pre E0 (kfl_pos_rel _ _ _) _.
    by apply: (CL_app [_; _]); rw deflabels_cons Hk.
  + have Hk := entry_nolabel _ (pos_instance_entry _ _ _ _ _ E0).
    apply: CL_comp (IH _ _ _ _ _ E); apply: CL_pre E0 (kfl_pos_instance _ _) _.
    by apply: (CL_app [_; _]); rw deflabels_cons Hk.
Qed.

Lemma new_label_ret {A} (f : label -> A) st a st' :
  bind new_label (fun l => ret (f l)) st = (a, st') ->
  a = f (cs_lbl st) /\ cs_funs st' = cs_funs st /\ cs_lbl st' = S (cs_lbl st).
Proof.
move=> H; apply bind_inv in H as [l [s1 [E1 E2]]].
by move: E1 => [= ? ?]; subst; move: E2 => [= ? ?]; subst.
Qed.

Lemma label_code_CL c st l code st' :
  label_code c st = ((l, code), st') -> CL c code st st'.
Proof.
rw /label_code => H; destruct c as [|i c]; [|destruct i];
  try (by move: H => [= _ <- <-]; exact: CL_refl);
  by apply new_label_ret in H as [Ea [E1 E2]]; case: Ea => _ ->; exact: CL_label.
Qed.

Lemma label_code_st c st l code st' :
  label_code c st = ((l, code), st') -> cs_funs st' = cs_funs st /\
  ((code = Klabel l :: c /\ cs_lbl st' = S (cs_lbl st) /\ l = cs_lbl st) \/
   (code = c /\ cs_lbl st' = cs_lbl st)).
Proof.
rw /label_code => H; destruct c as [|i c]; [|destruct i];
  try (by move: H => [= _ <- <-]; split => //; right);
  by apply new_label_ret in H as [Ea [E1 E2]]; case: Ea => -> ->; split => //; left.
Qed.

Lemma make_branch_2_CL lbl n cont c st br cont1 st' :
  make_branch_2 lbl n cont c st = ((br, cont1), st') -> CL cont cont1 st st'.
Proof.
elim: c lbl n => [|i c IH] [l|] n H.
- by move: H => [= _ <- <-]; exact: CL_refl.
- by apply new_label_ret in H as [Ea [E1 E2]]; case: Ea => _ ->; exact: CL_label.
- destruct i; simpl in H;
    first [by apply: (IH _ _ H) | by move: H => [= _ <- <-]; exact: CL_refl].
- destruct i; simpl in H;
    first [ by apply: (IH _ _ H) | by move: H => [= _ <- <-]; exact: CL_refl
          | by apply new_label_ret in H as [Ea [E1 E2]]; case: Ea => _ ->; exact: CL_label].
Qed.

Lemma make_branch_CL cont st br cont1 st' :
  make_branch cont st = ((br, cont1), st') -> CL cont cont1 st st'.
Proof.
rw /make_branch => H; destruct cont as [|i c]; [|destruct i];
  first [by apply: make_branch_2_CL H | by move: H => [= _ <- <-]; exact: CL_refl].
Qed.

Lemma in_new_function_st {A} (m : M A) st a fv1 mx st' :
  in_new_function m st = ((a, fv1, mx), st') ->
  exists st0 st1, m st0 = (a, st1) /\ cs_funs st0 = cs_funs st /\ cs_lbl st0 = cs_lbl st /\
    cs_funs st' = cs_funs st1 /\ cs_lbl st' = cs_lbl st1.
Proof.
rw /in_new_function /bind /get_fv /get_max /set_fv /set_max /=.
case Em: (m _) => [a' st2] [<- _ _ <-].
by eexists _, st2; split; first exact: Em.
Qed.

Lemma args_loop_CL {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i args c st code st' :
  (forall a d c st code st', In a args -> comp a d c st = (code, st') -> CL c code st st') ->
  args_loop comp base i args c st = (code, st') -> CL c code st st'.
Proof.
elim: args i c st => [|a args IH] i c st H /=; first by case=> <- <-; exact: CL_refl.
move=> E; apply bind_inv in E as [c' [st1 [E1 E2]]].
apply: CL_comp (IH _ _ _ _ E2) _; first by move=> a' d c'' st'' code'' st3 Ha; apply: H; right.
apply: CL_comp (H _ _ _ _ _ _ (or_introl erefl) E1) _.
by case: (i =? 0); [exact: CL_refl|exact: (CL_app [_])].
Qed.

Lemma code_makeblock_CL a b t c st code st' :
  code_makeblock a b t c st = (code, st') -> CL c code st st'.
Proof.
rw /code_makeblock; case: Nat.ltb => H; first by move: H => [<- <-]; exact: (CL_app [_]).
binv H; move: H => [<- <-]; apply: CL_pre E (kfl_set_max_stack_size _) _.
exact: (CL_app [_; _; _]).
Qed.

Section Labels.
Variable env : glob_env.
Lemma const_loop_CL r sz_b branch c bs st lbls c2 st' :
  deflabels [branch] = [] ->
  (forall b, In b bs -> forall sz cont st code st',
     compile_lam env r b sz cont st = (code, st') -> CL cont code st st') ->
  const_loop env r sz_b branch c bs st = ((lbls, c2), st') -> CL c c2 st st'.
Proof.
move=> Hbr; elim: bs st lbls c2 st' => [|b bs IH] st lbls c2 st' H /=.
  by case=> _ <- <-; exact: CL_refl.
move=> E; apply bind_inv in E as [[lbls1 c1] [st1 [E1 E]]].
apply bind_inv in E as [aux [st2 [E2 E]]].
apply bind_inv in E as [[lb cb] [st3 [E3 [= _ <- <-]]]].
apply: CL_comp (label_code_CL _ _ _ _ _ E3) _.
apply: CL_comp (H _ (or_introl erefl) _ _ _ _ _ E2) _.
apply: CL_comp (CL_app [branch] _ _ Hbr) _.
by apply: IH E1 => b' Hb'; apply: H; right.
Qed.

(** The labels of the nested switch defined by the branches of tags
    [S i], ..., [i + n]: those of the tags from 245 on. *)
Fixpoint elabels (le : list label) (i n : nat) : list label :=
  match n with
  | 0 => []
  | S n => (if S i <? last_non_constant_constructor_tag then []
            else [nth (S i - last_non_constant_constructor_tag) le 0]) ++ elabels le (S i) n
  end.

Lemma elabels_fresh a k i n :
  i + n < last_non_constant_constructor_tag + k ->
  NoDup (elabels (seq a k) i n) /\
  Forall (fun l => a + (S i - last_non_constant_constructor_tag) <= l < a + k)
    (elabels (seq a k) i n).
Proof.
elim: n i => [|n IH] i Hi /=; first by split; constructor.
have [N F] := IH (S i) ltac:(lia).
case: Nat.ltb_spec => Ht /=.
all: move: Hi Ht F; rw /last_non_constant_constructor_tag => Hi Ht F.
- by split => //; apply/Forall_forall => l Hl; move: F => /Forall_forall /(_ _ Hl); lia.
- rw seq_nth; first lia.
  split.
    by constructor => // Hin; move: F => /Forall_forall /(_ _ Hin); lia.
  constructor; first lia.
  by apply/Forall_forall => l Hl; move: F => /Forall_forall /(_ _ Hl); lia.
Qed.

Lemma alloc_labels_spec n st le st' :
  alloc_labels n st = (le, st') ->
  le = seq (cs_lbl st) n /\ cs_funs st' = cs_funs st /\ cs_lbl st' = cs_lbl st + n.
Proof.
elim: n st le st' => [|n IH] st le st' /=; first by move=> [<- <-]; rw Nat.add_0_r.
move=> E; apply bind_inv in E as [l [s1 [E0 E]]]; move: E0 => [= El Es]; subst l s1.
apply bind_inv in E as [ls [s2 [E1 [= <- <-]]]].
by have [-> [-> ->]] := IH _ _ _ E1; split => //=; split => //; lia.
Qed.

Lemma block_loop_CL r sz_b branch le lb c i bs st lb' c3 st' :
  rec_ok r -> deflabels [branch] = [] ->
  (forall ids b, In (ids, b) bs -> forall r sz cont st code st', rec_ok r ->
     compile_lam env r b sz cont st = (code, st') -> CL cont code st st') ->
  block_loop env r sz_b branch le lb c i bs st = ((lb', c3), st') ->
  CLx (elabels le i #|bs|) c c3 st st'.
Proof.
move=> Hr Hbr; elim: bs i st lb' c3 st' => [|[ids b] bs IH] i st lb' c3 st' H.
  by rw /=; case=> _ <- <-; exact: CL_refl.
move=> E; apply bind_inv in E as [[lb1 c1] [st1 [E1 E]]].
apply bind_inv in E as [cb [st2 [E2 E]]].
apply bind_inv in E as [cb' [st3 [E3 E]]].
apply bind_inv in E as [[l cb''] [st4 [E4 [= _ <- <-]]]].
have IH1 : CLx (elabels le (S i) #|bs|) c c1 st st1.
  by apply: IH E1 => ids' b' Hb'; exact: (H ids' b' (or_intror Hb')).
have Hb : CL c1 cb st1 st2.
  apply: CL_comp (H _ _ (or_introl erefl) (push_param #|ids| sz_b r) _ _ _ _ _ Hr E2) _.
  apply: CL_comp (CL_add_pop _ _ _) _.
  exact: (CL_app [branch] _ _ Hbr).
rw [elabels _ _ _]/=.
case Htag: (S i <? last_non_constant_constructor_tag) E3 E4 => E3 E4.
- apply bind_inv in E3 as [? [st3' [E3a [= <- <-]]]].
  apply: (CLx_comp [] _ _ _ _ _ _ _ _ IH1).
  apply: CL_comp (label_code_CL _ _ _ _ _ E4) _.
  apply: CL_comp (CL_app [Kpushfields #|ids|] _ _ erefl) _.
  exact: CL_post E3a (kfl_set_max_stack_size _) Hb.
- apply bind_inv in E3 as [? [st3' [E3a [= <- <-]]]].
  move: E4 => [= _ <- <-].
  apply: (CLx_comp [_] _ _ _ _ _ _ _ _ IH1).
  apply: (CLx_comp [_] [] _ _ _ _ _ _
            (CLx_label _ [Kacc 0; Kpop 1; Kpushfields (#|ids| + 1); Kpop 1] _ _ erefl)).
  exact: CL_post E3a (kfl_set_max_stack_size _) Hb.
Qed.

Lemma add_grabrec_app rk ar l c :
  exists P, add_grabrec rk ar l c = P ++ c /\ deflabels P = [l].
Proof.
rw /add_grabrec; case: (_ && _).
- by exists [Klabel l; Kgrabrec 0; Krestart].
- by exists [Krestart; Klabel l; Kgrabrec rk; Krestart; Kgrab (Z.of_nat ar - 1)].
Qed.

(** The loops of a block of fixpoints only push function codes. *)
Lemma fix_type_loop_CL defs st lts st' :
  (forall d, In d defs -> forall st code st',
     compile_lam env comp_env_fix_type (lf_type d) 0 [Kstop] st = (code, st') ->
     CL [Kstop] code st st') ->
  fix_type_loop env defs st = (lts, st') -> CL [] [] st st'.
Proof.
elim: defs st lts st' => [|[rk ty bd] defs IH] st lts st' H /=.
  by case=> _ <-; exact: CL_refl.
move=> E.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [tcode [sb [Eb E]]].
apply bind_inv in E as [mx [sc [Ec E]]].
apply bind_inv in E as [[l fc] [sd [Ed E]]].
apply bind_inv in E as [[] [se [Ee E]]].
apply bind_inv in E as [lbls [sf [Ef E]]]; move: E => [= _ <-].
apply: CL_comp (IH _ _ _ (fun d Hd => H d (or_intror Hd)) Ef) _.
apply: CL_pre Ea (kfl_set_max _) _.
have Hc : CL [Kstop] fc sa sd.
  apply: CL_comp (label_code_CL _ _ _ _ _ Ed) _.
  apply: CL_post Ec kfl_get_max _.
  exact: CL_comp (CL_esc _ _ _) (H _ (or_introl erefl) _ _ _ Eb).
by apply: CL_push_fun Hc erefl _ _; move: Ee => [= <-].
Qed.

Lemma fix_body_loop_CL ndef defs st lbs st' :
  (forall d, In d defs -> forall ar st code st',
     compile_lam env (comp_env_fix ndef ar) (snd (decompose_Llam (lf_body d))) ar [Kreturn ar]
       st = (code, st') ->
     CL [Kreturn ar] code st st') ->
  fix_body_loop env ndef defs st = (lbs, st') -> CL [] [] st st'.
Proof.
elim: defs st lbs st' => [|[rk ty bd] defs IH] st lbs st' H /=.
  by case=> _ <-; exact: CL_refl.
move=> E.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [body [sb [Eb E]]].
apply bind_inv in E as [mx [sc [Ec E]]].
apply bind_inv in E as [l [sd [Ed E]]].
apply bind_inv in E as [[] [se [Ee E]]].
apply bind_inv in E as [lbls [sf [Ef E]]]; move: E => [= _ <-].
apply: CL_comp (IH _ _ _ (fun d Hd => H d (or_intror Hd)) Ef) _.
apply: CL_pre Ea (kfl_set_max _) _.
rw fix_body_match in Eb.
have Hb := H _ (or_introl erefl) _ _ _ _ Eb.
set ar := #|fst (decompose_Llam bd)| in Hb Ee.
have [P [EP DP]] := add_grabrec_app rk ar l (ensure_stack_capacity mx body).
have Hc : CL [Kreturn ar] (add_grabrec rk ar l (ensure_stack_capacity mx body)) sa sd.
  move: Ed => [= El Esd]; rw EP.
  apply: CL_comp (CL_label_P P _ sc sd ltac:(by rw DP El) ltac:(by rw -Esd)
                     ltac:(by rw -Esd)) _.
  apply: CL_post Ec kfl_get_max _.
  exact: CL_comp (CL_esc _ _ _) Hb.
by apply: CL_push_fun Hc erefl _ _; move: Ee => [= <-].
Qed.

(** A code [P] defining one label, allocated before the code it is
    placed in front of is compiled (the label of the body of a
    cofixpoint). *)
Lemma CL_label_before P cont code s0 s1 s2 :
  deflabels P = [cs_lbl s0] -> cs_funs s1 = cs_funs s0 -> cs_lbl s1 = S (cs_lbl s0) ->
  CL cont code s1 s2 -> CL cont (P ++ code) s0 s2.
Proof.
move=> DP E1 E2 [fs [L [F [[X [EX PX]] [Hle [ND FA]]]]]].
exists fs, (cs_lbl s0 :: L); split; first by rw F E1.
split.
  exists (P ++ X); split; first by rw EX app_assoc.
  by rw deflabels_app DP /=; apply: perm_skip.
split; first lia.
split.
  by constructor => // Hin; move: FA => /Forall_forall /(_ _ Hin); lia.
constructor; first lia.
by apply/Forall_forall => l Hl; move: FA => /Forall_forall /(_ _ Hl); lia.
Qed.

Lemma add_grab_app ar l c :
  exists P, add_grab ar l c = P ++ c /\ deflabels P = [l].
Proof.
rw /add_grab; case: Nat.eqb.
- by exists [Klabel l].
- by eexists [Krestart; Klabel l; Kgrab _].
Qed.

(** The loops of a block of cofixpoints only push function codes. *)
Lemma cofix_type_loop_CL ndef defs st lts st' :
  (forall d, In d defs -> forall st code st',
     compile_lam env (comp_env_cofix_type ndef) d.1 0 [Kstop] st = (code, st') ->
     CL [Kstop] code st st') ->
  cofix_type_loop env ndef defs st = (lts, st') -> CL [] [] st st'.
Proof.
elim: defs st lts st' => [|[ty bd] defs IH] st lts st' H /=.
  by case=> _ <-; exact: CL_refl.
move=> E.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [tcode [sb [Eb E]]].
apply bind_inv in E as [mx [sc [Ec E]]].
apply bind_inv in E as [[l fc] [sd [Ed E]]].
apply bind_inv in E as [[] [se [Ee E]]].
apply bind_inv in E as [lbls [sf [Ef E]]]; move: E => [= _ <-].
apply: CL_comp (IH _ _ _ (fun d Hd => H d (or_intror Hd)) Ef) _.
apply: CL_pre Ea (kfl_set_max _) _.
have Hc : CL [Kstop] fc sa sd.
  apply: CL_comp (label_code_CL _ _ _ _ _ Ed) _.
  apply: CL_post Ec kfl_get_max _.
  exact: CL_comp (CL_esc _ _ _) (H _ (or_introl erefl) _ _ _ Eb).
by apply: CL_push_fun Hc erefl _ _; move: Ee => [= <-].
Qed.

Lemma cofix_body_loop_CL ndef defs st lbs st' :
  (forall d, In d defs -> forall ar st code st',
     compile_lam env (comp_env_cofix ndef ar) (snd (decompose_Llam d.2)) (ar + 1)
       (cont_cofix ar) st = (code, st') ->
     CL (cont_cofix ar) code st st') ->
  cofix_body_loop env ndef defs st = (lbs, st') -> CL [] [] st st'.
Proof.
elim: defs st lbs st' => [|[ty bd] defs IH] st lbs st' H /=.
  by case=> _ <-; exact: CL_refl.
move=> E.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [l [sl [El E]]].
apply bind_inv in E as [[] [sm [Em E]]].
apply bind_inv in E as [body [sb [Eb E]]].
apply bind_inv in E as [mx [sc [Ec E]]].
apply bind_inv in E as [[] [se [Ee E]]].
apply bind_inv in E as [lbls [sf [Ef E]]]; move: E => [= _ <-].
apply: CL_comp (IH _ _ _ (fun d Hd => H d (or_intror Hd)) Ef) _.
apply: CL_pre Ea (kfl_set_max _) _.
rw cofix_body_match in Eb.
have Hb := H _ (or_introl erefl) _ _ _ _ Eb.
set ar := #|fst (decompose_Llam bd)| in Hb Ee Em.
have [P [EP DP]] := add_grab_app (ar + 1) l (ensure_stack_capacity mx body).
have Hc : CL (cont_cofix ar) (add_grab (ar + 1) l (ensure_stack_capacity mx body)) sa sc.
  have [Fm Lm] := kfl_set_max_stack_size _ _ _ _ Em.
  move: El => [= El Esl]; rw EP.
  have HC : CL (cont_cofix ar) (ensure_stack_capacity mx body) sm sc.
    apply: CL_post Ec kfl_get_max _.
    exact: CL_comp (CL_esc _ _ _) Hb.
  have D0 : deflabels P = [cs_lbl sa] by rw DP El.
  have F0 : cs_funs sm = cs_funs sa by rw Fm -Esl.
  have L0 : cs_lbl sm = S (cs_lbl sa) by rw Lm -Esl.
  exact: CL_label_before D0 F0 L0 HC.
by apply: CL_push_fun Hc erefl _ _; move: Ee => [= <-].
Qed.

(** The code of a match. *)
Lemma compile_lam_case_CL r ci pt sc brs sz cont st code st' :
  rec_ok r ->
  (forall sz cont st code st',
     compile_lam env r pt sz cont st = (code, st') -> CL cont code st st') ->
  (forall sz cont st code st',
     compile_lam env r sc sz cont st = (code, st') -> CL cont code st st') ->
  (forall b, In b (constant_branches brs) -> forall sz cont st code st',
     compile_lam env r b sz cont st = (code, st') -> CL cont code st st') ->
  (forall ids b, In (ids, b) (nonconstant_branches brs) -> forall r sz cont st code st',
     rec_ok r -> compile_lam env r b sz cont st = (code, st') -> CL cont code st st') ->
  compile_lam env r (Lcase ci pt sc brs) sz cont st = (code, st') -> CL cont code st st'.
Proof.
move=> Hr IHpt IHsc Hc' Hb'; rw compile_lam_case => H.
apply bind_inv in H as [[] [s0 [E H]]].
apply bind_inv in H as [[br l] [s1 [E0 H]]]; cbv beta iota zeta in H.
have A : CL cont (dd l) st s1.
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  exact: CL_dd _ _ _ _ (make_branch_CL _ _ _ _ _ E0).
apply bind_inv in H as [max0 [s2 [E1 H]]].
apply bind_inv in H as [[] [s3 [E2 H]]].
apply bind_inv in H as [tcode [s4 [E3 H]]].
apply bind_inv in H as [mr [s5 [E4 H]]].
apply bind_inv in H as [[] [s6 [E5 H]]].
apply bind_inv in H as [[ltyp fcode] [s7 [E6 H]]]; cbv beta iota zeta in H.
apply bind_inv in H as [[] [s8 [E7 H]]].
apply bind_inv in H as [lsw [s9 [E8 H]]].
(* the return-type code: its own labels and function codes *)
have [fsT [LT [FT [[XT [EXT PT]] RT]]]] := IHpt _ _ _ _ _ E3.
have [F1 L1] := kfl_get_max _ _ _ E1.
have [F2 L2] := kfl_set_max _ _ _ _ E2.
have [F4 L4] := kfl_get_max _ _ _ E4.
have [F5 L5] := kfl_set_max _ _ _ _ E5.
have [Ff6 Hl6] := label_code_st _ _ _ _ _ E6.
have [Ef7 El7] : cs_funs s8 = fcode :: cs_funs s7 /\ cs_lbl s8 = cs_lbl s7 by move: E7 => [<-].
have [Ex6 [Ef8 El8]] : lsw = cs_lbl s8 /\ cs_funs s9 = cs_funs s8 /\ cs_lbl s9 = S (cs_lbl s8)
  by move: E8 => [<- <-].
have Hfm : cs_funs s9 = (fcode :: fsT) ++ cs_funs s1 by rw Ef8 Ef7 Ff6 F5 F4 FT F2 F1.
have Hmid : fresh (cs_lbl s1) (cs_lbl s9) (lsw :: concat (map deflabels (fcode :: fsT))).
{ have Hd : deflabels (ensure_stack_capacity mr tcode) = deflabels XT.
    by rw deflabels_esc EXT /= app_nil_r.
  have RT' : fresh (cs_lbl s1) (cs_lbl s6) LT by rw L5 L4 -L1 -L2.
  rw El8 Ex6 El7 /=; case: Hl6 => [[-> [E6l ->]]|[-> E6l]].
    rw /= Hd E6l.
    apply: fresh_perm (fresh_app _ _ _ _ _ (fresh_one _)
             (fresh_app _ _ _ _ _ (fresh_one _) RT')) _.
    by apply: perm_skip; apply: perm_skip; apply: Permutation_sym.
  rw Hd E6l.
  apply: fresh_perm (fresh_app _ _ _ _ _ (fresh_one _) RT') _.
  by apply: perm_skip; apply: Permutation_sym. }
clear E E0 E1 E2 E3 E4 E5 E6 E7 E8 Ff6 Hl6 Ef7 El7 Ef8 El8 F1 L1 F2 L2 F4 L4 F5 L5 FT EXT PT RT.
(* the labels of the nested switch, allocated before the branches *)
set nb := #|nonconstant_branches brs| in H.
set nbl := Nat.min _ _ in H.
destruct br as [kr|lr]; cbv beta iota in H.
all: apply bind_inv in H as [le [s10 [E9 H]]].
all: apply bind_inv in H as [[lb0 c0] [s11 [E10 H]]]; cbv beta iota zeta in H.
all: apply bind_inv in H as [[lc c1] [s12 [E11 H]]]; cbv beta iota zeta in H.
all: apply bind_inv in H as [[lb1 c2] [s13 [E12 H]]]; cbv beta iota zeta in H.
all: apply bind_inv in H as [m [s14 [E13 H]]].
all: apply bind_inv in H as [[] [s15 [E14 H]]].
all: apply bind_inv in H as [[lacc ca] [s16 [E15 H]]]; cbv beta iota zeta in H.
all: have [Ele [Fle Lle]] := alloc_labels_spec _ _ _ _ E9.
all: have Hc0 : CL (dd l) c0 s10 s11
  by (move: E10; case: Nat.eqb => [[= _ <- <-]|E10]; first exact: CL_refl);
     apply bind_inv in E10 as [[lbn cn] [s11' [E10 [= _ <- <-]]]];
     apply: CL_comp (label_code_CL _ _ _ _ _ E10) _;
     exact: (CL_app [Kpush; Kfield 0; Kswitch le []] _ _ erefl).
all: have Hmid' : fresh (cs_lbl s1) (cs_lbl s10)
    (lsw :: elabels le 0 nb ++ concat (map deflabels (fcode :: fsT)))
  by (have [N F] := elabels_fresh (cs_lbl s9) (S nb - last_non_constant_constructor_tag) 0 nb
        ltac:(rw /last_non_constant_constructor_tag; lia));
     (have Hfe : fresh (cs_lbl s9) (cs_lbl s10) (elabels le 0 nb)
        by rw Ele Lle; split; [lia|split => //; apply/Forall_forall => x Hx;
             move: F => /Forall_forall /(_ _ Hx); lia]);
     apply: fresh_perm (fresh_app _ _ _ _ _ Hfe Hmid) _;
     apply: Permutation_sym; exact: Permutation_middle.
all: have Hfm' : cs_funs s10 = (fcode :: fsT) ++ cs_funs s1 by rw Fle Hfm.
+ apply: (CL_mid cont (dd l) ca code st s1 s10 s16 st' (fcode :: fsT)
            [Klabel lsw; Kswitch lc (set_nth lb1 0 lacc)] lsw _ A Hfm' Hmid' _ erefl
            (IHsc _ _ _ _ _ H)).
  have Hafter : CL c2 ca s13 s16.
    apply: CL_comp (label_code_CL _ _ _ _ _ E15) _.
    apply: CL_comp (CL_app [Kmakeswitchblock _ _ _ _; Kreturn kr] _ _ erefl) _.
    apply: CL_post E14 (kfl_set_max_stack_size _) _; apply: CL_post E13 kfl_get_max _.
    exact: CL_refl.
  apply: CLx_CL_l Hafter _.
  apply: CLx_CL_r (block_loop_CL _ _ (Kreturn kr) _ _ _ _ _ _ _ _ _ Hr erefl Hb' E12) _.
  exact: CL_comp (const_loop_CL _ _ (Kreturn kr) _ _ _ _ _ _ erefl Hc' E11) Hc0.
+ apply: (CL_mid cont (dd l) ca code st s1 s10 s16 st' (fcode :: fsT)
            [Kpush_retaddr lr; Klabel lsw; Kswitch lc (set_nth lb1 0 lacc)] lsw _ A Hfm' Hmid' _
            erefl (IHsc _ _ _ _ _ H)).
  have Hafter : CL c2 ca s13 s16.
    apply: CL_comp (label_code_CL _ _ _ _ _ E15) _.
    apply: CL_comp (CL_app [Kmakeswitchblock _ _ _ _; Kjump] _ _ erefl) _.
    apply: CL_post E14 (kfl_set_max_stack_size _) _; apply: CL_post E13 kfl_get_max _.
    exact: CL_refl.
  apply: CLx_CL_l Hafter _.
  apply: CLx_CL_r (block_loop_CL _ _ Kjump _ _ _ _ _ _ _ _ _ Hr erefl Hb' E12) _.
  exact: CL_comp (const_loop_CL _ _ Kjump _ _ _ _ _ _ erefl Hc' E11) Hc0.
Qed.

Lemma comp_app_CL {A B} (cf : A -> nat -> bytecodes -> M bytecodes)
    (ca : B -> nat -> bytecodes -> M bytecodes) f args sz cont st code st' :
  (forall sz cont st code st', cf f sz cont st = (code, st') -> CL cont code st st') ->
  (forall a d c st code st', In a args -> ca a d c st = (code, st') -> CL c code st st') ->
  comp_app cf ca f args sz cont st = (code, st') -> CL cont code st st'.
Proof.
move=> Hf Ha; rw /comp_app; case: (#|args| =? 0) => H; first exact: Hf H.
case: (is_tailcall cont) H => [k|] H.
  binv H; rw comp_args_loop in H.
  apply: CL_comp (args_loop_CL _ _ _ _ _ _ _ _ Ha H) _.
  apply: CL_comp (CL_app [Kpush] _ _ erefl) _.
  apply: CL_comp (Hf _ _ _ _ _ E) _.
  exact: CL_comp (CL_app [Kappterm _ _] _ _ erefl) (CL_dd _ _ _ _ (CL_refl _ _)).
case: (#|args| <=? 4) H => H.
  binv H; rw comp_args_loop in H.
  apply: CL_comp (args_loop_CL _ _ _ _ _ _ _ _ Ha H) _.
  apply: CL_comp (CL_app [Kpush] _ _ erefl) _.
  apply: CL_comp (Hf _ _ _ _ _ E) _.
  exact: (CL_app [Kshort_apply _] _ _ erefl).
binv H; binv H; binv H; move: H => [<- <-]; rw comp_args_loop in E1.
apply: CL_comp (CL_app [Kpush_retaddr _] _ _ erefl) _.
apply: CL_comp (args_loop_CL _ _ _ _ _ _ _ _ Ha E1) _.
apply: CL_comp (CL_app [Kpush] _ _ erefl) _.
apply: CL_comp (Hf _ _ _ _ _ E0) _.
exact: CL_comp (CL_app [Kapply _] _ _ erefl) (label_code_CL _ _ _ _ _ E).
Qed.

Lemma compile_structured_constant_CL sc sz cont st code st' :
  compile_structured_constant sc sz cont st = (code, st') -> CL cont code st st'.
Proof.
rw /compile_structured_constant => H; binv H; move: H => [<- <-].
apply: CL_pre E (kfl_set_max_stack_size _) _; exact: (CL_app [Kconst _] _ _ erefl).
Qed.

Lemma compile_instance_CL r u sz cont st code st' :
  compile_instance env r u sz cont st = (code, st') -> CL cont code st st'.
Proof.
rw /compile_instance => H; binv H; apply: CL_pre E (kfl_set_max_stack_size _) _.
case: is_toplevel_inst H => H.
  binv H; move: H => [<- <-]; have Hk := entry_nolabel _ (pos_instance_entry _ _ _ _ _ E).
  by apply: CL_pre E (kfl_pos_instance _ _) _; exact: (CL_app [_]).
case: is_closed_inst H => H; first exact: compile_structured_constant_CL H.
binv H; move: H => [<- <-]; have Hk := entry_nolabel _ (pos_instance_entry _ _ _ _ _ E).
apply: CL_pre E (kfl_pos_instance _ _) _.
by apply: (CL_app [_; _]); rw deflabels_cons Hk.
Qed.

Lemma compile_sort_instance_CL r a sz cont st code st' :
  compile_sort_instance r a sz cont st = (code, st') -> CL cont code st st'.
Proof.
rw /compile_sort_instance => H; binv H; apply: CL_pre E (kfl_set_max_stack_size _) _.
binv H; move: H => [<- <-]; have Hk := entry_nolabel _ (pos_instance_entry _ _ _ _ _ E).
by apply: CL_pre E (kfl_pos_instance _ _) _; exact: (CL_app [_]).
Qed.

Lemma compile_constant_CL r kn u args sz cont st code st' :
  (forall a d c st code st', In a args -> a d c st = (code, st') -> CL c code st st') ->
  compile_constant env r kn u args sz cont st = (code, st') -> CL cont code st st'.
Proof.
rw /compile_constant => Ha H; binv H; apply: CL_pre E (kfl_set_max_stack_size _) _.
apply: comp_app_CL H.
- by move=> sz' c' t0 cd t1 [<- <-]; exact: (CL_app [_]).
- move=> a d c t0 cd t1 /= [<-|Hin]; first exact: compile_instance_CL.
  exact: Ha.
Qed.

(** The array cases of [compile_lam_CL]. *)
(* lot D *)
Lemma compile_lam_CL_parray {md} :
  forall args def,
  Forall (fun t => forall n r sz cont st code st', rec_ok r -> wf_lamM md n t -> compile_lam env r t sz cont st = (code, st') -> CL cont code st st') args ->
  (forall n r sz cont st code st', rec_ok r -> wf_lamM md n def -> compile_lam env r def sz cont st = (code, st') -> CL cont code st st') ->
  forall n r sz cont st code st', rec_ok r -> wf_lamM md n (Lparray args def) -> compile_lam env r (Lparray args def) sz cont st = (code, st') -> CL cont code st st'.
Proof.
move=> args def /Forall_forall IHargs IHdef n r sz cont st code st' Hr /=.
move=> /andP [/forallb_forall Hargs Hdef] H; binv H.
apply: CL_pre E (kfl_set_max_stack_size _) _.
case: as_value H => [vs|] H.
- binv H; binv H; binv H; binv H.
  apply: CL_comp (IHdef _ _ _ _ _ _ _ Hr Hdef H) _.
  apply: CL_comp (CL_app [Kpush] _ _ erefl) _.
  apply: CL_comp (compile_structured_constant_CL _ _ _ _ _ _ E2) _.
  apply: CL_post E1 (kfl_set_max_stack_size _) _; apply: CL_post E0 (kfl_set_max_stack_size _) _.
  apply: CL_comp (CL_app [Kmakeblock 2 0; Kmakeblock 1 0] _ _ erefl) _.
  move: E => [= <- <-].
  exact: (CL_label_P [Klabel _; Kcamlprim _ _]).
- binv H; binv H; binv H.
  apply: CL_comp (IHdef _ _ _ _ _ _ _ Hr Hdef H) _.
  apply: CL_comp (CL_app [Kpush] _ _ erefl) _.
  apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_set_max_stack_size _) _.
  apply: CL_comp _ (CL_app [Kmakeblock _ 0; Kmakeblock 2 0; Kmkparray] _ _ erefl).
  case: (_ =? 0) E1 => E1; first by move: E1 => [<- <-]; exact: CL_refl.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> CL c code st st'.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n r d c t0 cd t1 Hr (Hargs a Ha).
  rw comp_args_loop in E1; exact: args_loop_CL _ _ _ _ _ _ _ _ Ha E1.
Qed.

(* lot D *)
Lemma compile_lam_CL_camlprim {md} :
  forall kn u op args,
  Forall (fun t => forall n r sz cont st code st', rec_ok r -> wf_lamM md n t -> compile_lam env r t sz cont st = (code, st') -> CL cont code st st') args ->
  forall n r sz cont st code st', rec_ok r -> wf_lamM md n (Lcamlprim kn u op args) -> compile_lam env r (Lcamlprim kn u op args) sz cont st = (code, st') -> CL cont code st st'.
Proof.
move=> kn u op args /Forall_forall IHargs n r sz cont st code st' Hr /=.
move=> /andP [/andP [Hn /forallb_forall Hargs] _] H; binv H; binv H; binv H; binv H.
apply: CL_pre E (kfl_set_max_stack_size _) _.
have Hb := make_branch_CL _ _ _ _ _ E0.
move: E1 => [= Ex0 Es1].
case: args Hn IHargs Hargs H => [|p args] // _ IHargs Hargs H; binv H; binv H.
move: E1 => [= _ Es4].
have Hg : CL [Kshort_apply (S (ArrOps.arr_nargs op)); branch_instr b] x1 s1 s2.
  move: E2; rw /compile_get_global; case: u => [|l0 u] E2; last exact: compile_constant_CL E2.
  apply bind_inv in E2 as [? [s5 [E5 E2]]]; move: E2 => [<- <-].
  apply: CL_pre E5 (kfl_set_max_stack_size _) _.
  exact: (CL_app [Kgetglobal _] _ _ erefl).
have Hp := IHargs p (or_introl erefl) _ _ _ _ _ _ _ Hr (Hargs _ (or_introl erefl)) E.
have Hf : CL [] [] s0 s4.
  apply: (CL_push_fun [Kshort_apply (S (ArrOps.arr_nargs op)); branch_instr b]
            (Klabel x0 :: Kpush :: x2) s0 s3 s4); [|by clear; case: b|by rw -Es4|by rw -Es4].
  apply: (CL_label_before [Klabel x0] _ _ s0 s1); [by rw Ex0|by rw -Es1|by rw -Es1|].
  apply: CL_comp (CL_app [Kpush] x2 s3 erefl) _.
  apply: CL_comp Hp _.
  exact: CL_comp (CL_app [Kpush] x1 s2 erefl) Hg.
have Ha : forall a d c st code st', In a args ->
    compile_lam env r a d c st = (code, st') -> CL c code st st'.
  move=> a d c t0 cd t1 Ha.
  exact: IHargs a (or_intror Ha) n r d c t0 cd t1 Hr (Hargs a (or_intror Ha)).
rw comp_args_loop in H; apply: CL_comp (args_loop_CL _ _ _ _ _ _ _ _ Ha H) _.
exact: CL_comp (CL_funs [Kcamlprim op x0] l s0 s4 Hf erefl) Hb.
Qed.

Lemma compile_lam_CL {md} n r t sz cont st code st' :
  rec_ok r -> wf_lamM md n t -> compile_lam env r t sz cont st = (code, st') -> CL cont code st st'.
Proof.
elim/lambda_ind_decompose: t n r sz cont st code st'.
- move=> m n r sz cont st code st' Hr _ /= H; binv H; binv H; move: H => [<- <-].
  have Hk := entry_nolabel _ (pos_rel_entry _ _ _ _ _ _ Hr E0).
  apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_pos_rel _ _ _) _.
  exact: (CL_app [_]).
- move=> ids b IH n r sz cont st code st' Hr /= /andP [_ Hwf] H; do 4 binv H.
  apply: CL_comp (compile_fv_CL _ _ _ _ _ _ _ Hr H) _.
  have [t0 [t1 [Em [F0 [L0 [F1 L1]]]]]] := in_new_function_st _ _ _ _ _ _ E1.
  have [fs [L [Ff [[X [EX PX]] RL]]]] := IH _ (comp_env_fun #|ids|) _ _ _ _ _ erefl Hwf Em.
  move: E0 => [= Ex0 Es0]; move: E2 => [= _ Es2]; subst.
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  exists (add_grab #|ids| (cs_lbl s) (ensure_stack_capacity n0 (X ++ dd [Kreturn #|ids|])) :: fs),
    (L ++ [cs_lbl s]).
  split; first by rw /= F1 Ff F0.
  split.
    apply: Lab_perm (Lab_app [Kclosure (cs_lbl s) (size v)] cont (_ :: fs)) _.
    rw /= deflabels_add_grab deflabels_esc deflabels_app /= app_nil_r.
    apply: Permutation_trans (perm_skip _ PX) _; exact: Permutation_cons_append.
  simpl in L0; apply: fresh_app (fresh_one _); by rw /= L1 -L0.
- move=> f args IHf /Forall_forall IHargs n r sz cont st code st' Hr /=.
  move=> /andP [/andP [_ Hf] /forallb_forall Hargs] H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> CL c code st st'.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n r d c t0 cd t1 Hr (Hargs a Ha).
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  case: (const_head f) H => [[kn u]|] H.
  + apply: compile_constant_CL H => a d c t0 cd t1 /in_map_iff [a' [<- Hin]].
    exact: Ha a' d c t0 cd t1 Hin.
  + apply: comp_app_CL H; last exact: Ha.
    by move=> sz' c' t0 cd t1; exact: IHf _ _ _ _ _ _ _ Hr Hf.
- move=> tag n r sz cont st code st' _ _ /=; rw /compile_structured_constant => H.
  binv H; binv H; move: H => [<- <-].
  apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_set_max_stack_size _) _.
  exact: (CL_app [Kconst _] _ _ erefl).
- move=> tag args /Forall_forall IHargs n r sz cont st code st' Hr /=.
  move=> /andP [_ /forallb_forall Hargs] H; binv H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> CL c code st st'.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n r d c t0 cd t1 Hr (Hargs a Ha).
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  apply: CL_comp (code_makeblock_CL _ _ _ _ _ _ _ E0).
  case: (#|args| =? 0) H => H; first by move: H => [<- <-]; exact: CL_refl.
  rw comp_args_loop in H; exact: args_loop_CL _ _ _ _ _ _ _ _ Ha H.
- move=> ci pt sc brs IHpt IHsc /Forall_forall IHc /Forall_forall IHb n r sz cont st code st' Hr Hwf.
  simpl in Hwf.
  move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [Hsc _] _] /forallb_forall Hc]
                             /forallb_forall Hb] Hpt] _].
  move=> H; apply: (fun a b c d => compile_lam_case_CL _ _ _ _ _ _ _ _ _ _ Hr a b c d H).
  + by move=> sz' cont' t0 cd t1; exact: IHpt _ _ _ _ _ _ _ Hr Hpt.
  + by move=> sz' cont' t0 cd t1; exact: IHsc _ _ _ _ _ _ _ Hr Hsc.
  + by move=> b Hb' sz' cont' t0 cd t1; apply: IHc Hb' _ _ _ _ _ _ _ Hr (Hc _ Hb').
  + by move=> ids b Hib r' sz' cont' t0 cd t1 Hr'; apply: (IHb _ Hib (#|ids| + n)) => //;
      exact: (Hb _ Hib).
- move=> s n r sz cont st code st' _ /= _ H; binv H.
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  case: closed_sort H => H; first exact: compile_structured_constant_CL H.
  apply: comp_app_CL H; first by move=> ? ? ? ? ?; exact: compile_structured_constant_CL.
  by move=> a d c t0 cd t1 _; exact: compile_sort_instance_CL.
- move=> ind [|l u] n r sz cont st code st' _ /= _ H.
    rw /compile_structured_constant in H.
    binv H; binv H; move: H => [<- <-].
    apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_set_max_stack_size _) _.
    exact: (CL_app [Kconst _] _ _ erefl).
  binv H.
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  apply: comp_app_CL H; first by move=> ? ? ? ? ?; exact: compile_structured_constant_CL.
  by move=> a d c t0 cd t1 /= [<-|//]; exact: compile_instance_CL.
- move=> d c IHd IHc n r sz cont st code st' Hr /= /andP [Hd Hc] H; binv H; binv H.
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  apply: CL_comp (IHc _ _ _ _ _ _ _ Hr Hc H) _.
  apply: CL_comp (CL_app [Kpush] _ _ erefl) _.
  apply: CL_comp (IHd _ _ _ _ _ _ _ Hr Hd E0) _.
  exact: (CL_app [Kmakeblock 2 0] _ _ erefl).
- move=> na d b IHd IHb n r sz cont st code st' Hr /= /andP [Hd Hb] H; binv H; binv H.
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  apply: CL_comp (IHd _ _ _ _ _ _ _ Hr Hd H) _.
  apply: CL_comp (CL_app [Kpush] _ _ erefl) _.
  exact: CL_comp (IHb _ (push_local sz r) _ _ _ _ _ Hr Hb E0) (CL_add_pop _ _ _).
- move=> c n r sz cont st code st' _ _ /=; rw /compile_structured_constant => H.
  binv H; binv H; move: H => [<- <-].
  apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_set_max_stack_size _) _.
  exact: (CL_app [Kconst _] _ _ erefl).
- move=> init defs /Forall_forall IH n r sz cont st code st' Hr.
  move=> /= /andP [/andP [_ /forallb_forall Hdefs] _] H.
  have [lts [lbs [s0 [s01 [s1 [s2 [F0 [Fu0 [L0 [Et [Eb [F2 [Fu2 [L2 Ec]]]]]]]]]]]]]] :=
    compile_lam_fix_inv _ _ _ _ _ _ _ _ _ H.
  apply: CL_comp (compile_fv_CL _ _ _ _ _ _ _ Hr Ec) _.
  have HT : CL [] [] s0 s01.
    apply: fix_type_loop_CL Et => -[rk ty bd] Hd st1 c1 st2 E1.
    have [/= IHt _] := IH _ Hd.
    have /= /andP [Ht _] := Hdefs _ Hd.
    exact: IHt n comp_env_fix_type _ _ _ _ _ erefl Ht E1.
  have HB : CL [] [] s01 s1.
    apply: fix_body_loop_CL Eb => -[rk ty bd] Hd ar st1 c1 st2 E1.
    have [_ [_ /= IHb]] := IH _ Hd.
    have /= /andP [_ Hbd] := Hdefs _ Hd.
    case Ebd: (decompose_Llam bd) => [ids b].
    move: E1 IHb; rw /= Ebd /= => E1 IHb.
    exact: IHb _ _ _ _ _ _ _ (rec_ok_fix _ _) (wf_lam_decompose _ _ _ _ Hbd Ebd) E1.
  have H01 := CL_comp _ _ _ _ _ _ HB HT.
  exact: CL_funs [Kclosurerec _ _ _ _] cont _ _
    (CL_st _ _ _ _ _ _ (esym Fu0) (esym L0) Fu2 L2 H01) erefl.
- move=> p c IHc n r sz cont st code st' Hr /= /andP [_ Hc] H; binv H.
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  apply: CL_comp (IHc _ _ _ _ _ _ _ Hr Hc H) _.
  exact: (CL_app [Kproj _] _ _ erefl).
- move=> init defs /Forall_forall IH n r sz cont st code st' Hr.
  move=> /= /andP [_ /forallb_forall Hdefs] H.
  have [lts [lbs [s0 [s01 [s1 [s2 [F0 [Fu0 [L0 [Et [Eb [F2 [Fu2 [L2 Ec]]]]]]]]]]]]]] :=
    compile_lam_cofix_inv _ _ _ _ _ _ _ _ _ H.
  apply: CL_comp (compile_fv_CL _ _ _ _ _ _ _ Hr Ec) _.
  have HT : CL [] [] s0 s01.
    apply: cofix_type_loop_CL Et => -[ty bd] Hd st1 c1 st2 E1.
    have [/= IHt _] := IH _ Hd.
    have /= /andP [Ht _] := Hdefs _ Hd.
    exact: IHt n (comp_env_cofix_type #|defs|) _ _ _ _ _ erefl Ht E1.
  have HB : CL [] [] s01 s1.
    apply: cofix_body_loop_CL Eb => -[ty bd] Hd ar st1 c1 st2 E1.
    have [_ [_ /= IHb]] := IH _ Hd.
    have /= /andP [_ Hbd] := Hdefs _ Hd.
    case Ebd: (decompose_Llam bd) => [ids b].
    move: E1 IHb; rw /= Ebd /= => E1 IHb.
    exact: IHb _ _ _ _ _ _ _ (rec_ok_cofix _ _) (wf_lam_decompose _ _ _ _ Hbd Ebd) E1.
  have H01 := CL_comp _ _ _ _ _ _ HB HT.
  exact: CL_funs [Kclosurecofix _ _ _ _] cont _ _
    (CL_st _ _ _ _ _ _ (esym Fu0) (esym L0) Fu2 L2 H01) erefl.
- move=> kn [|l u] n r sz cont st code st' _ /= _ H; binv H.
  + move: H => [<- <-]; apply: CL_pre E (kfl_set_max_stack_size _) _.
    exact: (CL_app [Kgetglobal _] _ _ erefl).
  + apply: CL_pre E (kfl_set_max_stack_size _) _.
    by apply: compile_constant_CL H.
- move=> i n r sz cont st code st' _ _ /=; rw /compile_structured_constant => H.
  binv H; binv H; move: H => [<- <-].
  apply: CL_pre E (kfl_set_max_stack_size _) _; apply: CL_pre E0 (kfl_set_max_stack_size _) _.
  exact: (CL_app [Kconst _] _ _ erefl).
- move=> kn op args /Forall_forall IHargs n r sz cont st code st' Hr /=.
  move=> /andP [_ /forallb_forall Hargs] H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> CL c code st st'.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n r d c t0 cd t1 Hr (Hargs a Ha).
  apply: CL_pre E (kfl_set_max_stack_size _) _.
  apply: CL_comp (CL_app [Kprim _ _] _ _ erefl).
  rw comp_args_loop in H; exact: args_loop_CL _ _ _ _ _ _ _ _ Ha H.
- exact: compile_lam_CL_parray.
- exact: compile_lam_CL_camlprim.
Qed.

(** The code [compile_lam] prepends to (the live part of) its continuation,
    and the function codes it pushes, define distinct labels, all allocated
    during the compilation. *)
Lemma compile_lam_labels {md} n r t sz cont st code st' :
  rec_ok r -> wf_lamM md n t -> compile_lam env r t sz cont st = (code, st') ->
  exists X fs, code = X ++ discard_dead_code cont /\ cs_funs st' = fs ++ cs_funs st /\
    NoDup (deflabels X ++ concat (map deflabels fs)) /\
    Forall (fun l => cs_lbl st <= l < cs_lbl st') (deflabels X ++ concat (map deflabels fs)).
Proof.
move=> Hr Hwf H; have [fs [L [Ff [[X [EX PX]] [_ [ND FA]]]]]] := compile_lam_CL _ _ _ _ _ _ _ _ Hr Hwf H.
exists X, fs; split => //; split => //; split.
  exact: Permutation_NoDup (Permutation_sym PX) ND.
exact: Permutation_Forall (Permutation_sym PX) FA.
Qed.

(** The labels defined in the segments of a compiled program are distinct. *)
Theorem compile_labels n lam :
  wf_lam n lam -> NoDup (concat (map deflabels (cp_segments (compile env lam)))).
Proof.
move=> Hwf; rw /compile.
case E: (compile_lam env empty_comp_env lam 0 [Kstop] init_cstate) => [code st] /=.
have [X [fs [-> [Ff [ND _]]]]] := compile_lam_labels _ empty_comp_env _ _ _ _ _ _ erefl Hwf E.
by rw deflabels_esc deflabels_app Ff /= !app_nil_r.
Qed.

(** ** The code image (Bytegen.image_segments) *)

(** The labels of a compilation from the label [lbl] are distinct and in
    [[lbl, lbl')], [lbl'] the label counter after it. *)
Lemma compile_at_labels {md} n lbl lam :
  wf_lamM md n lam ->
  lbl <= (compile_at env lbl lam).2 /\ NoDup (concat (map deflabels (compile_at env lbl lam).1)) /\
  Forall (fun l => lbl <= l < (compile_at env lbl lam).2)
    (concat (map deflabels (compile_at env lbl lam).1)).
Proof.
move=> Hwf; rw /compile_at.
case E: (compile_lam env empty_comp_env lam 0 [Kstop] (mk_cstate empty_fv 0 [] lbl)) => [code st] /=.
have [fs0 [L0 [_ [_ [Hle _]]]]] := compile_lam_CL _ empty_comp_env _ _ _ _ _ _ erefl Hwf E.
have [X [fs [-> [Ff [ND FA]]]]] := compile_lam_labels _ empty_comp_env _ _ _ _ _ _ erefl Hwf E.
by rw deflabels_esc deflabels_app Ff /= !app_nil_r.
Qed.

Lemma compile_poly_lam_CL {md} lam st code st' :
  wf_lamM md (S #|(decompose_Llam lam).1|) (decompose_Llam lam).2 ->
  compile_poly_lam env lam st = (code, st') -> CL [Kstop] code st st'.
Proof.
rw /compile_poly_lam; case: (decompose_Llam lam) => [ids b] /= Hwf H; do 3 binv H.
apply: CL_comp (compile_fv_CL _ _ _ _ _ _ _ _ H) _; first done.
have [t0 [t1 [Em [F0 [L0 [F1 L1]]]]]] := in_new_function_st _ _ _ _ _ _ E0.
have [fs [L [Ff [[X [EX PX]] RL]]]] := compile_lam_CL _ (comp_env_fun_univs #|ids|) _ _ _ _ _ _ erefl Hwf Em.
move: E => [= Ex0 Es0]; move: E1 => [= _ Es2]; subst.
exists (add_grab (S #|ids|) (cs_lbl st) (ensure_stack_capacity n (X ++ dd [Kreturn (S #|ids|)])) :: fs),
  (L ++ [cs_lbl st]).
split; first by rw /= F1 Ff F0.
split.
  apply: Lab_perm (Lab_app [Kclosure (cs_lbl st) (size v)] [Kstop] (_ :: fs)) _.
  rw /= deflabels_add_grab deflabels_esc deflabels_app /= app_nil_r.
  apply: Permutation_trans (perm_skip _ PX) _; exact: Permutation_cons_append.
simpl in L0; apply: fresh_app (fresh_one _); by rw /= L1 -L0.
Qed.

Lemma compile_poly_at_labels {md} lbl lam :
  wf_lamM md (S #|(decompose_Llam lam).1|) (decompose_Llam lam).2 ->
  lbl <= (compile_poly_at env lbl lam).2 /\
  NoDup (concat (map deflabels (compile_poly_at env lbl lam).1)) /\
  Forall (fun l => lbl <= l < (compile_poly_at env lbl lam).2)
    (concat (map deflabels (compile_poly_at env lbl lam).1)).
Proof.
move=> Hwf; rw /compile_poly_at.
case E: (compile_poly_lam env lam (mk_cstate empty_fv 0 [] lbl)) => [code st] /=.
have [fs [L [Ff [[X [EX PX]] [Hle [ND FA]]]]]] := compile_poly_lam_CL _ _ _ _ Hwf E.
rw EX deflabels_esc deflabels_app Ff /= !app_nil_r.
split => //; split.
  exact: Permutation_NoDup (Permutation_sym PX) ND.
exact: Permutation_Forall (Permutation_sym PX) FA.
Qed.

End Labels.

(** The labels of the linked bodies, from the label [lbl], are distinct and
    at least [lbl]. *)
Lemma link_labels env lbl bs :
  Forall link_ok bs ->
  NoDup (concat (map deflabels (link_segments env lbl bs))) /\
  Forall (fun l => lbl <= l) (concat (map deflabels (link_segments env lbl bs))).
Proof.
elim: bs lbl => [|[[kn md] b] bs IH] lbl /=; first by split; constructor.
move=> /Forall_cons_iff [Hb Hbs].
have [Hle [ND FA]] : lbl <= (compile_link_at env lbl md b).2 /\
    NoDup (concat (map deflabels (compile_link_at env lbl md b).1)) /\
    Forall (fun l => lbl <= l < (compile_link_at env lbl md b).2)
      (concat (map deflabels (compile_link_at env lbl md b).1)).
{ move: Hb; rw /link_ok /=; case: md => [|[|nu]] /=; try exact: compile_at_labels.
  by move=> Hw; exact: compile_poly_at_labels _ _ _ Hw. }
case E: compile_link_at Hle ND FA => [segs lbl'] /= Hle ND FA.
have [ND' FA'] := IH lbl' Hbs.
rw map_app concat_app; split.
- apply: NoDup_app => // x Hx1 Hx2.
  move: FA => /Forall_forall /(_ x Hx1); move: FA' => /Forall_forall /(_ x Hx2); lia.
- apply/Forall_forall => x Hx; case: (in_app_or _ _ _ Hx) => {}Hx.
  + by move: FA => /Forall_forall /(_ x Hx); lia.
  + by move: FA' => /Forall_forall /(_ x Hx); lia.
Qed.

(** The labels of the code image are distinct (the bodies of [ge_link]
    well scoped). *)
Theorem image_labels env n lam :
  wf_lam n lam -> Forall link_ok (ge_link env) ->
  NoDup (concat (map deflabels (image_segments env lam))).
Proof.
move=> Hwf Hl; rw /image_segments map_app concat_app.
have [ND FA] := link_labels env (next_label env lam) _ Hl.
have Ht := compile_at_labels env n 0 lam Hwf.
have E : compile_at env 0 lam = (cp_segments (compile env lam), next_label env lam).
  by rw /compile_at /compile /next_label /init_cstate; case: compile_lam.
rw E /= in Ht; case: Ht => _ [NDt FAt].
apply: NoDup_app => // x Hx1 Hx2.
move: FAt => /Forall_forall /(_ x Hx1); move: FA => /Forall_forall /(_ x Hx2); lia.
Qed.

