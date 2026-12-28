(** * L1: lifting and scoping of lambda code

    - [liftL] (Syntax.v), [closedL]: plain lifting and scoping of lambda
      code;
    - [lot_lift]: the translation commutes with lifting ([lot_closed]:
      the code of a closed term is closed);
    - [lambda_of_cofix_body_eq]: the code [Translate.lambda_of_cofix_body]
      computes for the body of a cofixpoint is the translation of its
      syntactic eta-expansion [Translate.eta_expand_syn];
      [cofix_body_view]: that code is one abstraction, over the products
      of the type, of the code of a term smaller than the cofixpoint, to
      which the body applied to that many variables reduces (what the
      inductions on the size of the translated term need). *)

From Stdlib Require Import List PeanoNat Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICInduction PCUICLiftSubst
  PCUICReduction PCUICTyping PCUICSigmaCalculus PCUICOnFreeVars PCUICClosed PCUICClosedTyp PCUICSize.
From VMC.Lambda Require Import Syntax Translate Otr.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.
From VMC.Spec Require Import ConvEta.
From VMC.Spec Require Import PrimRed.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.

(** The table of primitive operations (Spec/PrimRed.v) is a parameter of
    the translation and of every statement on it. *)
Section PrimTable.
Context `{PT : prim_table}.

(** ** Lifting and scoping of lambda code *)

Fixpoint closedL (k : nat) (l : lambda) : bool :=
  match l with
  | Lrel i => i <? k
  | Llam ids b => closedL (k + #|ids|) b
  | Lapp f args => closedL k f && forallb (closedL k) args
  | Lint _ => true
  | Lmakeblock _ args => forallb (closedL k) args
  | Luint _ => true
  | Lprim _ _ args => forallb (closedL k) args
  | Lparray args def => forallb (closedL k) args && closedL k def
  | Lcamlprim _ _ _ args => forallb (closedL k) args
  | Lcase ci pt sc brs =>
    closedL k pt && closedL k sc && forallb (closedL k) (constant_branches brs) &&
    forallb (fun '(ids, b) => closedL (k + #|ids|) b) (nonconstant_branches brs)
  | Lsort _ | Lind _ _ => true
  | Lprod d c => closedL k d && closedL k c
  | Llet _ d b => closedL k d && closedL (S k) b
  | Lval _ => true
  | Lfix _ defs =>
    forallb (fun '(mk_lfixdef _ ty bd) => closedL k ty && closedL (k + #|defs|) bd) defs
  | Lproj _ c => closedL k c
  | Lcofix _ defs =>
    forallb (fun '(ty, bd) => closedL k ty && closedL (k + #|defs|) bd) defs
  | Lconst _ _ => true
  end.

Definition closed_brs (k : nat) (brs : lam_branches) : bool :=
  forallb (closedL k) (constant_branches brs) &&
  forallb (fun '(ids, b) => closedL (k + #|ids|) b) (nonconstant_branches brs).

(** The functions of a block of fixpoints are scoped by [k]: their types
    by [k], their bodies by [k] and the [#|defs|] recursive variables. *)
Definition closed_defs (k : nat) (defs : list lfixdef) : bool :=
  forallb (fun '(mk_lfixdef _ ty bd) => closedL k ty && closedL (k + #|defs|) bd) defs.

Lemma closed_defs_nth k defs i d :
  closed_defs k defs -> nth_error defs i = Some d ->
  closedL k (lf_type d) /\ closedL (k + #|defs|) (lf_body d).
Proof. by move=> H E; move: (nth_error_forallb E H); case: d {E} => r ty bd /= /andP. Qed.

(** The same for the cofixpoints of a block. *)
Definition closed_cofix_defs (k : nat) (defs : list (lambda * lambda)) : bool :=
  forallb (fun '(ty, bd) => closedL k ty && closedL (k + #|defs|) bd) defs.

Lemma closed_cofix_defs_nth k defs i d :
  closed_cofix_defs k defs -> nth_error defs i = Some d ->
  closedL k d.1 /\ closedL (k + #|defs|) d.2.
Proof. by move=> H E; move: (nth_error_forallb E H); case: d {E} => ty bd /= /andP. Qed.

Lemma liftL_closed n k k' l : closedL k l -> k <= k' -> liftL n k' l = l.
Proof.
elim/lambda_ind_all: l k k' => /=.
- move=> i k k' /Nat.ltb_spec0 Hi Hk; case: Nat.ltb_spec => //; lia.
- move=> ids b IH k k' Hb Hk; f_equal; apply: IH Hb _; lia.
- move=> f args IHf IHa k k' /andP [Hf Ha] Hk; rw (IHf k k') //; f_equal.
  apply: (map_fix_Forall _ _ _ _ Ha).
  apply: (Forall_impl IHa) => x Hx Hc; exact: Hx Hc Hk.
- by [].
- move=> tag args IHa k k' Ha Hk; f_equal.
  apply: (map_fix_Forall _ _ _ _ Ha).
  apply: (Forall_impl IHa) => x Hx Hc; exact: Hx Hc Hk.
- move=> ci pt sc [cs bs] IHpt IHsc IHcs IHbs k k' /= /andP [/andP [/andP [Hpt Hsc] Hcs] Hbs] Hk.
  rw (IHpt k k') // (IHsc k k') //.
  rw (map_fix_Forall _ _ _ _ Hcs); first by apply: (Forall_impl IHcs) => x Hx Hc; exact: Hx Hc Hk.
  rw (map_fix_Forall _ _ _ _ Hbs) //.
  apply: (Forall_impl IHbs) => -[ids b] /= Hx Hc; rw (Hx (k + #|ids|) (k' + #|ids|)) //; lia.
- by [].
- by [].
- move=> d c IHd IHc k k' /andP [Hd Hc] Hk; by rw (IHd k k') // (IHc k k').
- move=> na d b IHd IHb k k' /andP [Hd Hb] Hk; rw (IHd k k') // (IHb (S k) (S k')) //; lia.
- by [].
- move=> init defs IH k k' Hc Hk; f_equal.
  apply: (map_fix_Forall _ _ _ _ Hc).
  apply: (Forall_impl IH) => -[r ty bd] /= [Hty Hbd] /andP [H1 H2].
  rw (Hty k k') // (Hbd (k + #|defs|) (k' + #|defs|)) //; lia.
- by move=> p c IHc k k' Hc Hk; rw (IHc k k').
- move=> init defs IH k k' Hc Hk; f_equal.
  apply: (map_fix_Forall _ _ _ _ Hc).
  apply: (Forall_impl IH) => -[ty bd] /= [Hty Hbd] /andP [H1 H2].
  rw (Hty k k') // (Hbd (k + #|defs|) (k' + #|defs|)) //; lia.
- by [].
- by [].
- move=> kn op args IHa k k' Ha Hk; f_equal.
  apply: (map_fix_Forall _ _ _ _ Ha).
  apply: (Forall_impl IHa) => x Hx Hc; exact: Hx Hc Hk.
- move=> args def IHa IHd k k' /andP [Ha Hd] Hk; rw (IHd k k') //; f_equal.
  apply: (map_fix_Forall _ _ _ _ Ha).
  apply: (Forall_impl IHa) => x Hx Hc; exact: Hx Hc Hk.
- move=> kn u op args IHa k k' Ha Hk; f_equal.
  apply: (map_fix_Forall _ _ _ _ Ha).
  apply: (Forall_impl IHa) => x Hx Hc; exact: Hx Hc Hk.
Qed.

Lemma closedL_liftL1 k l : liftL 1 k l = l -> closedL k l.
Proof.
elim/lambda_ind_all: l k => /=.
- move=> i k [] ; case: Nat.ltb_spec => //= H E; lia.
- by move=> ids b IH k [/IH].
- move=> f args IHf IHa k [/IHf -> /forall_map_id_spec Ha] /=.
  by apply: (Forall_and_forallb _ _ _ _ IHa Ha) => x H1 H2; apply: H1.
- by [].
- move=> tag args IHa k [/forall_map_id_spec Ha].
  by apply: (Forall_and_forallb _ _ _ _ IHa Ha) => x H1 H2; apply: H1.
- move=> ci pt sc [cs bs] IHpt IHsc IHcs IHbs k [/IHpt -> /IHsc -> /forall_map_id_spec Hcs /forall_map_id_spec Hbs] /=.
  apply/andP; split.
  + by apply: (Forall_and_forallb _ _ _ _ IHcs Hcs) => x H1 H2; apply: H1.
  + apply: (Forall_and_forallb _ _ _ _ IHbs Hbs) => -[ids b] /= H1 H2; apply: H1.
    by case: H2.
- by [].
- by [].
- by move=> d c IHd IHc k [/IHd -> /IHc ->].
- by move=> na d b IHd IHb k [/IHd -> /IHb ->].
- by [].
- move=> init defs IH k [/forall_map_id_spec Hd].
  apply: (Forall_and_forallb _ _ _ _ IH Hd) => -[r ty bd] /= [H1 H2] [E1 E2].
  by rw (H1 _ E1) (H2 _ E2).
- by move=> p c IHc k [/IHc].
- move=> init defs IH k [/forall_map_id_spec Hd].
  apply: (Forall_and_forallb _ _ _ _ IH Hd) => -[ty bd] /= [H1 H2] [E1 E2].
  by rw (H1 _ E1) (H2 _ E2).
- by [].
- by [].
- move=> kn op args IHa k [/forall_map_id_spec Ha].
  by apply: (Forall_and_forallb _ _ _ _ IHa Ha) => x H1 H2; apply: H1.
- move=> args def IHa IHd k [/forall_map_id_spec Ha /IHd ->].
  by rw andbT; apply: (Forall_and_forallb _ _ _ _ IHa Ha) => x H1 H2; apply: H1.
- move=> kn u op args IHa k [/forall_map_id_spec Ha].
  by apply: (Forall_and_forallb _ _ _ _ IHa Ha) => x H1 H2; apply: H1.
Qed.

Lemma liftL_mkLlam n k ids l :
  liftL n k (mkLlam ids l) = mkLlam ids (liftL n (k + #|ids|) l).
Proof.
case: ids => [|id ids] /=; first by rw Nat.add_0_r.
case: l => //= ids' b'; do 2 f_equal; rw length_app /=; lia.
Qed.

Lemma liftL_mkLapp n k f args :
  liftL n k (mkLapp f args) = mkLapp (liftL n k f) (map (liftL n k) args).
Proof. case: args => [|a args] //=; case: f => //= f' args'; by rw map_app. Qed.

Lemma closedL_mkLlam k ids b : closedL (k + #|ids|) b -> closedL k (mkLlam ids b).
Proof.
case: ids => [|id ids] /=; first by rw Nat.add_0_r.
case: b => //= ids' b'; rw length_app /=.
by rw (_ : k + S (#|ids| + #|ids'|) = k + S #|ids| + #|ids'|); first lia.
Qed.

Lemma closedL_Lrels K a : a <= K -> forallb (closedL K) (Lrels a).
Proof. elim: a => //= a IH H; apply/andP; split; [apply/Nat.ltb_spec0; lia | apply: IH; lia]. Qed.

Lemma closedL_expand_constructor tag np a : closedL 0 (expand_constructor tag np a).
Proof.
apply: closedL_mkLlam; rw /= repeat_length.
case: a => [|a] //=; apply/andP; split; [apply/Nat.ltb_spec0; lia|].
apply: closedL_Lrels; lia.
Qed.

Lemma liftL_expand_constructor n k tag np a :
  liftL n k (expand_constructor tag np a) = expand_constructor tag np a.
Proof. apply: (liftL_closed _ 0) => //; [exact: closedL_expand_constructor | lia]. Qed.

Lemma opt_list_map_option_map {A B} (f : A -> B) l :
  map_option_out (map (option_map f) l) = option_map (map f) (map_option_out l).
Proof.
elim: l => [|[a|] l IH] //=; rw IH; by case: (map_option_out l).
Qed.

Lemma makeblock_lift n k tag np a args :
  makeblock tag np a (map (liftL n k) args) = option_map (liftL n k) (makeblock tag np a args).
Proof.
rw /makeblock length_map; case: ifP => _ /=.
  by rw liftL_mkLapp liftL_expand_constructor.
case: ifP => _ //=; by case: a.
Qed.

Lemma lambda_of_construct_lift Σ n k ind c largs :
  lambda_of_construct Σ ind c (map (option_map (liftL n k)) largs) =
  option_map (liftL n k) (lambda_of_construct Σ ind c largs).
Proof.
rw /lambda_of_construct; case: (lookup_constructor Σ ind c) => [[[mib oib] cdecl]|] //.
rw length_map; case: ifP => _.
  rw -map_skipn opt_list_map_option_map.
  case: (map_option_out _) => [args|] //=; exact: makeblock_lift.
exact: (makeblock_lift _ _ _ _ _ []).
Qed.

Lemma lambda_of_pred_lift n k p lt :
  lambda_of_pred (map_predicate_k id (lift n) k p) (option_map (liftL n (#|pcontext p| + k)) lt) =
  option_map (liftL n k) (lambda_of_pred p lt).
Proof.
rw /lambda_of_pred /=; case: ifP => _ //; case: lt => [lt|] //=.
by rw liftL_mkLlam List.length_rev length_map Nat.add_comm.
Qed.

Definition liftL_brs n k (bs : list (list aname * lambda)) :=
  map (fun '(ids, b) => (ids, liftL n (k + #|ids|) b)) bs.

Lemma lambda_of_branches_lift Σ CT n k ctors brs :
  Forall (fun br => forall k, lambda_of_term Σ CT (lift n k (bbody br)) =
                              option_map (liftL n k) (lambda_of_term Σ CT (bbody br))) brs ->
  lambda_of_branches ctors (map_branches_k (lift n) id k brs)
    (map (fun br => lambda_of_term Σ CT (bbody br)) (map_branches_k (lift n) id k brs)) =
  option_map (fun '(cs, bs) => (map (liftL n k) cs, liftL_brs n k bs))
    (lambda_of_branches ctors brs (map (fun br => lambda_of_term Σ CT (bbody br)) brs)).
Proof.
elim: brs ctors => [|br brs IH] [|cd ctors] //= HF; inversion HF as [|? ? Hbr Hbrs]; subst.
rw (Hbr (#|bcontext br| + k)).
case: (lambda_of_term Σ CT (bbody br)) => [lb|] //=.
case: ifP => // /andP [_ /Nat.eqb_spec Hlen].
rw (IH ctors Hbrs).
case: (lambda_of_branches ctors brs _) => [[cs bs]|] //=.
case: Nat.eqb_spec => Ha /=.
  by rw Hlen Ha.
by rw /= List.length_rev length_map Nat.add_comm.
Qed.

(** Lifting commutes with genlambda's lifting [lift_lam]. *)
Lemma liftL_lift_lam n m b : forall j K, j <= K ->
  liftL n (K + m) (lift_lam m j b) = lift_lam m j (liftL n K b).
Proof.
elim/lambda_ind_all: b => /=.
- move=> i j K HK; case: Nat.leb_spec => Hj /=; case: Nat.ltb_spec => Hi /=.
  all: case: Nat.ltb_spec => Hi' /=; try lia.
  all: try (case: Nat.leb_spec => Hj' /=; try lia).
  all: f_equal; lia.
- move=> ids b IH j K HK; rw liftL_mkLlam.
  by rw (_ : K + m + #|ids| = K + #|ids| + m); [lia | rw IH; [lia | rw Nat.add_comm]].
- move=> f args IHf IHa j K HK; rw liftL_mkLapp IHf // map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- by [].
- move=> tag args IHa j K HK; rw map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- move=> ci pt sc [cs bs] IHpt IHsc IHcs IHbs j K HK /=.
  rw IHpt // IHsc // !map_map; f_equal; f_equal.
  + by apply: map_ext_Forall; apply: (Forall_impl IHcs) => x Hx; apply: Hx.
  + apply: map_ext_Forall; apply: (Forall_impl IHbs) => -[ids b] /= Hx.
    rw (_ : K + m + #|ids| = K + #|ids| + m); first lia.
    by rw Hx; [lia | rw Nat.add_comm].
- by [].
- by [].
- by move=> d c IHd IHc j K HK; rw IHd // IHc.
- by move=> na d b IHd IHb j K HK; rw IHd // (IHb (S j) (S K)) //; lia.
- by [].
- move=> init defs IH j K HK; rw !map_map !length_map; f_equal.
  apply: map_ext_Forall; apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb].
  rw Ht // (_ : K + m + #|defs| = K + #|defs| + m); first lia.
  by rw Hb; [lia | rw Nat.add_comm].
- by move=> p c IHc j K HK; rw IHc.
- move=> init defs IH j K HK; rw !map_map !length_map; f_equal.
  apply: map_ext_Forall; apply: (Forall_impl IH) => -[ty bd] /= [Ht Hb].
  rw Ht // (_ : K + m + #|defs| = K + #|defs| + m); first lia.
  by rw Hb; [lia | rw Nat.add_comm].
- by [].
- by [].
- move=> kn op args IHa j K HK; rw map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- move=> args def IHa IHd j K HK; rw map_map map_map IHd //; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- move=> kn u op args IHa j K HK; rw map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
Qed.

Lemma map_liftL_Lrels n K m : m <= K -> map (liftL n K) (Lrels m) = Lrels m.
Proof.
elim: m => //= m IH H; rw IH; first lia.
by case: Nat.ltb_spec => //; lia.
Qed.

(** Two liftings commute. *)
Lemma liftL_liftL n m b : forall j K, j <= K ->
  liftL n (K + m) (liftL m j b) = liftL m j (liftL n K b).
Proof.
elim/lambda_ind_all: b => /=.
- move=> i j K HK; case: (Nat.ltb_spec i j) => Hj /=; case: (Nat.ltb_spec i K) => Hi /=.
  all: case: Nat.ltb_spec => Hi' /=; try lia.
  all: try (case: Nat.ltb_spec => Hj' /=; try lia).
  all: f_equal; lia.
- move=> ids b IH j K HK.
  by rw (_ : K + m + #|ids| = K + #|ids| + m); [lia | rw IH //; lia].
- move=> f args IHf IHa j K HK; rw IHf // map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- by [].
- move=> tag args IHa j K HK; rw map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- move=> ci pt sc [cs bs] IHpt IHsc IHcs IHbs j K HK /=.
  rw IHpt // IHsc // !map_map; f_equal; f_equal.
  + by apply: map_ext_Forall; apply: (Forall_impl IHcs) => x Hx; apply: Hx.
  + apply: map_ext_Forall; apply: (Forall_impl IHbs) => -[ids b] /= Hx.
    rw (_ : K + m + #|ids| = K + #|ids| + m); first lia.
    by rw Hx //; lia.
- by [].
- by [].
- by move=> d c IHd IHc j K HK; rw IHd // IHc.
- by move=> na d b IHd IHb j K HK; rw IHd // (IHb (S j) (S K)) //; lia.
- by [].
- move=> init defs IH j K HK; rw !map_map !length_map; f_equal.
  apply: map_ext_Forall; apply: (Forall_impl IH) => -[r ty bd] /= [Ht Hb].
  rw Ht // (_ : K + m + #|defs| = K + #|defs| + m); first lia.
  by rw Hb //; lia.
- by move=> p c IHc j K HK; rw IHc.
- move=> init defs IH j K HK; rw !map_map !length_map; f_equal.
  apply: map_ext_Forall; apply: (Forall_impl IH) => -[ty bd] /= [Ht Hb].
  rw Ht // (_ : K + m + #|defs| = K + #|defs| + m); first lia.
  by rw Hb //; lia.
- by [].
- by [].
- move=> kn op args IHa j K HK; rw map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- move=> args def IHa IHd j K HK; rw map_map map_map IHd //; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
- move=> kn u op args IHa j K HK; rw map_map map_map; f_equal.
  by apply: map_ext_Forall; apply: (Forall_impl IHa) => x Hx; apply: Hx.
Qed.

Lemma decompose_Llam_liftL n k l :
  decompose_Llam (liftL n k l) =
  let '(ids, b) := decompose_Llam l in (ids, liftL n (k + #|ids|) b).
Proof. by case: l => //= *; rw Nat.add_0_r. Qed.



Lemma lambda_of_fixdefs_length Σ CT mfix defs :
  lambda_of_fixdefs Σ CT mfix = Some defs -> #|defs| = #|mfix|.
Proof.
elim: mfix defs => [|d mfix IH] defs /=; first by case=> <-.
case: (lambda_of_term Σ CT (dtype d)) => // lt; case: (lambda_of_term Σ CT (dbody d)) => // lb.
by case E: (lambda_of_fixdefs Σ CT mfix) => [lds|] // [<-] /=; rw (IH _ E).
Qed.

Lemma lambda_of_cofixdefs_length Σ CT mfix defs :
  lambda_of_cofixdefs Σ CT mfix = Some defs -> #|defs| = #|mfix|.
Proof.
elim: mfix defs => [|d mfix IH] defs /=; first by case=> <-.
case: (lambda_of_term Σ CT (dtype d)) => // lt; case: (lambda_of_cofix_body Σ CT (dbody d) (dtype d)) => // lb.
by case E: (lambda_of_cofixdefs Σ CT mfix) => [lds|] //; case: ifP => // _ [<-] /=; rw (IH _ E).
Qed.

(** The constant case of the translation commutes with lifting (the
    dummy arguments [Lint 0] of [mask_args] are closed). *)
Lemma mask_args_lift n k mask (la : list (option lambda)) :
  mask_args mask (map (option_map (liftL n k)) la) = map (option_map (liftL n k)) (mask_args mask la).
Proof.
rw /mask_args /mapi.
have H j : mapi_rec (fun i a => if mask_keep mask i then a else Some (Lint 0))
             (map (option_map (liftL n k)) la) j =
           map (option_map (liftL n k))
             (mapi_rec (fun i a => if mask_keep mask i then a else Some (Lint 0)) la j).
  by elim: la j => //= a la IH j; rw IH; case: mask_keep.
exact: H.
Qed.

Lemma closedL_expand_prim kn op a : closedL 0 (expand_prim kn op a).
Proof. by rw /= repeat_length; apply: closedL_Lrels. Qed.

Lemma lambda_of_prim_lift n k kn op las :
  lambda_of_prim kn op (map (liftL n k) las) = liftL n k (lambda_of_prim kn op las).
Proof.
rw /lambda_of_prim length_map; case: Nat.compare => /=.
- by [].
- rw liftL_mkLapp (liftL_closed _ 0 k _ (closedL_expand_prim _ _ _)) //; lia.
- by rw liftL_mkLapp /= firstn_map skipn_map.
Qed.

Lemma closedL_expand_camlprim kn u op a : closedL 0 (expand_camlprim kn u op a).
Proof. by rw /= repeat_length; apply: closedL_Lrels. Qed.

Lemma lambda_of_camlprim_lift n k kn u op las :
  lambda_of_camlprim kn u op (map (liftL n k) las) = liftL n k (lambda_of_camlprim kn u op las).
Proof.
rw /lambda_of_camlprim length_map; case: Nat.compare => /=.
- by [].
- rw liftL_mkLapp (liftL_closed _ 0 k _ (closedL_expand_camlprim _ _ _ _)) //; lia.
- by rw liftL_mkLapp /= firstn_map skipn_map.
Qed.

Lemma lambda_of_const_lift Σ CT n k kn u la :
  lambda_of_const Σ CT kn u (map (option_map (liftL n k)) la) =
  option_map (liftL n k) (lambda_of_const Σ CT kn u la).
Proof.
rw /lambda_of_const; case: pt_op => [op|].
  case: u => [|? ?] //; rw opt_list_map_option_map; case: map_option_out => [las|] //=.
  by rw lambda_of_prim_lift.
case: pt_arr_op => [op|].
  case: levels_of_instance => [lu|] //; rw opt_list_map_option_map.
  case: map_option_out => [las|] //=.
  by rw lambda_of_camlprim_lift.
case: levels_of_instance => [lu|] //.
case: get_alias => [[kn' mask]|] //.
rw mask_args_lift opt_list_map_option_map; case: map_option_out => [las|] //=.
by rw liftL_mkLapp.
Qed.

Section LotLift.
Context (Σ : global_env) (CT : ctable).
Local Abbreviation lot := (lambda_of_term Σ CT).

Lemma spine_default h la :
  ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h ->
  lambda_of_spine Σ CT h la =
  match lot h, map_option_out la with
  | Some lf, Some las => Some (Lapp lf las)
  | _, _ => None
  end.
Proof. by case: h. Qed.

Lemma spine_default_lift n k h la :
  ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h ->
  lot (lift n k h) = option_map (liftL n k) (lot h) ->
  lambda_of_spine Σ CT (lift n k h) (map (option_map (liftL n k)) la) =
  option_map (liftL n k) (lambda_of_spine Σ CT h la).
Proof.
move=> Ha Hc Hk E.
rw (spine_default h) // spine_default ?E ?opt_list_map_option_map; try by case: h Ha Hc Hk E.
case: (lot h) => [lf|] //=; by case: (map_option_out la).
Qed.

(** The translation commutes with lifting: the translation of a term
    ([C1]), of an application spine ([C2]), of a lifted application spine
    ([C3]) and of the body of a cofixpoint ([C4]). *)
Definition C1 n t := forall k, lot (lift n k t) = option_map (liftL n k) (lot t).
Definition C2 n t := forall k la,
  lambda_of_spine Σ CT (lift n k t) (map (option_map (liftL n k)) la) =
  option_map (liftL n k) (lambda_of_spine Σ CT t la).
Definition C3 n t := forall k d la,
  lambda_of_spine_eta Σ CT d (lift n k t) (map (option_map (liftL n (k + d))) la) =
  option_map (liftL n (k + d)) (lambda_of_spine_eta Σ CT d t la).
Definition C4 n t := forall k k' T,
  lambda_of_cofix_body Σ CT (lift n k t) (lift n k' T) =
  option_map (liftL n k) (lambda_of_cofix_body Σ CT t T).

Lemma spine_eta_default d h la :
  ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h ->
  lambda_of_spine_eta Σ CT d h la =
  match lot h, map_option_out la with
  | Some lf, Some las => Some (Lapp (liftL d 0 lf) las)
  | _, _ => None
  end.
Proof. by case: h. Qed.

Lemma C3_default n h :
  ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h -> C1 n h -> C3 n h.
Proof.
move=> Ha Hc Hk E k d la.
rw (spine_eta_default d h) // spine_eta_default ?E ?opt_list_map_option_map;
  try by case: h Ha Hc Hk E.
case: (lot h) => [lf|] //=; case: (map_option_out la) => [las|] //=.
by rw (liftL_liftL n d lf 0 k) //; lia.
Qed.

Lemma eta_prod_lift n t : C1 n t -> C3 n t -> forall k k' T,
  lambda_of_eta_prod Σ CT (lift n k' T) (lift n k t) =
  option_map (liftL n k) (lambda_of_eta_prod Σ CT T t).
Proof.
move=> H1 H3 k k' T; rw /lambda_of_eta_prod /eta_prod_gen prod_arity_lift prod_names_lift.
case E: (prod_arity T) => [|d]; first exact: H1.
have := H3 k (S d) (map Some (Lrels (S d))).
rw map_map /= -/(lambda_of_spine_eta Σ CT (S d)).
have -> : map (fun x => Some (liftL n (k + S d) x)) (Lrels d) = map Some (Lrels d).
  by rw -(map_map (liftL n (k + S d)) Some) map_liftL_Lrels //; lia.
have -> : (if d <? k + S d then d else d + n) = d by case: Nat.ltb_spec => //; lia.
move=> ->; case: (lambda_of_spine_eta _ _ _ _ _) => [lb|] //=.
by rw liftL_mkLlam length_prod_names E.
Qed.

Lemma C4_nolam n t : ~~ isLambda t -> C1 n t -> C3 n t -> C4 n t.
Proof.
move=> Hl H1 H3 k k' T.
have E : forall T', lambda_of_cofix_body Σ CT t T' = lambda_of_eta_prod Σ CT T' t.
  by case: (t) Hl => // *; case: T'.
have E' : forall T', lambda_of_cofix_body Σ CT (lift n k t) T' = lambda_of_eta_prod Σ CT T' (lift n k t).
  by case: (t) Hl => //= *; case: T' => //; case: (_ <=? _).
by rw E E'; apply: eta_prod_lift.
Qed.

Lemma default_CL n h :
  ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h -> ~~ isLambda h -> C1 n h ->
  C1 n h * C2 n h * C3 n h * C4 n h.
Proof.
move=> Ha Hc Hk Hl E.
have H3 : C3 n h by apply: C3_default.
(split; [split; [split|] |]) => //; last exact: C4_nolam.
by move=> k la; apply: spine_default_lift.
Qed.

Lemma cofix_eta_ok_lift n k k' d :
  cofix_eta_ok (map_def (lift n k) (lift n k') d) = cofix_eta_ok d.
Proof. by rw /cofix_eta_ok /cofix_rarg_ok /= lam_arity_lift prod_arity_lift prod_ind_lift. Qed.

Lemma lot_lift_parray_gen n k a :
  All (C1 n) (array_value a) -> C1 n (array_default a) ->
  lot (lift n k (tPrim (primArray; primArrayModel a))) =
  option_map (liftL n k) (lot (tPrim (primArray; primArrayModel a))).
Proof.
case: a => u ty d l Hl Hd.
rw [lift _ _ _]/= !lot_tPrim_array /= length_map Hd; case: (_ <=? _) => //.
have -> : map_option_out (map lot (map (lift n k) l)) =
          option_map (map (liftL n k)) (map_option_out (map lot l)).
  move: Hl => /= Hl; elim: Hl => //= t l0 Ht _ ->; rw Ht.
  by case: (lot t) => //= ?; case: (map_option_out _).
by case: (map_option_out _) => //= ?; case: (lot d).
Qed.

Lemma lot_lift_spine n t : C1 n t * C2 n t * C3 n t * C4 n t.
Proof.
elim/term_forall_list_ind: t.
all: try (by intros; apply: default_CL).
- move=> i; apply: default_CL => // k.
  rw /=; case: Nat.leb_spec; case: Nat.ltb_spec => //= *; f_equal; f_equal; lia.
- move=> na A [[[IHA _] _] _] B [[[IHB _] _] _]; apply: default_CL => // k.
  rw /= IHA IHB; case: (lot A) => [ld|] //=; case: (lot B) => [lc|] //=.
  by rw Nat.add_1_r.
- move=> na A _ b [[[IHb _] _] IHb4].
  have E : C1 n (tLambda na A b).
    move=> k; rw /= IHb; case: (lot b) => [lb|] //=.
    by move: (liftL_mkLlam n k [na] lb) => /= ->; rw Nat.add_1_r.
  split; [split; [split => //|] |].
  + by move=> k la; apply: spine_default_lift.
  + exact: C3_default.
  + move=> k k' [] *; try exact: E.
    rw /= -/(lambda_of_cofix_body Σ CT) IHb4.
    case: (lambda_of_cofix_body _ _ _ _) => [lb|] //=.
    by move: (liftL_mkLlam n k [na] lb) => /= ->; rw Nat.add_1_r.
- move=> na d [[[IHd _] _] _] A _ b [[[IHb _] _] _]; apply: default_CL => // k.
  by rw /= IHd IHb; case: (lot d) => [ld|] //=; case: (lot b).
- move=> f a [[[_ IHf] IHf3] _] [[[IHa _] _] _].
  have E : C1 n (tApp f a).
    by move=> k; rw (lot_tApp _ _ (lift n k f)) lot_tApp IHa; exact: (IHf k [lot a]).
  have H3 : C3 n (tApp f a).
    move=> k d la; rw /= -/(lambda_of_spine_eta Σ CT d) IHa.
    rw -(IHf3 k d (option_map (liftL d 0) (lot a) :: la)) /=.
    by case: (lot a) => [x|] //=; rw (liftL_liftL n d x 0 k) //; lia.
  (split; [split; [split|] |]) => //; last exact: C4_nolam.
  by move=> k la; rw /= IHa -(IHf k (lot a :: la)).
- move=> kn u.
  have E : C1 n (tConst kn u) by move=> k; exact: (lambda_of_const_lift _ _ _ _ _ _ []).
  have H3 : C3 n (tConst kn u) by move=> k d la; exact: lambda_of_const_lift.
  (split; [split; [split|] |]) => //; last exact: C4_nolam.
  by move=> k la; exact: lambda_of_const_lift.
- move=> ind u; apply: default_CL => // k /=; by case: (levels_of_instance u).
- move=> ind c u.
  have E : C1 n (tConstruct ind c u) by move=> k; exact: (lambda_of_construct_lift _ _ _ _ _ []).
  have H3 : C3 n (tConstruct ind c u) by move=> k d la; exact: lambda_of_construct_lift.
  (split; [split; [split|] |]) => //; last exact: C4_nolam.
  by move=> k la; exact: lambda_of_construct_lift.
- move=> ci p [_ [_ [[[IHret _] _] _]]] c [[[IHc _] _] _] brs IHbrs.
  apply: default_CL => // k.
  change (lift n k (tCase ci p c brs)) with
    (tCase ci (map_predicate_k id (lift n) k p) (lift n k c) (map_branches_k (lift n) id k brs)).
  rw !lot_tCase IHc.
  case: (lot c) => [lc|] //=.
  rw /lambda_of_case; case: (lookup_inductive Σ (ci_ind ci)) => [[mib oib]|] //=.
  case: ifP => // _.
  rw [preturn _]/= IHret lambda_of_pred_lift.
  rw (lambda_of_branches_lift _ _ _ _ _ brs).
    apply: All_Forall; apply: (All_impl IHbrs) => br [_ [[[Hb _] _] _]]; exact: Hb.
  case: (lambda_of_pred p _) => [pt|] //=.
  by case: (lambda_of_branches _ _ _) => [[cs bs]|].
- move=> p c [[[IHc _] _] _]; apply: default_CL => // k.
  by rw /= IHc; case: (lot c).
- move=> mfix i IH.
  have Hd m k : lambda_of_fixdefs Σ CT (map (map_def (lift n k) (lift n (m + k))) mfix) =
      option_map (map (fun '(mk_lfixdef r ty bd) => mk_lfixdef r (liftL n k ty) (liftL n (k + m) bd)))
        (lambda_of_fixdefs Σ CT mfix).
    elim: IH => [|d mfix' [[[[IHt _] _] _] [[[IHb _] _] _]] _ IHm] //=.
    rw IHt IHb IHm; case: (lot (dtype d)) => [lt|] //=; case: (lot (dbody d)) => [lb|] //=.
    case: (lambda_of_fixdefs Σ CT mfix') => [lds|] //=.
    by rw (Nat.add_comm m k).
  apply: default_CL => // k.
  change (lift n k (tFix mfix i)) with
    (tFix (map (map_def (lift n k) (lift n (#|mfix| + k))) mfix) i).
  rw !lot_tFix Hd.
  case E: (lambda_of_fixdefs Σ CT mfix) => [defs|] //=.
  by rw (lambda_of_fixdefs_length _ _ _ _ E).
- move=> mfix i IH.
  have Hd m k : lambda_of_cofixdefs Σ CT (map (map_def (lift n k) (lift n (m + k))) mfix) =
      option_map (map (fun '(ty, bd) => (liftL n k ty, liftL n (k + m) bd)))
        (lambda_of_cofixdefs Σ CT mfix).
    elim: IH => [|d mfix' [[[[IHt _] _] _] [_ IHb]] _ IHm] //=.
    rw IHt IHb IHm; case: (lot (dtype d)) => [lt|] //=.
    case: (lambda_of_cofix_body Σ CT (dbody d) (dtype d)) => [lb|] //=.
    case: (lambda_of_cofixdefs Σ CT mfix') => [lds|] //=.
    rw (cofix_eta_ok_lift n k (m + k) d); case: ifP => //= _.
    by rw (Nat.add_comm m k).
  apply: default_CL => // k.
  change (lift n k (tCoFix mfix i)) with
    (tCoFix (map (map_def (lift n k) (lift n (#|mfix| + k))) mfix) i).
  rw !lot_tCoFix Hd.
  case E: (lambda_of_cofixdefs Σ CT mfix) => [defs|] //=.
  by rw (lambda_of_cofixdefs_length _ _ _ _ E).
- move=> [? [i|f|str|a]] /= Hp; apply: default_CL => // k.
  case: Hp => _ [[[[Hd _] _] _] Hl]; apply: lot_lift_parray_gen Hd.
  by apply: (All_impl Hl) => t [[[H _] _] _].
Qed.

Lemma lot_lift_aux n k t :
  lot (lift n k t) = option_map (liftL n k) (lot t).
Proof. exact: (lot_lift_spine n t).1.1.1. Qed.

(** The array literals: their translation commutes with lifting. *)
Lemma lot_lift_parray n k a :
  lot (lift n k (tPrim (primArray; primArrayModel a))) =
  option_map (liftL n k) (lot (tPrim (primArray; primArrayModel a))).
Proof. exact: lot_lift_aux. Qed.

End LotLift.

(** The translation commutes with lifting. *)
Lemma lot_lift Σ CT n k t :
  lambda_of_term Σ CT (lift n k t) = option_map (liftL n k) (lambda_of_term Σ CT t).
Proof. exact: lot_lift_aux. Qed.

Lemma lot_closed Σ CT k t l : closedn k t -> lambda_of_term Σ CT t = Some l -> closedL k l.
Proof.
move=> Hc E; apply: closedL_liftL1.
have := lot_lift Σ CT 1 k t; rw lift_closed // E /= => -[] //.
Qed.



(** ** Instances of the size of their universe context ([insts_ok]) *)

Section InstsOk.
Context (Σ : global_env).

Lemma insts_ok_mkApps h args :
  insts_ok Σ (mkApps h args) = insts_ok Σ h && forallb (insts_ok Σ) args.
Proof. by elim: args h => [|a args IH] h /=; [rw andbT | rw IH /= andbA]. Qed.

Lemma insts_ok_lift n k t : insts_ok Σ (lift n k t) = insts_ok Σ t.
Proof.
elim/term_forall_list_ind: t n k => //=.
- by move=> _ A IHA B IHB n k; rw IHA IHB.
- by move=> _ A IHA B IHB n k; rw IHA IHB.
- by move=> _ A IHA B IHB C IHC n k; rw IHA IHB IHC.
- by move=> A B IHA IHB n k; rw IHA IHB.
- move=> _ p [_ [_ IHp]] c IHc brs IHb n k; rw IHp IHc forallb_map; congr (_ && _).
  by elim: IHb => //= br l [_ Hb] _ IH; rw Hb IH.
- move=> m _ IH n k; rw forallb_map; move: (#|m| + k) => j.
  by elim: IH => //= d l [H1 H2] _ IH; rw H1 H2 IH.
- move=> m _ IH n k; rw forallb_map; move: (#|m| + k) => j.
  by elim: IH => //= d l [H1 H2] _ IH; rw H1 H2 IH.
- move=> [? [i|f|s|a]] //= [_ [IHd IHl]] n k; rw IHd forallb_map; congr (_ && _).
  by elim: IHl => //= x l Hx _ ->; rw Hx.
Qed.

Lemma insts_ok_rels n : forallb (insts_ok Σ) (rels n).
Proof. by elim: n => //= n ->; rw andbT. Qed.

Lemma insts_ok_subst_inv s k t : insts_ok Σ (subst s k t) -> insts_ok Σ t.
Proof.
elim/term_forall_list_ind: t k => //=.
- by move=> _ A IHA B IHB k /andP [/IHA -> /IHB ->].
- by move=> _ A IHA B IHB k /andP [/IHA -> /IHB ->].
- by move=> _ A IHA B IHB C IHC k /andP [/andP [/IHA -> /IHB ->] /IHC ->].
- by move=> A B IHA IHB k /andP [/IHA -> /IHB ->].
- move=> _ p [_ [_ IHp]] c IHc brs IHb k /andP [/andP [/IHp -> /IHc ->]] /=.
  rw forallb_map; move: (#|pcontext p| + k) => j.
  by elim: IHb => //= br l [_ Hb] _ IH /andP [/Hb -> /IH ->].
- move=> m _ IH k; rw forallb_map; move: (#|m| + k) => j.
  by elim: IH => //= d l [H1 H2] _ IH /andP [/andP [/H1 -> /H2 ->] /IH ->].
- move=> m _ IH k; rw forallb_map; move: (#|m| + k) => j.
  by elim: IH => //= d l [H1 H2] _ IH /andP [/andP [/H1 -> /H2 ->] /IH ->].
- move=> [? [i|f|s0|a]] //= [_ [IHd IHl]] k /andP []; rw forallb_map => Hl /IHd ->; rw andbT.
  by elim: IHl Hl => //= x l Hx _ IH /andP [/Hx -> /IH].
Qed.

End InstsOk.
(** ** The body of a cofixpoint: the translation of its eta-expansion *)

Section CofixBody.
Context (Σ : global_env) (CT : ctable).
Local Abbreviation lot := (lambda_of_term Σ CT).

Lemma mkLlam_cons1 na ns x : mkLlam [na] (mkLlam ns x) = mkLlam (na :: ns) x.
Proof. by case: ns => [|a l] //; case: x. Qed.

(** The lifted spine is the spine of the lifted term. *)
Lemma lambda_of_spine_eta_eq d t la :
  lambda_of_spine_eta Σ CT d t la = lambda_of_spine Σ CT (lift0 d t) la.
Proof.
have Hdef h l : ~~ isApp h -> ~~ isConstruct h -> ~~ isConst h ->
    lambda_of_spine_eta Σ CT d h l = lambda_of_spine Σ CT (lift0 d h) l.
  move=> Ha Hc Hk; rw spine_eta_default // (spine_default _ _ (lift0 d h)); try (by case: h Ha Hc Hk).
  by rw lot_lift; case: (lot h).
elim: t la => //; try (by move=> *; apply: Hdef).
move=> f IHf a _ la.
by rw /= -/(lambda_of_spine_eta Σ CT d) IHf lot_lift.
Qed.

Lemma lot_prod_lams T X :
  lot (prod_lams T X) = option_map (mkLlam (prod_names T)) (lot X).
Proof.
elim: T => //=; try (by move=> *; case: (lot X)).
move=> na A _ B ->; case: (lot X) => [x|] //.
exact: (f_equal Some (mkLlam_cons1 na (prod_names B) x)).
Qed.

Lemma lambda_of_eta_prod_eq T t : lambda_of_eta_prod Σ CT T t = lot (eta_prod T t).
Proof.
rw /lambda_of_eta_prod /eta_prod_gen /eta_prod; case E: (prod_arity T) => [|d] //.
rw lot_prod_lams lot_mkApps_spine // map_lot_rels -lambda_of_spine_eta_eq.
by rw /lambda_of_spine_eta; case: (spine_eta_gen _ _ _ _ _ _).
Qed.

Lemma cofix_body_nolam t T :
  ~~ isLambda t -> lambda_of_cofix_body Σ CT t T = lambda_of_eta_prod Σ CT T t.
Proof. by case: t => // *; case: T. Qed.

Lemma eta_expand_syn_nolam t T : ~~ isLambda t -> eta_expand_syn T t = eta_prod T t.
Proof. by case: t => // *; case: T. Qed.

(** Nothing is added to a body that has as many abstractions as its type
    has products. *)
Lemma eta_expand_syn_id t : forall T, lam_arity t = prod_arity T -> eta_expand_syn T t = t.
Proof.
elim: t; try (by move=> *; rw eta_expand_syn_nolam // eta_prod_0).
move=> na A _ b IHb T; case: T => //= na' A' B [E].
by rw IHb.
Qed.

(** [Translate.lambda_of_cofix_body] is the translation of the expanded
    body. *)
Lemma lambda_of_cofix_body_eq t T :
  lambda_of_cofix_body Σ CT t T = lot (eta_expand_syn T t).
Proof.
elim: t T; try (by move=> *; rw cofix_body_nolam // eta_expand_syn_nolam // lambda_of_eta_prod_eq).
move=> na A _ b IHb T.
case: T; try (by move=> *; rw -lambda_of_eta_prod_eq).
by move=> na' A' B; rw /= -/(lambda_of_cofix_body Σ CT) IHb.
Qed.

(** It only reads the products of the type: genlambda passes the type
    lifted by the number of cofixpoints of the block. *)
Lemma eta_expand_syn_code_lift n k t T :
  lambda_of_cofix_body Σ CT t (lift n k T) = lambda_of_cofix_body Σ CT t T.
Proof.
have He : forall T k u, lambda_of_eta_prod Σ CT (lift n k T) u = lambda_of_eta_prod Σ CT T u.
  by move=> T' k' u; rw /lambda_of_eta_prod /eta_prod_gen prod_arity_lift prod_names_lift.
elim: t T k; try (by move=> *; rw !cofix_body_nolam).
move=> na A _ b IHb T k.
have Hnp : forall T', ~~ isProd T' ->
    lambda_of_cofix_body Σ CT (tLambda na A b) T' = lambda_of_eta_prod Σ CT T' (tLambda na A b).
  by case.
case HT: (isProd T).
- by case: T HT => // na' A' B _; rw /= -/(lambda_of_cofix_body Σ CT) IHb.
- rw (Hnp T) ?HT // (Hnp (lift n k T)) ?He //.
  by case: (T) HT.
Qed.

Lemma lambda_of_cofix_body_lift_eq n t T :
  lambda_of_cofix_body Σ CT t T = lot (eta_expand_syn (lift0 n T) t).
Proof. by rw -lambda_of_cofix_body_eq eta_expand_syn_code_lift. Qed.

(** The code of the body [t] of a cofixpoint of type [T]: one abstraction
    over the [prod_arity T] products of [T] of the code of a term [u], to
    which [t] applied to that many variables reduces. *)
Lemma cofix_body_view t T l :
  lambda_of_cofix_body Σ CT t T = Some l -> lam_arity t <= prod_arity T ->
  exists u ns x, lot u = Some x /\ l = mkLlam ns x /\ #|ns| = prod_arity T /\
    sred Σ (mkApps (lift0 (prod_arity T) t) (rels (prod_arity T))) u /\
    size u <= size t + (prod_arity T + prod_arity T) /\ (insts_ok Σ t -> insts_ok Σ u).
Proof.
have Hnl : forall t T l, lambda_of_eta_prod Σ CT T t = Some l ->
    exists u ns x, lot u = Some x /\ l = mkLlam ns x /\ #|ns| = prod_arity T /\
      sred Σ (mkApps (lift0 (prod_arity T) t) (rels (prod_arity T))) u /\
      size u <= size t + (prod_arity T + prod_arity T) /\ (insts_ok Σ t -> insts_ok Σ u).
{ move=> {}t {}T {}l; rw lambda_of_eta_prod_eq /eta_prod.
  case E: (prod_arity T) => [|d].
  - move=> El; exists t, [], l; split => //; split => //; split => //.
    by rw /= lift0_id; split; [exact: sred_refl | split; [lia|]].
  - rw lot_prod_lams; case Ex: (lot _) => [x|] //= [<-].
    exists (mkApps (lift0 (S d) t) (rels (S d))), (prod_names T), x.
    split => //; split => //; split; first by rw length_prod_names.
    split; first exact: sred_refl.
    split; first by rw size_mkApps size_lift list_size_rels.
    by rw insts_ok_mkApps insts_ok_lift insts_ok_rels andbT. }
elim: t T l; try (by move=> *; apply: Hnl; rw -cofix_body_nolam).
move=> na A _ b IHb T l.
case: T; try (by move=> *; simpl in *; lia).
move=> na' A' B /=; rw -/(lambda_of_cofix_body Σ CT).
case E: (lambda_of_cofix_body Σ CT b B) => [lb|] // [<-] Hle.
have [u [ns [x [Eu [-> [Hn [Hr [Hs Hi]]]]]]]] := IHb _ _ E ltac:(lia).
exists u, (na :: ns), x; split => //; split; first exact: mkLlam_cons1.
split; first by rw /= Hn.
split; last by split; [lia | move=> /andP [_ /Hi]].
exact: sred_trans (sred_lam_rels _ na A b _) Hr.
Qed.

(** The cofixpoints of a block: the code of each body is the translation
    of its expansion along its type lifted over the block, as genlambda
    builds it. *)
Lemma lambda_of_cofixdefs_eq n mfix defs :
  lambda_of_cofixdefs Σ CT mfix = Some defs ->
  Forall2 (fun d ld => lot (dtype d) = Some ld.1 /\
                       lot (eta_expand_syn (lift0 n (dtype d)) (dbody d)) = Some ld.2 /\
                       cofix_eta_ok d) mfix defs.
Proof.
elim: mfix defs => [|d mfix IH] defs /=; first by case=> <-.
case Et: (lot (dtype d)) => [lt|] //.
case Eb: (lambda_of_cofix_body Σ CT (dbody d) (dtype d)) => [lb|] //.
case Ed: (lambda_of_cofixdefs Σ CT mfix) => [lds|] //; case: ifP => // Hok [<-].
constructor; last exact: IH.
by rw -lambda_of_cofix_body_lift_eq.
Qed.

End CofixBody.

End PrimTable.
