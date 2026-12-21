(** * Eta: typed terms are safe

    [typing_x_safe_proof]: a term typed in the extended system is [safe]
    (EtaDefs.v): at no stack position is a lambda a match scrutinee, a
    projected term or the recursive argument of an applied fixpoint, and
    no literal is applied.

    The proof goes through a structural boolean [safe_all] ([safe_here]
    at every node a stack reaches), which implies [safe] ([safe_all_safe],
    by induction on the stack) and holds of typed terms ([typing_x_safe_all],
    by the structural induction [RewTypingInd.typing_gen_ind_fixed]). At a
    node, typing discriminates: a match scrutinee, a projected term and
    the recursive argument of an applied fixpoint
    ([rmb_wf_fixpoint_spine]) have an applied inductive type, a lambda a
    product type ([rmb_prod_ind]); an applied term has a product type, a
    literal a primitive type ([prim_type_prod_x]: a primitive type is not
    convertible to a product, since no rule rewrites its constant,
    [re_prim_type], and it has no body).

    The statement needs [rew_rules_eta R] (for [re_prim_type]): without
    it, a rule [int ⇝ nat -> nat] would satisfy [rew_rules_ok] and type
    the applied literal [tApp (tPrim 5) 0]. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec PCUICEquality
     PCUICPosition.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import RewRules RewTyping RewTypingInd RewMetaRed RewMetaInj RewMeta
     RewMetaProved EtaDefs.
Import ListNotations.

Set Default Goal Selector "!".

(** ** [safe_all]: [safe_here] at every node a stack reaches *)

Fixpoint safe_all (t : term) : bool :=
  safe_here t &&
  match t with
  | tProd _ A B | tLambda _ A B => safe_all A && safe_all B
  | tLetIn _ d A b => safe_all d && safe_all A && safe_all b
  | tApp f a => safe_all f && safe_all a
  | tCase _ p c brs =>
      forallb safe_all p.(pparams) && safe_all p.(preturn) && safe_all c &&
      forallb (fun br => safe_all br.(bbody)) brs
  | tProj _ c => safe_all c
  | tFix mfix _ | tCoFix mfix _ =>
      forallb (fun d => safe_all d.(dtype) && safe_all d.(dbody)) mfix
  | tPrim p =>
      match p.π2 return bool with
      | primArrayModel a =>
          safe_all a.(array_type) && safe_all a.(array_default) &&
          forallb safe_all a.(array_value)
      | _ => true
      end
  | _ => true
  end.

Lemma safe_all_here t : safe_all t -> safe_here t.
Proof.
move=> h; case: t h => *;
  match goal with H : is_true (safe_all _) |- _ => by case/andP: H end.
Qed.

Lemma safe_all_fill u se : safe_all (fill_hole u se) -> safe_all u.
Proof.
move=> h; case: se h => *; repeat match goal with
  | x : mfix_hole |- _ => destruct x as [[? []] ?]
  | x : branches_hole |- _ => destruct x as [[? []] ?]
  | x : predicate_hole |- _ => destruct x end;
  match goal with H : is_true (safe_all _) |- _ => move: H end;
  rw /= ?forallb_app /= => h;
  repeat match goal with H : is_true (_ && _) |- _ => case/andP: H => ? ? end; done.
Qed.

Lemma safe_all_zipc u π : safe_all (zipc u π) -> safe_all u.
Proof. by elim: π u => [|se π ih] u //= /ih /safe_all_fill. Qed.

Lemma safe_all_safe t : safe_all t -> safe t.
Proof. by move=> h π u e; subst t; apply/safe_all_here/(safe_all_zipc _ π). Qed.

(** ** Discrimination: a primitive type is not a product *)

Section Discr.
Context `{R : rew_rules} {cf : checker_flags}.

Lemma prim_type_prod_x (HR : rew_rules_ok R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ pb cst cdecl
    p na A B :
  rew_env Σ -> declared_constant Σ cst cdecl -> primitive_invariants (prim_val_tag p) cdecl ->
  (forall ui args' u', rew_step Σ (mkApps (tConst cst ui) args') u' -> False) ->
  ws_cumul_pb_x pb Σ Γ (prim_type p cst) (tProd na A B) -> False.
Proof.
move=> hE hd hinv hn h.
have [ui [args0 ep]] := prim_type_mkApps p cst; rw ep in h.
have [v [v' [hv hv' hc]]] := ws_x_red Σ (wfΣ := wfΣ) Γ pb _ _ hE h.
have [args1 [? _]] := invert_redx_axiom HR Σ Γ cst ui args0 v hE
  (primitive_invariants_no_body Σ (wfΣ := wfΣ) _ _ _ hd hinv) hn hv; subst v.
have [A1 [B1 [? _ _]]] := invert_redx_prod HR Σ (wfΣ := wfΣ) Γ na A B v' hE hv'; subst v'.
move: hc; clear hv; case: args1 => [|a l] /=; first by move=> hc; inversion hc.
elim: l (tConst cst ui) a => [|x l ih] f a /=; first by move=> hc; inversion hc.
exact: ih.
Qed.

End Discr.

(** ** Typed terms are safe *)

Section Typed.
Context `{R : rew_rules} {cf : checker_flags}.

(** A term of an applied inductive type is not a lambda. *)
Lemma typed_ind_not_lambda (MB : rew_meta R) (Σ : global_env_ext) {wfΣ : wf Σ} Γ c ind u args :
  rew_env Σ -> Σ ;;; Γ |-x c : mkApps (tInd ind u) args -> ~~ isLambda c.
Proof.
move=> hE; case: c => //= na A b /(rmb_inversion_Lambda MB Σ _ _ _ _ _ hE) [B [_ _ h]].
case: (rmb_prod_ind MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ _ _ hE h).
Qed.

(** An application: its head is no literal, and the recursive argument of
    an applied fixpoint is no lambda. *)
Lemma typed_app_safe_here (MB : rew_meta R) (HE : rew_rules_eta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ f a T :
  rew_env Σ -> Σ ;;; Γ |-x tApp f a : T -> safe_here (tApp f a).
Proof.
move=> hE ht.
have hfix : forall mfix idx args,
    decompose_app (tApp f a) = (tFix mfix idx, args) -> fix_rec_arg_ok mfix idx args.
{ move=> mfix idx args /decompose_app_inv e; rw e in ht.
  have [A [hA hsp]] := rmb_inversion_mkApps MB Σ _ _ _ _ hE ht.
  have [decl [_ hnth htys _ hwf hcum]] := rmb_inversion_Fix MB Σ _ _ _ _ hE hA.
  rw /fix_rec_arg_ok hnth.
  have hty : isType_x Σ Γ (dtype decl).
  { apply: isTypeRel_x_isType_x; exact: (nth_error_all hnth htys). }
  have hsp' := rmb_typing_spine_strengthen MB Σ _ _ _ _ _ hE hsp hty hcum.
  have := rmb_wf_fixpoint_spine MB Σ (wfΣ := wfΣ) _ _ _ _ _ _ hE hwf hnth hty (hsp' wfΣ).
  case: (nth_error args (rarg decl)) => // arg [ind [u [indargs [harg _]]]].
  exact: (typed_ind_not_lambda MB Σ (wfΣ := wfΣ) _ _ _ _ _ hE harg). }
have hprim : forall p, f <> tPrim p.
{ move=> p ef; subst f.
  have [na [A [B [hf _ _]]]] := rmb_inversion_App MB Σ (wfΣ := wfΣ) _ _ _ _ hE ht.
  have [k [cdecl [_ _ hd hinv _ hc]]] := rmb_inversion_Prim MB Σ (wfΣ := wfΣ) _ _ _ hE hf.
  apply: (prim_type_prod_x (rm_ok MB) Σ _ _ _ _ _ _ _ _ hE hd hinv _ hc).
  move=> ui args' u'; exact: re_prim_type HE Σ k cdecl _ ui args' u' wfΣ hE hd hinv. }
move: hfix hprim; rw /safe_here; case: (decompose_app (tApp f a)) => h args.
clear ht => hfix hp.
case: f hp => *; first [
    by match goal with H : forall p, _ <> tPrim p |- _ => case: (H _ erefl) end
  | by case: h hfix => // m0 i0 /(_ m0 i0 args erefl)].
Qed.

Lemma typing_x_safe_all (MB : rew_meta R) (HE : rew_rules_eta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ t T :
  rew_env Σ -> Σ ;;; Γ |-x t : T -> safe_all t.
Proof.
move=> hE ht.
refine (snd (typing_gen_ind_fixed cumulx Σ (fun _ t _ => safe_all t)
  (fun _ j => lift_wfb_term safe_all j) (fun _ => True)
  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ t T ht)).
- (* judgments *)
  move=> Γ' j [Htm [s [[_ Hty] _]]].
  rw /lift_wfb_term Hty andbT.
  by case: (j_term j) Htm => //= tm [_ ->].
- by [].
- by [].
- by [].
- (* Prod *)
  by move=> Γ' _ na A B s1 s2 _ _; rw /lift_wfb_term /= => -> _ ->.
- (* Lambda *)
  by move=> Γ' _ na A b bty _ _; rw /lift_wfb_term /= => -> _ ->.
- (* LetIn *)
  by move=> Γ' _ na b B b' B' _ _; rw /lift_wfb_term /= => /andP [-> ->] _ ->.
- (* App *)
  move=> Γ' _ t0 na A B u s _ hP _ ht0 st0 hu su.
  have ht' : Σ ;;; Γ' |-x tApp t0 u : B {0 := u} by econstructor; eassumption.
  change (safe_here (tApp t0 u) && (safe_all t0 && safe_all u)).
  by rw (typed_app_safe_here MB HE Σ _ _ _ _ hE ht') st0 su.
- by [].
- by [].
- by [].
- (* Case *)
  move=> Γ' _ ci p c brs indices ps mdecl idecl isdecl _ _ _ predctx _ _ _ _ hret _ _ _ ii
    hc sc _ ptm _ hbrs /=.
  rw hret sc /= (typed_ind_not_lambda MB Σ (wfΣ := wfΣ) _ _ _ _ _ hE hc) /= andbT.
  apply/andP; split.
  + rw andbT.
    suff : forallb safe_all (pparams p ++ indices) by rw forallb_app => /andP [].
    elim: ii => [|na t0 i inst Δ [_ hi] _ ih|na b t0 inst Δ _ ih] //=.
    by rw hi ih.
  + by elim: hbrs => //= i cdecl br cdecls brs' [_ [_ [[_ hb] _]]] _ ->; rw hb.
- (* Proj *)
  move=> Γ' _ p c u mdecl idecl cdecl pdecl isdecl args _ hc sc _ /=.
  by rw sc (typed_ind_not_lambda MB Σ (wfΣ := wfΣ) _ _ _ _ _ hE hc).
- (* Fix *)
  move=> Γ' _ mfix n decl types _ _ _ _ a0 _ b _ /=.
  elim: (All_mix a0 b) => //= d l [ht' hb] _ ->.
  move: ht' hb; rw /on_def_type /on_def_body /lift_wfb_term /= => -> /andP [-> _] //.
- (* CoFix *)
  move=> Γ' _ mfix n decl types _ _ _ _ a0 _ b _ /=.
  elim: (All_mix a0 b) => //= d l [ht' hb] _ ->.
  move: ht' hb; rw /on_def_type /on_def_body /lift_wfb_term /= => -> /andP [-> _] //.
- (* Prim *)
  move=> Γ' _ p prim_ty cdecl _ _ _ _ _ X1.
  destruct p as [[] pv]; depelim pv => //=; depelim X1.
  by rw /= hty hdef /=; solve_all.
- (* Cumul *)
  by [].
Qed.

Lemma typing_x_safe_proof (MB : rew_meta R) (HE : rew_rules_eta R) (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ t T :
  rew_env Σ -> Σ ;;; Γ |-x t : T -> safe t.
Proof. by move=> hE /(typing_x_safe_all MB HE Σ Γ t T hE) /safe_all_safe. Qed.

End Typed.
