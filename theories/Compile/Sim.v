(** * Correctness of the bytecode compiler (M1 slice): L1 -> L2 simulation

    Running the code [compile_lam] produces for a lambda term on the
    abstract machine (Machine.v) simulates its evaluation in L1 (Eval.v).
    The proof is forward, in the style of Leroy's ZINC/CompCert compiler
    proofs; the emission layer (SimEmit.v) handles the peephole optimiser.

    - Side conditions on terms ([wf_lam]): constant tags are immediate
      ([is_immed]), block tags are in [1, 245) (no nested blocks), fewer
      than 245 non-constant and 2^24 constant branches, non-empty binders,
      applications and blocks, and scoping.
    - The arity of a matched block must be the number of binders of its
      branch: on well-typed terms this follows from typing; here [eval_ok]
      is [eval] with this condition as an extra premise (deviation, see
      PLAN.md).
    - [vrel]: the value relation; [env_rel]: environments (stack variable
      [i] is [sp[sz - in_stack[i]]], free variable at table position [q] is
      environment field [2 + q]).
    - Motives: [eval] forward, ending at the continuation ([matchk]) or, for
      continuations that return ([ret_drop]), at the state after RETURN;
      [apply] from a normalised entry state (after RESTART for a partial
      closure, ACCUMULATE for an accumulator). *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Lambda Require Import Syntax.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit SimEmit.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

Module L := VMC.Lambda.Eval.

(** ** Side conditions on terms *)

Fixpoint wf_lam (n : nat) (t : lambda) : bool :=
  match t with
  | Lrel i => i <? n
  | Llam ids b => (0 <? #|ids|) && wf_lam (#|ids| + n) b
  | Lapp f args => (0 <? #|args|) && wf_lam n f && forallb (wf_lam n) args
  | Lint tag => is_immed tag
  | Lmakeblock tag args =>
      (1 <=? tag) && (tag <? last_non_constant_constructor_tag) &&
      (0 <? #|args|) && forallb (wf_lam n) args
  | Lcase ci sc brs =>
      wf_lam n sc &&
      (Z.of_nat #|constant_branches brs| <? 2 ^ 24)%Z &&
      (#|nonconstant_branches brs| <? last_non_constant_constructor_tag) &&
      forallb (wf_lam n) (constant_branches brs) &&
      forallb (fun '(ids, b) => wf_lam (#|ids| + n) b) (nonconstant_branches brs)
  end.

(** ** Evaluation with matching block arities

    [eval] (Eval.v) with the extra premise [#|ids| = #|vs|] in the rule of
    a match on a block. The VM relies on it (PUSHFIELDS pushes [#|ids|]
    fields); on well-typed terms it is a consequence of typing. *)
Inductive eval_ok : L.env -> lambda -> L.value -> Prop :=
| ok_rel ρ n v :
    nth_error ρ n = Some v ->
    eval_ok ρ (Lrel n) v
| ok_lam ρ ids b :
    eval_ok ρ (Llam ids b) (L.Vclos ρ #|ids| b)
| ok_app ρ f args vf vs v :
    eval_args_ok ρ args vs ->
    eval_ok ρ f vf ->
    apply_ok vf vs v ->
    eval_ok ρ (Lapp f args) v
| ok_int ρ tag :
    eval_ok ρ (Lint tag) (L.Vint tag)
| ok_makeblock ρ tag args vs :
    eval_args_ok ρ args vs ->
    eval_ok ρ (Lmakeblock tag args) (L.Vblock tag vs)
| ok_case_int ρ ci sc brs tag b v :
    eval_ok ρ sc (L.Vint tag) ->
    nth_error (constant_branches brs) tag = Some b ->
    eval_ok ρ b v ->
    eval_ok ρ (Lcase ci sc brs) v
| ok_case_block ρ ci sc brs tag vs ids b v :
    eval_ok ρ sc (L.Vblock tag vs) ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    #|ids| = #|vs| ->
    eval_ok (List.rev vs ++ ρ) b v ->
    eval_ok ρ (Lcase ci sc brs) v
| ok_case_accu ρ ci sc brs a args :
    eval_ok ρ sc (L.Vaccu a args) ->
    eval_ok ρ (Lcase ci sc brs) (L.Vaccu (L.Aswitch (L.Vaccu a args) ci ρ brs) [])

with eval_args_ok : L.env -> list lambda -> list L.value -> Prop :=
| ok_args_nil ρ : eval_args_ok ρ [] []
| ok_args_cons ρ l ls v vs :
    eval_ok ρ l v -> eval_args_ok ρ ls vs -> eval_args_ok ρ (l :: ls) (v :: vs)

with apply_ok : L.value -> list L.value -> L.value -> Prop :=
| ok_apply_exact ρ n b vs v :
    vs <> [] -> #|vs| = n ->
    eval_ok (List.rev vs ++ ρ) b v ->
    apply_ok (L.Vclos ρ n b) vs v
| ok_apply_partial ρ n b vs :
    vs <> [] -> #|vs| < n ->
    apply_ok (L.Vclos ρ n b) vs (L.Vclos (List.rev vs ++ ρ) (n - #|vs|) b)
| ok_apply_over ρ n b vs1 vs2 v1 v :
    vs1 <> [] -> #|vs1| = n -> vs2 <> [] ->
    eval_ok (List.rev vs1 ++ ρ) b v1 ->
    apply_ok v1 vs2 v ->
    apply_ok (L.Vclos ρ n b) (vs1 ++ vs2) v
| ok_apply_accu a args vs :
    vs <> [] ->
    apply_ok (L.Vaccu a args) vs (L.Vaccu a (args ++ vs)).

Scheme eval_ok_mut := Induction for eval_ok Sort Prop
  with eval_args_ok_mut := Induction for eval_args_ok Sort Prop
  with apply_ok_mut := Induction for apply_ok Sort Prop.

Lemma eval_ok_eval :
  (forall ρ t v, eval_ok ρ t v -> L.eval ρ t v) /\
  (forall ρ ts vs, eval_args_ok ρ ts vs -> L.eval_args ρ ts vs) /\
  (forall f vs v, apply_ok f vs v -> L.apply f vs v).
Proof.
split; [|split].
- apply: (eval_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
- apply: (eval_args_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
- apply: (apply_ok_mut (fun ρ t v _ => L.eval ρ t v) (fun ρ ts vs _ => L.eval_args ρ ts vs)
                      (fun f vs v _ => L.apply f vs v)); by econstructor; eauto.
Qed.

(** ** Induction on terms *)

Lemma lambda_ind' (P : lambda -> Prop) :
  (forall n, P (Lrel n)) ->
  (forall ids b, P b -> P (Llam ids b)) ->
  (forall f args, P f -> Forall P args -> P (Lapp f args)) ->
  (forall tag, P (Lint tag)) ->
  (forall tag args, Forall P args -> P (Lmakeblock tag args)) ->
  (forall ci sc brs, P sc -> Forall P (constant_branches brs) ->
     Forall (fun p => P p.2) (nonconstant_branches brs) -> P (Lcase ci sc brs)) ->
  forall t, P t.
Proof.
move=> Hrel Hlam Happ Hint Hmb Hcase.
fix IH 1 => -[n|ids b|f args|tag|tag args|ci sc [cs bs]].
- exact: Hrel.
- exact: Hlam (IH b).
- apply: Happ (IH f) _.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- exact: Hint.
- apply: Hmb.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hcase (IH sc) _ _.
  + exact: ((fix F l : Forall P l :=
               match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) cs).
  + exact: ((fix F (l : list (list aname * lambda)) : Forall (fun p => P p.2) l :=
               match l with
               | [] => Forall_nil _
               | a :: l => Forall_cons _ (IH a.2) (F l)
               end) bs).
Qed.

(** ** The compiler state *)

Definition fv_ok (st : cstate) : Prop := size (cs_fv st) = #|fv_rev (cs_fv st)|.

(** [st'] extends [st]: more free variables (consed on [fv_rev]), more
    function codes, more labels. *)
Definition st_le (st st' : cstate) : Prop :=
  (exists new, fv_rev (cs_fv st') = new ++ fv_rev (cs_fv st)) /\
  (exists fs, cs_funs st' = fs ++ cs_funs st) /\ cs_lbl st <= cs_lbl st'.

Lemma st_le_refl st : st_le st st.
Proof. by split; [exists []|split; [exists []|]]. Qed.

Lemma st_le_trans st1 st2 st3 : st_le st1 st2 -> st_le st2 st3 -> st_le st1 st3.
Proof.
move=> [[n1 E1] [[f1 F1] L1]] [[n2 E2] [[f2 F2] L2]].
split; first by exists (n2 ++ n1); rw E2 E1 app_assoc.
split; first by exists (f2 ++ f1); rw F2 F1 app_assoc.
lia.
Qed.

Definition mono {A} (m : M A) : Prop :=
  forall st a st', m st = (a, st') -> fv_ok st -> st_le st st' /\ fv_ok st'.

Lemma bind_inv {A B} (m : M A) (f : A -> M B) st b st' :
  bind m f st = (b, st') -> exists a st1, m st = (a, st1) /\ f a st1 = (b, st').
Proof. by rw /bind; case: (m st) => a st1 E; exists a, st1. Qed.

Lemma mono_ret {A} (a : A) : mono (ret a).
Proof. by move=> st a' st' [_ <-]; split => //; exact: st_le_refl. Qed.

Lemma mono_bind {A B} (m : M A) (f : A -> M B) :
  mono m -> (forall a, mono (f a)) -> mono (bind m f).
Proof.
move=> Hm Hf st b st' /(bind_inv m f) [a [st1 [E1 E2]]] H0.
have [L1 H1] := Hm _ _ _ E1 H0; have [L2 H2] := Hf _ _ _ _ E2 H1.
by split => //; apply: st_le_trans L1 L2.
Qed.

Lemma mono_max {A} (m : M A) :
  (forall st a st', m st = (a, st') ->
     cs_fv st' = cs_fv st /\ cs_funs st' = cs_funs st /\ cs_lbl st' = cs_lbl st) ->
  mono m.
Proof.
move=> H st a st' /H [E1 [E2 E3]] H0; rw /fv_ok E1; split => //.
by split; [exists []; rw E1|split; [exists []; rw E2|lia]].
Qed.

Lemma mono_set_max_stack_size n : mono (set_max_stack_size n).
Proof.
apply: mono_max => st a st'; rw /set_max_stack_size /bind /get_max.
by case: Nat.ltb => [[_ <-]|[_ <-]].
Qed.

Lemma mono_get_fv : mono get_fv.
Proof. by apply: mono_max => st a st' [_ <-]. Qed.
Lemma mono_get_max : mono get_max.
Proof. by apply: mono_max => st a st' [_ <-]. Qed.
Lemma mono_set_max n : mono (set_max n).
Proof. by apply: mono_max => st a st' [_ <-]. Qed.

Lemma mono_new_label : mono new_label.
Proof.
move=> st a st' [_ <-] H; split => //.
by split; [exists []|split; [exists []|rw /=; lia]].
Qed.

Lemma mono_push_fun c : mono (push_fun c).
Proof.
move=> st a st' [_ <-] H; split => //.
by split; [exists []|split; [exists [c]|]].
Qed.

Lemma mono_pos_rel i r sz : mono (pos_rel i r sz).
Proof.
move=> st a st'; rw /pos_rel; case: Nat.leb.
  by move=> [_ <-] H; split => //; exact: st_le_refl.
rw /bind /get_fv /=; case: find_at => [p [_ <-]|[_ <-]] H.
  by split => //; exact: st_le_refl.
split; last by rw /fv_ok /= H.
by split; [eexists [_]|split; [exists []|]].
Qed.

Lemma mono_label_code c : mono (label_code c).
Proof.
rw /label_code; case: c => [|i c]; [|case: i => *]; try exact: mono_ret.
all: try (apply: mono_bind; [exact: mono_new_label|move=> ?; exact: mono_ret]).
Qed.

Lemma mono_make_branch_2 lbl n cont c : mono (make_branch_2 lbl n cont c).
Proof.
elim: c lbl n => [|i c IH] lbl n /=.
  by case: lbl => [?|]; [exact: mono_ret|apply: mono_bind; [exact: mono_new_label|move=> ?; exact: mono_ret]].
case: i => *; try by case: lbl => [?|]; [exact: mono_ret|apply: mono_bind; [exact: mono_new_label|move=> ?; exact: mono_ret]].
all: first [exact: mono_ret|exact: IH].
Qed.

Lemma mono_make_branch cont : mono (make_branch cont).
Proof.
rw /make_branch; case: cont => [|i c]; [|case: i => *]; try exact: mono_make_branch_2.
exact: mono_ret.
Qed.

(** [comp_args], as a top-level loop. *)
Fixpoint args_loop (comp : lambda -> nat -> bytecodes -> M bytecodes) (base i : nat)
    (args : list lambda) (c : bytecodes) : M bytecodes :=
  match args with
  | [] => ret c
  | a :: args =>
      bind (comp a (base - i) (if i =? 0 then c else Kpush :: c))
        (fun c => args_loop comp base (S i) args c)
  end.

Lemma comp_args_loop comp args sz cont st :
  comp_args comp args sz cont st = args_loop comp (sz + (#|args| - 1)) 0 args cont st.
Proof.
rw /comp_args; cbv zeta; set base := sz + (#|args| - 1); clearbody base.
move: {2 3}0 => i; elim: args i cont st => [|a args IH] i cont st //=.
by rw /bind; case: (comp a (base - i) (if i =? 0 then cont else Kpush :: cont) st) => c' st1; apply: IH.
Qed.

(** ** The match case of [compile_lam], with its loops as top-level functions *)

Local Notation "x <- m ;; k" := (bind m (fun x => k))
  (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (bind m (fun x => let p := x in k))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k))
  (at level 61, right associativity).

Definition alloc_labels : nat -> M (list label) :=
  fix alloc n := match n with
                 | 0 => ret []
                 | S n => l <- new_label ;; ls <- alloc n ;; ret (l :: ls)
                 end.

Definition const_loop (env : glob_env) (cenv : comp_env) (sz_b : nat) (branch : instruction)
    (c : bytecodes) : list lambda -> M (list label * bytecodes) :=
  fix loop (bs : list lambda) : M (list label * bytecodes) :=
           match bs with
           | [] => ret ([], c)
           | b :: bs =>
               '(lbls, c) <- loop bs ;;
               aux <- compile_lam env cenv b sz_b (branch :: c) ;;
               '(lbl_b, code_b) <- label_code aux ;;
               ret (lbl_b :: lbls, code_b)
           end.

Definition block_loop (env : glob_env) (cenv : comp_env) (sz_b : nat) (branch : instruction)
    (lbl_eblocks lbl_blocks : list label) (c : bytecodes)
    : nat -> list (list aname * lambda) -> M (list label * bytecodes) :=
  fix loop (i : nat) (bs : list (list aname * lambda))
             : M (list label * bytecodes) :=
           match bs with
           | [] => ret (lbl_blocks, c)
           | (ids, body) :: bs =>
               '(lbl_blocks, c) <- loop (S i) bs ;;
               let tag := S i in
               let ar := #|ids| in
               code_b <- compile_lam env (push_param ar sz_b cenv) body (sz_b + ar)
                           (add_pop ar (branch :: c)) ;;
               code_b <-
                 (if tag <? last_non_constant_constructor_tag then
                    set_max_stack_size (sz_b + ar) ;;; ret (Kpushfields ar :: code_b)
                  else
                    set_max_stack_size (sz_b + ar + 1) ;;;
                    ret (Kacc 0 :: Kpop 1 :: Kpushfields (ar + 1) :: Kpop 1 :: code_b)) ;;
               '(lbl_b, code_b) <-
                 (if tag <? last_non_constant_constructor_tag then label_code code_b
                  else
                    let lbl := nth (tag - last_non_constant_constructor_tag) lbl_eblocks 0 in
                    ret (lbl, Klabel lbl :: code_b)) ;;
               let lbl_blocks :=
                 if tag <? last_non_constant_constructor_tag then set_nth lbl_blocks tag lbl_b
                 else lbl_blocks in
               ret (lbl_blocks, code_b)
           end.

Lemma compile_lam_case env cenv ci a branches sz cont :
  compile_lam env cenv (Lcase ci a branches) sz cont =
  (set_max_stack_size sz ;;;
      let rtbl := ge_rtbl env (ci_ind ci) in
      let nconst := #|constant_branches branches| in
      let nallblock := S #|nonconstant_branches branches| in (* +1 : accumulate *)
      let nblock := Nat.min nallblock (S last_non_constant_constructor_tag) in
      let neblock := nallblock - last_non_constant_constructor_tag in
      '(branch1, cont) <- make_branch cont ;;
      (* Compilation of the return type (see the header: empty here) *)
      max0 <- get_max ;; set_max 0 ;;; set_max_stack_size sz ;;;
      max_ret <- get_max ;; set_max max0 ;;;
      let fcode := ensure_stack_capacity max_ret [Kpop sz; Kstop] in
      '(lbl_typ, fcode) <- label_code fcode ;;
      push_fun fcode ;;;
      (* Compilation of the branches *)
      lbl_sw <- new_label ;;
      let '(sz_b, branch, is_tc) :=
        match branch1 with
        | Return k => (sz, Kreturn k, true)
        | Branch _ => (sz + 3, Kjump, false)
        end in
      let c := discard_dead_code cont in
      (* labels of the nested switch, allocated in advance (see header) *)
      lbl_eblocks <- alloc_labels neblock ;;
      let lbl_blocks := repeat 0 nblock in
      (* Perform the extra match if needed (too many block constructors) *)
      '(lbl_blocks, c) <-
        (if neblock =? 0 then ret (lbl_blocks, c)
         else
           '(lbl_b, code_b) <- label_code (Kpush :: Kfield 0 :: Kswitch lbl_eblocks [] :: c) ;;
           ret (set_nth lbl_blocks last_non_constant_constructor_tag lbl_b, code_b)) ;;
      (* Compilation of constant branches, from the last one (the loop
         runs on the tail of the list first) *)
      '(lbl_consts, c) <-
        (const_loop env cenv sz_b branch c) (constant_branches branches) ;;
      (* Compilation of the branches with arguments, from the last one *)
      '(lbl_blocks, c) <-
        (block_loop env cenv sz_b branch lbl_eblocks lbl_blocks c) 0 (nonconstant_branches branches) ;;
      m <- get_max ;;
      let annot := mk_annot_switch rtbl is_tc (m - sz) in
      (* Compiling branch for accumulators *)
      set_max_stack_size (sz + 3) ;;;
      '(lbl_accu, code_accu) <-
        label_code (Kmakeswitchblock lbl_typ lbl_sw annot sz :: branch :: c) ;;
      let lbl_blocks := set_nth lbl_blocks 0 lbl_accu in
      let c := Klabel lbl_sw :: Kswitch lbl_consts lbl_blocks :: code_accu in
      let code_sw :=
        match branch1 with
        | Branch lbl => Kpush_retaddr lbl :: c
        | Return _ => c
        end in
      compile_lam env cenv a sz code_sw).
Proof. reflexivity. Qed.

(** ** Monotonicity of the compiler state *)

Arguments mono {A} m : simpl never.

Section Mono.
Variable env : glob_env.

Ltac mono_tac :=
  repeat first
    [ progress cbv beta iota zeta
    | apply: mono_bind; [|move=> ?]
    | match goal with |- mono (match ?x with _ => _ end) => destruct x end
    | exact: mono_ret | exact: mono_set_max_stack_size | exact: mono_get_max
    | exact: mono_get_fv | exact: mono_set_max | exact: mono_new_label
    | exact: mono_push_fun | exact: mono_label_code | exact: mono_make_branch
    | exact: mono_pos_rel ].

Lemma mono_args_loop comp base i args c :
  (forall a d c, In a args -> mono (comp a d c)) -> mono (args_loop comp base i args c).
Proof.
elim: args i c => [|a args IH] i c H /=; first exact: mono_ret.
apply: mono_bind => [|c']; first by apply: H; left.
by apply: IH => a' d c'' Ha; apply: H; right.
Qed.

Lemma mono_compile_fv cenv l sz cont : mono (compile_fv cenv l sz cont).
Proof.
elim: l sz cont => [|[i] [|fv l] IH] sz cont /=; first exact: mono_ret.
- by rw /compile_fv_elem; mono_tac.
- by apply: mono_bind => [|c]; [exact: IH|rw /compile_fv_elem; mono_tac].
Qed.

Lemma mono_in_new_function {A} (m : M A) : mono m -> mono (in_new_function m).
Proof.
move=> Hm st x st'; rw /in_new_function /bind /get_fv /get_max /set_fv /set_max /=.
case Em: (m _) => [a st2] [_ <-] H.
have [[[n E1] [[fs E2] E3]] _] := Hm _ _ _ Em erefl.
split => //; split; first by exists [].
by split; [exists fs; rw /= E2|move: E3 => /=; lia].
Qed.

Lemma mono_alloc_labels n : mono (alloc_labels n).
Proof. by elim: n => [|n IH] /=; mono_tac. Qed.

Lemma mono_code_makeblock a b t c : mono (code_makeblock a b t c).
Proof. by rw /code_makeblock; case: Nat.ltb; mono_tac. Qed.

Lemma mono_const_loop cenv sz_b branch c bs :
  (forall b, In b bs -> forall cenv sz cont, mono (compile_lam env cenv b sz cont)) ->
  mono (const_loop env cenv sz_b branch c bs).
Proof.
elim: bs => [|b bs IH] H /=; first exact: mono_ret.
apply: mono_bind => [|[lbls c']]; first by apply: IH => b' Hb'; apply: H; right.
apply: mono_bind => [|aux]; first by apply: H; left.
by mono_tac.
Qed.

Lemma mono_block_loop cenv sz_b branch le lb c i bs :
  (forall ids b, In (ids, b) bs -> forall cenv sz cont, mono (compile_lam env cenv b sz cont)) ->
  mono (block_loop env cenv sz_b branch le lb c i bs).
Proof.
elim: bs i => [|[ids b] bs IH] i H /=; first exact: mono_ret.
apply: mono_bind => [|[lbls c']].
  by apply: IH => ids' b' Hb'; exact: (H ids' b' (or_intror Hb')).
apply: mono_bind => [|code_b]; first exact: (H ids b (or_introl erefl)).
by mono_tac.
Qed.

Lemma compile_lam_mono r t sz cont : mono (compile_lam env r t sz cont).
Proof.
elim/lambda_ind': t r sz cont.
- by move=> n r sz cont /=; mono_tac.
- move=> ids b IH r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|lbl]; first exact: mono_new_label.
  apply: mono_bind => [|[[cf fv] mx]]; first by apply: mono_in_new_function; exact: IH.
  by apply: mono_bind => [|_]; [exact: mono_push_fun|exact: mono_compile_fv].
- move=> f args IHf IHargs r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  rw /comp_app; case: Nat.eqb; first exact: IHf.
  case: is_tailcall => [k|].
    apply: mono_bind => [|c]; first exact: IHf.
    by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' Ha;
       move: IHargs => /Forall_forall /(_ a Ha).
  case: Nat.leb.
    apply: mono_bind => [|c]; first exact: IHf.
    by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' Ha;
       move: IHargs => /Forall_forall /(_ a Ha).
  apply: mono_bind => [|[lbl cont1]]; first exact: mono_label_code.
  apply: mono_bind => [|c]; first exact: IHf.
  apply: mono_bind => [|c']; last exact: mono_ret.
  by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c'' Ha;
     move: IHargs => /Forall_forall /(_ a Ha).
- by move=> tag r sz cont /=; rw /compile_structured_constant; mono_tac.
- move=> tag args IHargs r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|c]; first exact: mono_code_makeblock.
  case: Nat.eqb; first exact: mono_ret.
  by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' Ha;
     move: IHargs => /Forall_forall /(_ a Ha).
- move=> ci sc brs IHsc IHc IHb r sz cont.
  rw compile_lam_case.
  have Hc : forall b, In b (constant_branches brs) ->
              forall cenv sz cont, mono (compile_lam env cenv b sz cont).
    by move=> b Hb; move: IHc => /Forall_forall /(_ b Hb).
  have Hb : forall ids b, In (ids, b) (nonconstant_branches brs) ->
              forall cenv sz cont, mono (compile_lam env cenv b sz cont).
    by move=> ids b Hb; move: IHb => /Forall_forall /(_ (ids, b) Hb).
  repeat first
    [ progress cbv beta iota zeta
    | apply: mono_bind; [|move=> ?]
    | match goal with |- mono (match ?x with _ => _ end) => destruct x end
    | exact: mono_ret | exact: mono_set_max_stack_size | exact: mono_get_max
    | exact: mono_get_fv | exact: mono_set_max | exact: mono_new_label
    | exact: mono_push_fun | exact: mono_label_code | exact: mono_make_branch
    | exact: mono_alloc_labels | exact: IHsc
    | exact: mono_const_loop | exact: mono_block_loop ].
Qed.

End Mono.
