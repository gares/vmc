(** * Static properties of the compiler (M1 slice)

    Facts about [compile_lam] (Bytegen.v) used by the simulation proof
    (Sim.v): side conditions on terms ([wf_lam]), monotonicity of the
    compiler state ([mono]: the free-variable table and the function codes
    only grow), the code produced ends with the continuation ([sfx]), the
    shape of the code of a match ([const_loop], [block_loop]), the scope of
    the free variables and the first instruction of compiled code. *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.
Set Warnings "-spurious-ssr-injection".

(** ** Side conditions on terms *)

(** A pre-built constant: immediate constant tags, block tags in
    [1, 245) (no nested blocks), non-empty blocks. *)
Fixpoint wf_sconst (c : sconst) : bool :=
  match c with
  | SCint tag => is_immed tag
  | SCblock tag args =>
      (1 <=? tag) && (tag <? last_non_constant_constructor_tag) &&
      (0 <? #|args|) && forallb wf_sconst args
  end.

Definition is_lrel (t : lambda) : bool := if t is Lrel _ then true else false.

(** The side conditions of the simulation (Sim.v). For a local definition
    [Llet na d b], the definition [d] must not be a variable: the code of a
    variable is ACC (or ENVACC), which the emitter fuses with the PUSH of
    the let and the first ACC of the body into PUSHACC or PUSHACCMANY
    windows that read stack slots the window itself has not written yet.
    For instance [Llet x (Lint 0) (Llet x (Lrel 0) (Llet x (Lrel 0)
    (Lrel 0)))] emits CONST0; PUSHACCMANY 0 3, on which the machine is
    stuck (and the C code reads uninitialised slots). This is a hypothesis
    of the simulation, not an invariant of the optimiser (Optimize.v can
    turn a definition into a variable). *)
Fixpoint wf_lam (n : nat) (t : lambda) : bool :=
  match t with
  | Lrel i => i <? n
  | Llam ids b => (0 <? #|ids|) && wf_lam (#|ids| + n) b
  | Lapp f args => (0 <? #|args|) && wf_lam n f && forallb (wf_lam n) args
  | Lint tag => is_immed tag
  | Lmakeblock tag args =>
      (1 <=? tag) && (tag <? last_non_constant_constructor_tag) &&
      (0 <? #|args|) && forallb (wf_lam n) args
  | Lcase ci pt sc brs =>
      wf_lam n sc &&
      (Z.of_nat #|constant_branches brs| <? 2 ^ 24)%Z &&
      (#|nonconstant_branches brs| <? last_non_constant_constructor_tag) &&
      forallb (wf_lam n) (constant_branches brs) &&
      forallb (fun '(ids, b) => wf_lam (#|ids| + n) b) (nonconstant_branches brs) &&
      wf_lam n pt
  | Lsort _ | Lind _ => true
  | Lprod d c => wf_lam n d && wf_lam n c
  | Llet _ d b => ~~ is_lrel d && wf_lam n d && wf_lam (S n) b
  | Lval c => wf_sconst c
  end.

(** ** Induction on terms *)

Lemma lambda_ind' (P : lambda -> Prop) :
  (forall n, P (Lrel n)) ->
  (forall ids b, P b -> P (Llam ids b)) ->
  (forall f args, P f -> Forall P args -> P (Lapp f args)) ->
  (forall tag, P (Lint tag)) ->
  (forall tag args, Forall P args -> P (Lmakeblock tag args)) ->
  (forall ci pt sc brs, P pt -> P sc -> Forall P (constant_branches brs) ->
     Forall (fun p => P p.2) (nonconstant_branches brs) -> P (Lcase ci pt sc brs)) ->
  (forall s, P (Lsort s)) ->
  (forall ind, P (Lind ind)) ->
  (forall d c, P d -> P c -> P (Lprod d c)) ->
  (forall na d b, P d -> P b -> P (Llet na d b)) ->
  (forall c, P (Lval c)) ->
  forall t, P t.
Proof.
move=> Hrel Hlam Happ Hint Hmb Hcase Hsort Hind Hprod Hlet Hval.
fix IH 1 => -[n|ids b|f args|tag|tag args|ci pt sc [cs bs]|s|ind|d c|na d b|c].
- exact: Hrel.
- exact: Hlam (IH b).
- apply: Happ (IH f) _.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- exact: Hint.
- apply: Hmb.
  exact: ((fix F l : Forall P l :=
             match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) args).
- apply: Hcase (IH pt) (IH sc) _ _.
  + exact: ((fix F l : Forall P l :=
               match l with [] => Forall_nil _ | a :: l => Forall_cons _ (IH a) (F l) end) cs).
  + exact: ((fix F (l : list (list aname * lambda)) : Forall (fun p => P p.2) l :=
               match l with
               | [] => Forall_nil _
               | a :: l => Forall_cons _ (IH a.2) (F l)
               end) bs).
- exact: Hsort.
- exact: Hind.
- exact: Hprod (IH d) (IH c).
- exact: Hlet (IH d) (IH b).
- exact: Hval.
Qed.

(** Induction on structured constants, with a hypothesis on every field. *)
Lemma sconst_ind' (P : sconst -> Prop) :
  (forall t, P (SCint t)) ->
  (forall t args, Forall P args -> P (SCblock t args)) ->
  forall c, P c.
Proof.
move=> Hint Hblock; fix IH 1 => -[t|t args]; first exact: Hint.
apply: Hblock; elim: args => [|a args IHa]; constructor; [exact: IH|exact: IHa].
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

Arguments bind {A B} m f : simpl never.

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

Lemma compile_lam_case env cenv ci t a branches sz cont :
  compile_lam env cenv (Lcase ci t a branches) sz cont =
  (set_max_stack_size sz ;;;
      let rtbl := ge_rtbl env (ci_ind ci) in
      let nconst := #|constant_branches branches| in
      let nallblock := S #|nonconstant_branches branches| in (* +1 : accumulate *)
      let nblock := Nat.min nallblock (S last_non_constant_constructor_tag) in
      let neblock := nallblock - last_non_constant_constructor_tag in
      '(branch1, cont) <- make_branch cont ;;
      (* Compilation of the return type *)
      max0 <- get_max ;; set_max 0 ;;;
      fcode <- compile_lam env cenv t sz [Kpop sz; Kstop] ;;
      max_ret <- get_max ;; set_max max0 ;;;
      let fcode := ensure_stack_capacity max_ret fcode in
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
- move=> ci pt sc brs IHpt IHsc IHc IHb r sz cont.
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
    | exact: mono_alloc_labels | exact: IHsc | exact: IHpt
    | exact: mono_const_loop | exact: mono_block_loop ].
- by move=> s r sz cont /=; rw /compile_structured_constant; mono_tac.
- by move=> ind r sz cont /=; rw /compile_structured_constant; mono_tac.
- move=> d c IHd IHc r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|c1]; first exact: IHd.
  exact: IHc.
- move=> na d b IHd IHb r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|cb]; first exact: IHb.
  exact: IHd.
- by move=> c r sz cont /=; rw /compile_structured_constant; mono_tac.
Qed.

End Mono.

(** ** The code a compilation produces ends with its continuation

    [compile_lam] prepends code to its continuation [cont], except that a
    tail call or a match in tail position drops the part of [cont] that is
    dead code ([discard_dead_code]). *)

Abbreviation dd := discard_dead_code.

Definition sfx (cont code : bytecodes) : Prop := exists X, code = X ++ dd cont.

Lemma dd_suffix l : exists Y, l = Y ++ dd l.
Proof.
elim: l => [|i l [Y E]]; first by exists [].
have [->|->] : dd (i :: l) = i :: l \/ dd (i :: l) = dd l by case: i => *; first [by left | by right].
  by exists [].
by exists (i :: Y); rw /= -E.
Qed.

Lemma dd_app X Y : exists Z, dd (X ++ dd Y) = Z ++ dd Y.
Proof.
have Hid : forall l, dd (dd l) = dd l.
  by elim=> [|i l IH] //; case: i => *.
elim: X => [|i X [Z E]]; first by exists []; rw /= Hid.
rw -app_comm_cons.
have [->|->] : dd (i :: X ++ dd Y) = i :: X ++ dd Y \/ dd (i :: X ++ dd Y) = dd (X ++ dd Y)
  by case: i => *; first [by left | by right].
  by exists (i :: X).
by exists Z.
Qed.

Lemma sfx_comp cont c' code : sfx c' code -> sfx cont c' -> sfx cont code.
Proof.
move=> [X ->] [Y ->]; have [Z ->] := dd_app Y cont.
by exists (X ++ Z); rw app_assoc.
Qed.

Lemma sfx_app X cont : sfx cont (X ++ cont).
Proof. by have [Y E] := dd_suffix cont; exists (X ++ Y); rw -app_assoc -E. Qed.

Lemma sfx_cons i cont : sfx cont (i :: cont).
Proof. exact: (sfx_app [i]). Qed.

Lemma sfx_refl cont : sfx cont cont.
Proof. exact: (sfx_app []). Qed.

Lemma sfx_dd cont : sfx cont (dd cont).
Proof. by exists []. Qed.

Lemma add_pop_sfx n c : sfx c (add_pop n c).
Proof.
elim: c n => [|i c IH] n /=; first by case: (n =? 0); [exact: sfx_refl|exact: sfx_cons].
case: i => *; try by case: (n =? 0); [exact: sfx_refl|exact: sfx_cons].
exact: IH.
Qed.

Section Sfx.
Variable env : glob_env.

Lemma compile_fv_sfx cenv l sz cont st code st' :
  compile_fv cenv l sz cont st = (code, st') -> exists Y, code = Y ++ cont.
Proof.
elim: l sz cont st code st' => [|[i] [|fv l] IH] sz cont st code st' /=.
- by case=> <- _; exists [].
- move=> H; apply bind_inv in H as [? [st1 [_ H]]].
  by apply bind_inv in H as [k [st2 [_ [= <- _]]]]; exists [k].
- move=> H; apply bind_inv in H as [c [st1 [E H]]]; have [Y Ec] := IH _ _ _ _ _ E; subst c.
  by apply bind_inv in H as [k [st2 [_ [= <- _]]]]; exists (k :: Kpush :: Y).
Qed.

Lemma args_loop_sfx comp base i args c st code st' :
  (forall a d c st code st', In a args -> comp a d c st = (code, st') -> sfx c code) ->
  args_loop comp base i args c st = (code, st') -> sfx c code.
Proof.
elim: args i c st => [|a args IH] i c st H /=; first by case=> <- _; exact: sfx_refl.
move=> E; apply bind_inv in E as [c' [st1 [E1 E2]]].
have H1 : sfx c c'.
  apply: sfx_comp (H _ _ _ _ _ _ (or_introl erefl) E1) _.
  by case: (i =? 0); [exact: sfx_refl|exact: sfx_cons].
apply: sfx_comp H1; apply: IH E2 => a' d c'' st'' code'' st''' Ha; apply: H; by right.
Qed.

Lemma label_code_sfx c st l code st' :
  label_code c st = ((l, code), st') ->
  (code = Klabel l :: c \/ (code = c /\ exists c', c = Klabel l :: c')).
Proof.
rw /label_code => H; destruct c as [|i c]; [|destruct i];
  try (apply bind_inv in H as [l' [st1 [_ [= <- <- _]]]]; by left).
by injection H as <- <- _; right; split => //; exists c.
Qed.

Lemma label_code_sfx' c st l code st' :
  label_code c st = ((l, code), st') -> sfx c code.
Proof. by move=> /label_code_sfx [->|[-> _]]; [exact: sfx_cons|exact: sfx_refl]. Qed.

Lemma make_branch_2_spec lbl n cont c st br cont1 st' :
  make_branch_2 lbl n cont c st = ((br, cont1), st') ->
  (exists k, br = Return k /\ cont1 = cont) \/
  (exists l, br = Branch l /\
     ((lbl = Some l /\ cont1 = cont) \/ (lbl = None /\ cont1 = Klabel l :: cont))).
Proof.
elim: c lbl n => [|i c IH] [l|] n H.
- by move: H => [= <- <- _]; right; exists l; split => //; left.
- by apply bind_inv in H as [l [st1 [_ [= <- <- _]]]]; right; exists l; split => //; right.
- destruct i; simpl in H;
    try (by move: H => [= <- <- _]; right; exists l; split => //; left);
    first [by apply: (IH _ _ H) | by move: H => [= <- <- _]; left; eexists].
- destruct i; simpl in H;
    try (by apply bind_inv in H as [lb [st1 [_ [= <- <- _]]]]; right; exists lb; split => //; right);
    first [by apply: (IH _ _ H) | by move: H => [= <- <- _]; left; eexists].
Qed.

(** The labels and pops before a [Kreturn], with the total slot size. *)
Fixpoint ret_drop (c : bytecodes) : option nat :=
  match c with
  | Kreturn n :: _ => Some n
  | Kjump :: _ => Some 0
  | Klabel _ :: c => ret_drop c
  | Kpop m :: c => option_map (Nat.add m) (ret_drop c)
  | _ => None
  end.

Lemma make_branch_2_ret lbl n cont c st k cont1 st' :
  make_branch_2 lbl n cont c st = ((Return k, cont1), st') ->
  exists k', ret_drop c = Some k' /\ k = n + k'.
Proof.
elim: c lbl n => [|i c IH] [l|] n H.
- by move: H => [=].
- by apply bind_inv in H as [l [st1 [_ [=]]]].
- destruct i; simpl in H; try (by move: H => [=]).
  + by have [k' [E ->]] := IH _ _ H; exists k'; rw /= E.
  + have [k' [E ->]] := IH _ _ H; exists (n0 + k'); rw /= E; split => //=; lia.
  + by move: H => [= <- _ _]; exists n0.
- destruct i; simpl in H; try (by apply bind_inv in H as [lb [st1 [_ [=]]]]).
  + by have [k' [E ->]] := IH _ _ H; exists k'; rw /= E.
  + have [k' [E ->]] := IH _ _ H; exists (n0 + k'); rw /= E; split => //=; lia.
  + by move: H => [= <- _ _]; exists n0.
Qed.

Lemma make_branch_spec cont st br cont1 st' :
  make_branch cont st = ((br, cont1), st') ->
  (exists k, br = Return k /\ cont1 = cont /\ ret_drop cont = Some k) \/
  (exists l c', br = Branch l /\ cont1 = Klabel l :: c' /\ (cont1 = cont \/ c' = cont)).
Proof.
rw /make_branch => H.
have Hgen : forall lbl, (forall l, lbl = Some l -> exists c', cont = Klabel l :: c') ->
    make_branch_2 lbl 0 cont cont st = (br, cont1, st') ->
    (exists k, br = Return k /\ cont1 = cont /\ ret_drop cont = Some k) \/
    (exists l c', br = Branch l /\ cont1 = Klabel l :: c' /\ (cont1 = cont \/ c' = cont)).
  move=> lbl Hl E.
  case: (make_branch_2_spec _ _ _ _ _ _ _ _ E) => [[k [Ek Ec]]|[l [El [[Hl' Ec]|[_ Ec]]]]];
  [ left; exists k; split => //; split => //;
    by subst br; have [k' [-> ->]] := make_branch_2_ret _ _ _ _ _ _ _ _ E
  | have [c' Ec'] := Hl _ Hl'; right; exists l, c'; split => //; split; [by rw Ec|by left]
  | by right; exists l, cont; split => //; split => //; right ].
case: cont H Hgen => [|i c] H Hgen.
  by apply: (Hgen None) H.
destruct i; try (by apply: (Hgen None) => //).
by apply: (Hgen (Some l)) H => l0 [<-]; exists c.
Qed.

End Sfx.

(** ** Statements used by the simulation proof *)

Section Static.
Variable env : glob_env.

(** Inversion of the binds of a computation. *)
Local Ltac binv H :=
  let x := fresh "x" in let s := fresh "s" in let E := fresh "E" in
  apply bind_inv in H as [x [s [E H]]];
  repeat match goal with p : (_ * _)%type |- _ => destruct p as [? ?] end;
  cbv beta iota zeta in H.

Lemma sfx_cons_dd i cont : sfx cont (i :: dd cont).
Proof. by exists [i]. Qed.

Lemma code_makeblock_sfx a b t c st code st' :
  code_makeblock a b t c st = (code, st') -> sfx c code.
Proof.
rw /code_makeblock; case: Nat.ltb => H; first by move: H => [= <- _]; exact: sfx_cons.
by binv H; move: H => [= <- _]; exact: (sfx_app [_; _; _]).
Qed.

Lemma const_loop_sfx r sz_b branch c bs st lbls c2 st' :
  (forall b, In b bs -> forall r sz cont st code st',
     compile_lam env r b sz cont st = (code, st') -> sfx cont code) ->
  const_loop env r sz_b branch c bs st = ((lbls, c2), st') -> sfx c c2.
Proof.
elim: bs st lbls c2 st' => [|b bs IH] st lbls c2 st' H /=.
  by case=> _ <- _; exact: sfx_refl.
move=> E; apply bind_inv in E as [[lbls1 c1] [st1 [E1 E]]].
apply bind_inv in E as [aux [st2 [E2 E]]].
apply bind_inv in E as [[lb cb] [st3 [E3 [= _ <- _]]]].
apply: sfx_comp (label_code_sfx' _ _ _ _ _ E3) _.
apply: sfx_comp (H _ (or_introl erefl) _ _ _ _ _ _ E2) _.
apply: sfx_comp (sfx_cons _ _) _.
by apply: IH E1 => b' Hb'; apply: H; right.
Qed.

Lemma block_loop_sfx r sz_b branch le lb c i bs st lb' c3 st' :
  (forall ids b, In (ids, b) bs -> forall r sz cont st code st',
     compile_lam env r b sz cont st = (code, st') -> sfx cont code) ->
  block_loop env r sz_b branch le lb c i bs st = ((lb', c3), st') -> sfx c c3.
Proof.
elim: bs i st lb' c3 st' => [|[ids b] bs IH] i st lb' c3 st' H.
  by rw /=; case=> _ <- _; exact: sfx_refl.
move=> E; apply bind_inv in E as [[lb1 c1] [st1 [E1 E]]].
apply bind_inv in E as [cb [st2 [E2 E]]].
apply bind_inv in E as [cb' [st3 [E3 E]]].
apply bind_inv in E as [[l cb''] [st4 [E4 [= _ <- _]]]].
have H1 : sfx c c1 by apply: IH E1 => ids' b' Hb'; exact: (H ids' b' (or_intror Hb')).
have H2 : sfx c cb.
  apply: sfx_comp (H _ _ (or_introl erefl) _ _ _ _ _ _ E2) _.
  by apply: sfx_comp H1; apply: sfx_comp (add_pop_sfx _ _) (sfx_cons _ _).
apply: sfx_comp H2.
case: (S i <? last_non_constant_constructor_tag) E3 E4 => E3 E4;
  apply bind_inv in E3 as [? [? [_ [= <- _]]]].
- apply: sfx_comp (label_code_sfx' _ _ _ _ _ E4) (sfx_cons _ _).
- by move: E4 => [= _ <- _]; exact: (sfx_app [_; _; _; _; _]).
Qed.

(** The code ends with the continuation (up to dead code). *)
Lemma compile_lam_sfx r t sz cont st code st' :
  compile_lam env r t sz cont st = (code, st') -> sfx cont code.
Proof.
elim/lambda_ind': t r sz cont st code st'.
- move=> n r sz cont st code st' /= H; binv H; binv H.
  by move: H => [= <- _]; exact: sfx_cons.
- move=> ids b _ r sz cont st code st' /= H; do 4 binv H.
  have [Y ->] := compile_fv_sfx _ _ _ _ _ _ _ H.
  exact: sfx_comp (sfx_app Y _) (sfx_cons _ _).
- move=> f args IHf /Forall_forall IHargs r sz cont st code st' /= H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> sfx c code.
    by move=> a d c0 t0 cd t1 Ha; exact: IHargs a Ha r d c0 t0 cd t1.
  move: H; rw /comp_app; case: (#|args| =? 0) => H; first exact: IHf H.
  case: (is_tailcall cont) H => [k|] H.
    binv H; rw comp_args_loop in H.
    apply: sfx_comp (args_loop_sfx _ _ _ _ _ _ _ _ Ha H) _.
    apply: sfx_comp (sfx_cons _ _) _.
    exact: sfx_comp (IHf _ _ _ _ _ _ E0) (sfx_cons_dd _ _).
  case: (#|args| <=? 4) H => H.
    binv H; rw comp_args_loop in H.
    apply: sfx_comp (args_loop_sfx _ _ _ _ _ _ _ _ Ha H) _.
    apply: sfx_comp (sfx_cons _ _) _.
    exact: sfx_comp (IHf _ _ _ _ _ _ E0) (sfx_cons _ _).
  binv H; binv H; binv H; move: H => [= <- _]; rw comp_args_loop in E2.
  apply: sfx_comp (sfx_cons _ _) _.
  apply: sfx_comp (args_loop_sfx _ _ _ _ _ _ _ _ Ha E2) _.
  apply: sfx_comp (sfx_cons _ _) _.
  apply: sfx_comp (IHf _ _ _ _ _ _ E1) _.
  exact: sfx_comp (sfx_cons _ _) (label_code_sfx' _ _ _ _ _ E0).
- move=> tag r sz cont st code st' /= H; rw /compile_structured_constant in H.
  by binv H; binv H; move: H => [= <- _]; exact: sfx_cons.
- move=> tag args /Forall_forall IHargs r sz cont st code st' /= H; binv H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> sfx c code.
    by move=> a d c0 t0 cd t1 Ha; exact: IHargs a Ha r d c0 t0 cd t1.
  apply: sfx_comp (code_makeblock_sfx _ _ _ _ _ _ _ E0).
  case: (#|args| =? 0) H => H; first by move: H => [= <- _]; exact: sfx_refl.
  rw comp_args_loop in H; exact: args_loop_sfx _ _ _ _ _ _ _ _ Ha H.
- move=> ci pt sc brs _ IHsc /Forall_forall IHc /Forall_forall IHb r sz cont st code st'.
  rw compile_lam_case => H.
  do 2 binv H.
  have Hc0 : sfx cont (dd l).
    apply: sfx_comp (sfx_dd l) _.
    case: (make_branch_spec _ _ _ _ _ E0) => [[k [_ [-> _]]]|[lb [c' [_ [-> [<-|->]]]]]];
      [exact: sfx_refl|exact: sfx_refl|exact: sfx_cons].
  have Hc : forall b, In b (constant_branches brs) -> forall r sz cont st code st',
      compile_lam env r b sz cont st = (code, st') -> sfx cont code by [].
  have Hb : forall ids b, In (ids, b) (nonconstant_branches brs) -> forall r sz cont st code st',
      compile_lam env r b sz cont st = (code, st') -> sfx cont code.
    by move=> ids b0 Hb; exact: IHb _ Hb.
  do 8 binv H; destruct b as [kr|lr]; cbv beta iota in H; do 7 binv H.
  all: apply: sfx_comp (IHsc _ _ _ _ _ _ H) _.
  1: apply: sfx_comp (sfx_app [_; _] _) _.
  2: apply: sfx_comp (sfx_app [_; _; _] _) _.
  all: apply: sfx_comp (label_code_sfx' _ _ _ _ _ E15) _.
  all: apply: sfx_comp (sfx_app [_; _] _) _.
  all: apply: sfx_comp (block_loop_sfx _ _ _ _ _ _ _ _ _ _ _ _ Hb E12) _.
  all: apply: sfx_comp (const_loop_sfx _ _ _ _ _ _ _ _ _ Hc E11) _.
  all: apply: sfx_comp _ Hc0.
  all: case: (_ =? 0) E10 => E10; first by move: E10 => [= _ <- _]; exact: sfx_refl.
  all: binv E10; move: E10 => [= _ <- _].
  all: exact: sfx_comp (label_code_sfx' _ _ _ _ _ E16) (sfx_app [_; _; _] _).
- move=> s r sz cont st code st' /= H; rw /compile_structured_constant in H.
  by binv H; binv H; move: H => [= <- _]; exact: sfx_cons.
- move=> ind r sz cont st code st' /= H; rw /compile_structured_constant in H.
  by binv H; binv H; move: H => [= <- _]; exact: sfx_cons.
- move=> d c IHd IHc r sz cont st code st' /= H; binv H; binv H.
  apply: sfx_comp (IHc _ _ _ _ _ _ H) _.
  apply: sfx_comp (sfx_cons _ _) _.
  exact: sfx_comp (IHd _ _ _ _ _ _ E0) (sfx_cons _ _).
- move=> na d b IHd IHb r sz cont st code st' /= H; binv H; binv H.
  apply: sfx_comp (IHd _ _ _ _ _ _ H) _.
  apply: sfx_comp (sfx_cons _ _) _.
  exact: sfx_comp (IHb _ _ _ _ _ _ E0) (add_pop_sfx _ _).
- move=> c r sz cont st code st' /= H; rw /compile_structured_constant in H.
  by binv H; binv H; move: H => [= <- _]; exact: sfx_cons.
Qed.

(** Free variables of a function body are in its scope. *)
Definition fv_in (B : nat) (d : fv_elem) : Prop := let '(FVrel j) := d in 1 <= j <= B.

(** Computations that keep, or preserve a property of, the free variables. *)
Definition keep_fv {A} (m : M A) : Prop :=
  forall st a st', m st = (a, st') -> cs_fv st' = cs_fv st.

Definition pres (Q : vm_env -> Prop) {A} (m : M A) : Prop :=
  forall st a st', m st = (a, st') -> Q (cs_fv st) -> Q (cs_fv st').

Arguments keep_fv {A} m : simpl never.
Arguments pres Q {A} m : simpl never.

Lemma keep_bind {A B} (m : M A) (f : A -> M B) :
  keep_fv m -> (forall a, keep_fv (f a)) -> keep_fv (bind m f).
Proof.
move=> Hm Hf st b st' /(bind_inv m f) [a [st1 [E1 E2]]].
by rw (Hf _ _ _ _ E2) (Hm _ _ _ E1).
Qed.

Lemma keep_ret {A} (a : A) : keep_fv (ret a).
Proof. by move=> st a' st' [_ <-]. Qed.

Lemma keep_set_max_stack_size n : keep_fv (set_max_stack_size n).
Proof.
move=> st a st'; rw /set_max_stack_size /bind /get_max.
by case: Nat.ltb => [[_ <-]|[_ <-]].
Qed.

Lemma keep_get_max : keep_fv get_max.
Proof. by move=> st a st' [_ <-]. Qed.
Lemma keep_set_max n : keep_fv (set_max n).
Proof. by move=> st a st' [_ <-]. Qed.
Lemma keep_new_label : keep_fv new_label.
Proof. by move=> st a st' [_ <-]. Qed.
Lemma keep_push_fun c : keep_fv (push_fun c).
Proof. by move=> st a st' [_ <-]. Qed.

Lemma keep_label_code c : keep_fv (label_code c).
Proof.
rw /label_code; case: c => [|i c]; [|case: i => *]; try exact: keep_ret.
all: try (apply: keep_bind; [exact: keep_new_label|move=> ?; exact: keep_ret]).
Qed.

Lemma keep_make_branch_2 lbl n cont c : keep_fv (make_branch_2 lbl n cont c).
Proof.
elim: c lbl n => [|i c IH] lbl n /=.
  by case: lbl => [?|]; [exact: keep_ret|apply: keep_bind; [exact: keep_new_label|move=> ?; exact: keep_ret]].
case: i => *; try by case: lbl => [?|]; [exact: keep_ret|apply: keep_bind; [exact: keep_new_label|move=> ?; exact: keep_ret]].
all: first [exact: keep_ret|exact: IH].
Qed.

Lemma keep_make_branch cont : keep_fv (make_branch cont).
Proof.
rw /make_branch; case: cont => [|i c]; [|case: i => *]; try exact: keep_make_branch_2.
exact: keep_ret.
Qed.

Lemma keep_in_new_function {A} (m : M A) : keep_fv (in_new_function m).
Proof.
move=> st x st'; rw /in_new_function /bind /get_fv /get_max /set_fv /set_max /=.
by case Em: (m _) => [a st2] [_ <-].
Qed.

Lemma in_new_function_inv {A} (m : M A) st a fv1 mx st' :
  in_new_function m st = ((a, fv1, mx), st') ->
  exists st0 st1, m st0 = (a, st1) /\ cs_fv st0 = empty_fv /\ cs_fv st1 = fv1.
Proof.
rw /in_new_function /bind /get_fv /get_max /set_fv /set_max /=.
case Em: (m _) => [a' st2] [<- <- _ _].
by eexists _, st2; split; first exact: Em.
Qed.

Local Ltac keep_tac :=
  repeat first
    [ progress cbv beta iota zeta
    | apply: keep_bind; [|move=> ?]
    | match goal with |- keep_fv (match ?x with _ => _ end) => destruct x end
    | exact: keep_ret | exact: keep_set_max_stack_size | exact: keep_get_max
    | exact: keep_set_max | exact: keep_new_label | exact: keep_push_fun
    | exact: keep_label_code | exact: keep_make_branch ].

Lemma keep_alloc_labels n : keep_fv (alloc_labels n).
Proof. by elim: n => [|n IH] /=; keep_tac. Qed.

Lemma keep_code_makeblock a b t c : keep_fv (code_makeblock a b t c).
Proof. by rw /code_makeblock; case: Nat.ltb; keep_tac. Qed.

Lemma pres_keep Q {A} (m : M A) : keep_fv m -> pres Q m.
Proof. by move=> H st a st' /H ->. Qed.

Lemma pres_bind Q {A B} (m : M A) (f : A -> M B) :
  pres Q m -> (forall a, pres Q (f a)) -> pres Q (bind m f).
Proof.
move=> Hm Hf st b st' /(bind_inv m f) [a [st1 [E1 E2]]] H.
exact: Hf _ _ _ _ E2 (Hm _ _ _ E1 H).
Qed.

Lemma pres_bind_inv Q {A B} (m : M A) (f : A -> M B) :
  pres Q m -> (forall st a st1, m st = (a, st1) -> pres Q (f a)) -> pres Q (bind m f).
Proof.
move=> Hm Hf st b st' /(bind_inv m f) [a [st1 [E1 E2]]] H.
exact: Hf _ _ _ E1 _ _ _ E2 (Hm _ _ _ E1 H).
Qed.

Definition Pfv (B : nat) (e : vm_env) : Prop := Forall (fv_in B) (fv_rev e).

Lemma pos_rel_pres i r sz B :
  1 <= i <= nb_stack r + B -> pres (Pfv B) (pos_rel i r sz).
Proof.
move=> Hi st a st'; rw /pos_rel; case: (Nat.leb_spec i (nb_stack r)) => Hle.
  by move=> [_ <-].
rw /bind /get_fv /=; case: find_at => [p [_ <-]|[_ <-]] // H.
by constructor => //=; lia.
Qed.

Lemma compile_fv_pres r l sz cont B :
  Forall (fv_in (nb_stack r + B)) l -> pres (Pfv B) (compile_fv r l sz cont).
Proof.
elim: l sz cont => [|[i] [|fv l] IH] sz cont /=; first by move=> _; apply: pres_keep; exact: keep_ret.
- move=> /Forall_cons_iff [Hi _].
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  rw /compile_fv_elem; apply: pres_bind => [|k]; first exact: pos_rel_pres.
  by apply: pres_keep; exact: keep_ret.
- move=> /Forall_cons_iff [Hi Hl].
  apply: pres_bind => [|c]; first exact: IH.
  rw /compile_fv_elem; apply: pres_bind => [|k]; first exact: pos_rel_pres.
  by apply: pres_keep; exact: keep_ret.
Qed.

Lemma pres_args_loop Q comp base i args c :
  (forall a d c, In a args -> pres Q (comp a d c)) -> pres Q (args_loop comp base i args c).
Proof.
elim: args i c => [|a args IH] i c H /=; first by apply: pres_keep; exact: keep_ret.
apply: pres_bind => [|c']; first by apply: H; left.
by apply: IH => a' d c'' Ha; apply: H; right.
Qed.

Lemma pres_const_loop Q r sz_b branch c bs :
  (forall b, In b bs -> forall cont, pres Q (compile_lam env r b sz_b cont)) ->
  pres Q (const_loop env r sz_b branch c bs).
Proof.
elim: bs => [|b bs IH] H /=; first by apply: pres_keep; exact: keep_ret.
apply: pres_bind => [|[lbls c']]; first by apply: IH => b' Hb'; apply: H; right.
apply: pres_bind => [|aux]; first by apply: H; left.
by apply: pres_keep; keep_tac.
Qed.

Lemma pres_block_loop Q r sz_b branch le lb c i bs :
  (forall ids b, In (ids, b) bs -> forall cont,
     pres Q (compile_lam env (push_param #|ids| sz_b r) b (sz_b + #|ids|) cont)) ->
  pres Q (block_loop env r sz_b branch le lb c i bs).
Proof.
elim: bs i => [|[ids b] bs IH] i H /=; first by apply: pres_keep; exact: keep_ret.
apply: pres_bind => [|[lbls c']].
  by apply: IH => ids' b' Hb'; exact: (H ids' b' (or_intror Hb')).
apply: pres_bind => [|code_b]; first exact: (H ids b (or_introl erefl)).
by apply: pres_keep; keep_tac.
Qed.

Lemma compile_lam_pres r t sz cont B :
  wf_lam (nb_stack r + B) t -> pres (Pfv B) (compile_lam env r t sz cont).
Proof.
elim/lambda_ind': t r sz cont B.
- move=> n r sz cont B /= /Nat.ltb_lt Hn.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|k]; first by apply: pos_rel_pres; lia.
  by apply: pres_keep; exact: keep_ret.
- move=> ids b IH r sz cont B /= /andP [_ Hwf].
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|lbl]; first by apply: pres_keep; exact: keep_new_label.
  apply: pres_bind_inv => [|st0 [[cf fv] mx] st1 Ein]; first by apply: pres_keep; exact: keep_in_new_function.
  have [s0 [s1 [Em [E0 E1]]]] := in_new_function_inv _ _ _ _ _ _ Ein.
  have Hfv : Pfv (nb_stack r + B) fv.
    rw -E1; apply: (IH (comp_env_fun #|ids|) #|ids| [Kreturn #|ids|] (nb_stack r + B) Hwf _ _ _ Em).
    by rw E0.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_push_fun.
  exact: compile_fv_pres.
- move=> f args IHf /Forall_forall IHargs r sz cont B /= /andP [/andP [_ Hf]] /forallb_forall Hargs.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  have Ha : forall a d c, In a args -> pres (Pfv B) (compile_lam env r a d c).
    by move=> a d c Ha; apply: IHargs => //; exact: Hargs.
  rw /comp_app; case: Nat.eqb; first exact: IHf.
  case: is_tailcall => [k|].
    apply: pres_bind => [|c]; first exact: IHf.
    by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
  case: Nat.leb.
    apply: pres_bind => [|c]; first exact: IHf.
    by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
  apply: pres_bind => [|[lbl cont1]]; first by apply: pres_keep; exact: keep_label_code.
  apply: pres_bind => [|c]; first exact: IHf.
  apply: pres_bind => [|c']; last by apply: pres_keep; exact: keep_ret.
  by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
- move=> tag r sz cont B _ /=; rw /compile_structured_constant.
  by apply: pres_keep; keep_tac.
- move=> tag args /Forall_forall IHargs r sz cont B /= /andP [_ /forallb_forall Hargs].
  have Ha : forall a d c, In a args -> pres (Pfv B) (compile_lam env r a d c).
    by move=> a d c Ha; apply: IHargs => //; exact: Hargs.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|c]; first by apply: pres_keep; exact: keep_code_makeblock.
  case: Nat.eqb; first by apply: pres_keep; exact: keep_ret.
  by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
- move=> ci pt sc brs IHpt IHsc /Forall_forall IHc /Forall_forall IHb r sz cont B Hwf.
  rw compile_lam_case; simpl in Hwf.
  move: Hwf => /andP [/andP [/andP [/andP [/andP [Hsc _] _] /forallb_forall Hc] /forallb_forall Hb] Hpt].
  have {}Hsc : forall sz cont, pres (Pfv B) (compile_lam env r sc sz cont).
    by move=> sz' cont'; exact: IHsc.
  have {}Hpt : forall sz cont, pres (Pfv B) (compile_lam env r pt sz cont).
    by move=> sz' cont'; exact: IHpt.
  have {}Hc : forall sz' branch c, pres (Pfv B) (const_loop env r sz' branch c (constant_branches brs)).
    move=> sz' branch c; apply: pres_const_loop => b Hb' cont'.
    by apply: IHc => //; exact: Hc.
  have {}Hb : forall sz' branch le lb c,
      pres (Pfv B) (block_loop env r sz' branch le lb c 0 (nonconstant_branches brs)).
    move=> sz' branch le lb c; apply: pres_block_loop => ids b Hb' cont'.
    apply: (IHb (ids, b)) => //=.
    have := Hb _ Hb'; rw /=; congr (wf_lam _ _ = true); rw /=; lia.
  repeat first
    [ progress cbv beta iota zeta
    | apply: pres_bind; [|move=> ?]
    | match goal with |- pres _ (match ?x with _ => _ end) => destruct x end
    | exact: Hsc | exact: Hpt | exact: Hc | exact: Hb
    | (apply: pres_keep; exact: keep_alloc_labels)
    | (apply: pres_keep; keep_tac; fail) ].
- move=> s r sz cont B _ /=; rw /compile_structured_constant.
  by apply: pres_keep; keep_tac.
- move=> ind r sz cont B _ /=; rw /compile_structured_constant.
  by apply: pres_keep; keep_tac.
- move=> d c IHd IHc r sz cont B /= /andP [Hd Hc].
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|c1]; first exact: IHd.
  exact: IHc.
- move=> na d b IHd IHb r sz cont B /= /andP [/andP [_ Hd] Hb].
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|cb]; first exact: (IHb (push_local sz r)).
  exact: IHd.
- move=> c r sz cont B _ /=; rw /compile_structured_constant.
  by apply: pres_keep; keep_tac.
Qed.

Lemma compile_lam_scope r t sz cont st code st' B :
  wf_lam (nb_stack r + B) t -> compile_lam env r t sz cont st = (code, st') ->
  Forall (fv_in B) (fv_rev (cs_fv st)) -> Forall (fv_in B) (fv_rev (cs_fv st')).
Proof. by move=> Hwf H HQ; exact: (compile_lam_pres r t sz cont B Hwf _ _ _ H HQ). Qed.

(** The first instruction of compiled code (never a label, RESTART, ...). *)
Definition entry_instr (i : instruction) : bool :=
  match i with
  | Kacc _ | Kenvacc _ | Kclosure _ _ | Kpush_retaddr _ | Kmakeblock _ _ => true
  | Kconst (Const_b0 k) => is_immed k
  | Kconst _ => true
  | _ => false
  end.

Definition head_ok (c : bytecodes) : Prop := exists i k, c = i :: k /\ entry_instr i.

Lemma pos_rel_entry i r sz st k st' : pos_rel i r sz st = (k, st') -> entry_instr k.
Proof.
rw /pos_rel; case: Nat.leb; first by move=> [<- _].
by rw /bind /get_fv /=; case: find_at => [p|] [<- _].
Qed.

Lemma compile_fv_head r l sz cont st code st' :
  head_ok cont -> compile_fv r l sz cont st = (code, st') -> head_ok code.
Proof.
elim: l sz cont st code st' => [|[i] [|fv l] IH] sz cont st code st' Hc /=.
- by case=> <- _.
- move=> H; binv H; rw /compile_fv_elem in H; binv H; move: H => [= <- _].
  by exists x0, cont; split => //; exact: pos_rel_entry E0.
- move=> H; binv H; rw /compile_fv_elem in H; binv H; move: H => [= <- _].
  by exists x0, (Kpush :: x); split => //; exact: pos_rel_entry E0.
Qed.

Lemma args_loop_head comp base i args c st code st' :
  (forall a d c st code st', In a args -> comp a d c st = (code, st') -> head_ok code) ->
  (args <> [] \/ head_ok c) -> args_loop comp base i args c st = (code, st') -> head_ok code.
Proof.
elim: args i c st => [|a args IH] i c st H Hne /=.
  by case: Hne => // Hc [<- _].
move=> E; binv E; apply: IH E => [a' d c' st1 code1 st1' Ha|]; first by apply: H; right.
by right; apply: H E0; left.
Qed.

Lemma compile_lam_head n r t sz cont st code st' :
  wf_lam n t -> compile_lam env r t sz cont st = (code, st') ->
  exists i k, code = i :: k /\ entry_instr i.
Proof.
elim/lambda_ind': t n r sz cont st code st'.
- move=> m n r sz cont st code st' _ /= H; binv H; binv H; move: H => [= <- _].
  by exists x0, cont; split => //; exact: pos_rel_entry E0.
- move=> ids b _ n r sz cont st code st' _ /= H; do 4 binv H.
  by apply: compile_fv_head H; exists (Kclosure x0 (size v)), cont.
- move=> f args _ /Forall_forall IHargs n r sz cont st code st' /=.
  move=> /andP [/andP [/Nat.ltb_lt Hn _] /forallb_forall Hargs] H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> head_ok code.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n r d c t0 cd t1 (Hargs a Ha).
  have Hne : args <> [] by move=> Ea; move: Hn; rw Ea /=; lia.
  move: H; rw /comp_app; have -> : (#|args| =? 0) = false by apply/Nat.eqb_neq; lia.
  case: (is_tailcall cont) => [k|] H.
    by binv H; rw comp_args_loop in H; apply: args_loop_head H; [exact: Ha|left].
  case: (#|args| <=? 4) H => H.
    by binv H; rw comp_args_loop in H; apply: args_loop_head H; [exact: Ha|left].
  by binv H; binv H; binv H; move: H => [= <- _]; exists (Kpush_retaddr l), x1.
- move=> tag n r sz cont st code st' /= Hi; rw /compile_structured_constant => H.
  by binv H; binv H; move: H => [= <- _]; exists (Kconst (Const_b0 tag)), cont.
- move=> tag args /Forall_forall IHargs n r sz cont st code st' /=.
  move=> /andP [/andP [_ /Nat.ltb_lt Hn] /forallb_forall Hargs] H; binv H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> head_ok code.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n r d c t0 cd t1 (Hargs a Ha).
  have Hne : args <> [] by move=> Ea; move: Hn; rw Ea /=; lia.
  move: H; have -> : (#|args| =? 0) = false by apply/Nat.eqb_neq; lia.
  by rw comp_args_loop => H; apply: args_loop_head H; [exact: Ha|left].
- move=> ci pt sc brs _ IHsc _ _ n r sz cont st code st' Hwf.
  rw compile_lam_case => H; simpl in Hwf.
  move: Hwf => /andP [/andP [/andP [/andP [/andP [Hsc _] _] _] _] _].
  do 2 binv H; do 8 binv H; destruct b as [kr|lr]; cbv beta iota in H; do 7 binv H.
  all: exact: IHsc _ _ _ _ _ _ _ Hsc H.
- move=> s n r sz cont st code st' _ /=; rw /compile_structured_constant => H.
  by binv H; binv H; move: H => [= <- _]; exists (Kconst (Const_sort s)), cont.
- move=> ind n r sz cont st code st' _ /=; rw /compile_structured_constant => H.
  by binv H; binv H; move: H => [= <- _]; exists (Kconst (Const_ind ind)), cont.
- move=> d c _ IHc n r sz cont st code st' /= /andP [_ Hc] H; binv H; binv H.
  exact: IHc _ _ _ _ _ _ _ Hc H.
- move=> na d b IHd _ n r sz cont st code st' /= /andP [/andP [_ Hd] _] H; binv H; binv H.
  exact: IHd _ _ _ _ _ _ _ Hd H.
- move=> c n r sz cont st code st' _ /=; rw /compile_structured_constant => H.
  by binv H; binv H; move: H => [= <- _]; exists (Kconst (Const_val c)), cont.
Qed.

Lemma length_set_nth {A} (l : list A) n a : #|set_nth l n a| = #|l|.
Proof. by elim: l n => [|b l IH] [|n] //=; rw IH. Qed.

Lemma nth_error_set_nth_eq {A} (l : list A) n a :
  n < #|l| -> nth_error (set_nth l n a) n = Some a.
Proof. by elim: l n => [|b l IH] [|n] //= H; first [lia|apply: IH; lia]. Qed.

Lemma nth_error_set_nth_neq {A} (l : list A) n m a :
  n <> m -> nth_error (set_nth l n a) m = nth_error l m.
Proof. by elim: l n m => [|b l IH] [|n] [|m] H //=; first [lia|apply: IH; lia]. Qed.

Lemma dd_add_pop branch n c :
  (branch = Kjump \/ exists k, branch = Kreturn k) -> dd (add_pop n (branch :: c)) = dd c.
Proof. by case=> [->|[k ->]] //=; case: (n =? 0). Qed.

(** The branches of a match: each one is labelled inside the code of the
    loop, and compiled from an intermediate compiler state. *)
Lemma const_loop_spec r sz_b branch c bs st lbls c2 st'' :
  const_loop env r sz_b branch c bs st = ((lbls, c2), st'') -> fv_ok st ->
  (branch = Kjump \/ exists k, branch = Kreturn k) -> dd c = c ->
  #|lbls| = #|bs| /\ (exists A, c2 = A ++ c) /\ dd c2 = c2 /\
  forall t b, nth_error bs t = Some b ->
    exists l A ct st1 aux st2 X,
      nth_error lbls t = Some l /\ fv_ok st1 /\ st_le st st1 /\ st_le st2 st'' /\
      compile_lam env r b sz_b (branch :: ct) st1 = (aux, st2) /\
      c2 = A ++ Klabel l :: X /\ (X = aux \/ Klabel l :: X = aux).
Proof.
move=> E Hok Hbr Hdd.
elim: bs st lbls c2 st'' E Hok => [|b bs IH] st lbls c2 st'' E Hok.
  move: E => /= [<- <- _]; split=> //; split; first by exists [].
  by split=> // -[|t] b' [=].
move: E => /= E.
apply bind_inv in E as [[lbls1 c1] [st1 [E1 E]]].
apply bind_inv in E as [aux [st2 [E2 E]]].
apply bind_inv in E as [[lb cb] [st3 [E3 [= <- <- <-]]]].
have [Hlen [[A1 HA1] [Hdd1 Hall]]] := IH _ _ _ _ E1 Hok.
have [Hle1 Hok1] := mono_const_loop env r sz_b branch c bs
  (fun b _ cenv sz cont => compile_lam_mono env cenv b sz cont) _ _ _ E1 Hok.
have [Hle2 Hok2] := compile_lam_mono env r b sz_b (branch :: c1) _ _ _ E2 Hok1.
have [Hle3 Hok3] := mono_label_code aux _ _ _ E3 Hok2.
have [X HX] := compile_lam_sfx _ _ _ _ _ _ _ E2.
have Hdb : dd (branch :: c1) = c1 by case: Hbr => [->|[k ->]] /=; exact: Hdd1.
rw Hdb in HX.
have [Z [HZ [X' [HX' HXa]]]] : exists Z, cb = Z ++ c1 /\
    exists X', cb = Klabel lb :: X' /\ (X' = aux \/ Klabel lb :: X' = aux).
  case: (label_code_sfx _ _ _ _ _ E3) => [->|[-> [c' Ec']]].
    by exists (Klabel lb :: X); split; [rw HX|exists aux; split => //; left].
  by exists X; split => //; exists c'; split => //; right.
split; first by rw /= Hlen.
split; first by exists (Z ++ A1); rw HZ HA1 app_assoc.
split; first by rw HX'.
move=> [|t] b0 /= Hb0.
  move: Hb0 => [<-].
  by exists lb, [], c1, st1, aux, st2, X'.
have [l [A [ct [s1 [aux1 [s2 [X1 [Hl [Hok' [Hle' [Hle'' [Hc [HA HX1]]]]]]]]]]]]] := Hall _ _ Hb0.
exists l, (Z ++ A), ct, s1, aux1, s2, X1; split; first exact: Hl. split; first exact: Hok'. split; first exact: Hle'.
split; first exact: st_le_trans _ _ _ Hle'' (st_le_trans _ _ _ Hle2 Hle3).
by split => //; split => //; rw HZ HA -app_assoc.
Qed.

Lemma block_loop_spec r sz_b branch le lbl_blocks c i bs st lb' c3 st'' :
  block_loop env r sz_b branch le lbl_blocks c i bs st = ((lb', c3), st'') -> fv_ok st ->
  (branch = Kjump \/ exists k, branch = Kreturn k) -> dd c = c ->
  i + #|bs| < last_non_constant_constructor_tag ->
  i + #|bs| < #|lbl_blocks| ->
  #|lb'| = #|lbl_blocks| /\ (exists A, c3 = A ++ c) /\ dd c3 = c3 /\
  nth_error lb' 0 = nth_error lbl_blocks 0 /\
  forall t ids b, nth_error bs t = Some (ids, b) ->
    exists l A ct st1 aux st2,
      nth_error lb' (S (i + t)) = Some l /\ fv_ok st1 /\ st_le st st1 /\ st_le st2 st'' /\
      compile_lam env (push_param #|ids| sz_b r) b (sz_b + #|ids|)
        (add_pop #|ids| (branch :: ct)) st1 = (aux, st2) /\
      c3 = A ++ Klabel l :: Kpushfields #|ids| :: aux.
Proof.
move=> E Hok Hbr Hdd.
elim: bs i st lb' c3 st'' E Hok => [|[ids b] bs IH] i st lb' c3 st'' E Hok Hi Hn.
  move: E => /= [<- <- _]; split=> //; split; first by exists [].
  by split=> //; split=> // -[|t] ids b' [=].
apply bind_inv in E as [[lb1 c1] [s1 [E1 E]]].
apply bind_inv in E as [cb [s2 [E2 E]]].
apply bind_inv in E as [cb' [s3 [E3 E]]].
apply bind_inv in E as [[l cb''] [s4 [E4 [= <- <- <-]]]].
have Htag : (S i <? last_non_constant_constructor_tag) = true.
  by apply/Nat.ltb_lt; move: Hi => /=; lia.
rw Htag in E3 E4 *.
apply bind_inv in E3 as [? [s3' [E3a [= <- <-]]]].
apply bind_inv in E4 as [l' [s5 [E5 [= <- <- <-]]]].
have [Hle1 Hok1] := mono_block_loop env r sz_b branch le lbl_blocks c (S i) bs
  (fun ids b _ cenv sz cont => compile_lam_mono env cenv b sz cont) _ _ _ E1 Hok.
have [Hle2 Hok2] := compile_lam_mono env _ _ _ _ _ _ _ E2 Hok1.
have [Hle3 Hok3] := mono_set_max_stack_size _ _ _ _ E3a Hok2.
have [Hle4 Hok4] := mono_new_label _ _ _ E5 Hok3.
have [Hlen [[A1 HA1] [Hdd1 [H0 Hall]]]] :=
  IH _ _ _ _ _ E1 Hok ltac:(move: Hi => /=; lia) ltac:(move: Hn => /=; lia).
have [X HX] := compile_lam_sfx _ _ _ _ _ _ _ E2.
rw (dd_add_pop _ _ _ Hbr) Hdd1 in HX.
split; first by rw length_set_nth.
split; first by exists (Klabel l' :: Kpushfields #|ids| :: X ++ A1); rw HX HA1 /= -app_assoc.
split; first done.
split; first by rw nth_error_set_nth_neq // H0.
move=> [|t] ids0 b0 Hb0.
  move: Hb0 => [= <- <-].
  exists l', [], c1, s1, cb, s2.
  split; first by rw Nat.add_0_r; apply: nth_error_set_nth_eq; rw Hlen; move: Hn => /=; lia.
  split; first exact: Hok1.
  split; first exact: Hle1.
  split; first exact: st_le_trans _ _ _ Hle3 Hle4.
  by split; first exact: E2.
have [l1 [A [ct [s1' [aux [s2' [Hl [Hok' [Hle' [Hle'' [Hc HA]]]]]]]]]]] := Hall _ _ _ Hb0.
exists l1, (Klabel l' :: Kpushfields #|ids| :: X ++ A), ct, s1', aux, s2'.
split.
  have -> : S (i + S t) = S (S i + t) by lia.
  by rw nth_error_set_nth_neq; [lia|exact: Hl].
split; first exact: Hok'.
split; first exact: Hle'.
split; first exact: st_le_trans _ _ _ Hle''
  (st_le_trans _ _ _ Hle2 (st_le_trans _ _ _ Hle3 Hle4)).
split; first exact: Hc.
by rw HX HA /= -app_assoc.
Qed.

End Static.
