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

(** The code ends with the continuation (up to dead code). *)
Lemma compile_lam_sfx r t sz cont st code st' :
  compile_lam env r t sz cont st = (code, st') -> sfx cont code.
Admitted.

(** Free variables of a function body are in its scope. *)
Definition fv_in (B : nat) (d : fv_elem) : Prop := let '(FVrel j) := d in 1 <= j <= B.

Lemma compile_lam_scope r t sz cont st code st' B :
  wf_lam (nb_stack r + B) t -> compile_lam env r t sz cont st = (code, st') ->
  Forall (fv_in B) (fv_rev (cs_fv st)) -> Forall (fv_in B) (fv_rev (cs_fv st')).
Admitted.

(** The first instruction of compiled code (never a label, RESTART, ...). *)
Definition entry_instr (i : instruction) : bool :=
  match i with
  | Kacc _ | Kenvacc _ | Kclosure _ _ | Kpush_retaddr _ | Kmakeblock _ _ => true
  | Kconst (Const_b0 k) => is_immed k
  | _ => false
  end.

Lemma compile_lam_head n r t sz cont st code st' :
  wf_lam n t -> compile_lam env r t sz cont st = (code, st') ->
  exists i k, code = i :: k /\ entry_instr i.
Admitted.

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
Admitted.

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
Admitted.

End Static.
