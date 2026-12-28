(** * Static properties of the compiler

    Facts about [compile_lam] (Bytegen.v) used by the simulation proof
    (Sim.v): side conditions on terms ([wf_lam]), monotonicity of the
    compiler state ([mono]: the free-variable table and the function codes
    only grow), the code produced ends with the continuation ([sfx]), the
    shape of the code of a match ([const_loop], [block_loop]) and of a
    block of fixpoints ([fix_type_loop], [fix_body_loop],
    [compile_lam_fix_spec]) or of cofixpoints ([cofix_type_loop],
    [cofix_body_loop]), the scope of the free variables and the first
    instruction of compiled code. *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames.
From VMC.Spec Require Import PrimOps ArrOps.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes Bytegen Emit.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

Open Scope nat_scope.

(** ** Side conditions on terms *)

(** A pre-built constant: immediate constant tags, non-empty blocks of
    tag at least 1 ([Emit.block_val] nests the blocks of the tags from 245
    on, with the integer [tag - 245] in field 0, which is immediate as for
    [Lmakeblock]: [Vmlambda.as_value] does not check it, but genlambda
    only translates the constructors of an inductive type with at most
    [2 ^ 24 + 244] non-constant constructors,
    [Vmerrors.check_compilable_ind], genlambda.ml:626, so the tag of a
    block is at most [2 ^ 24 + 245]). *)
Fixpoint wf_sconst (c : sconst) : bool :=
  match c with
  | SCint tag => is_immed tag
  | SCblock tag args =>
      (1 <=? tag) && is_immed (tag - last_non_constant_constructor_tag) &&
      (0 <? #|args|) && forallb wf_sconst args
  | SCuint _ => true
  end.

(** The side conditions of the simulation (Sim.v), the checks on the
    lambda code that the compiler is given (README.theorems.md lists them
    with the checks on the emitted code, and the lines of Rocq that check
    each bound or truncate silently). A local definition
    [Llet na d b] may have any definition, a variable included: the
    emitter then fuses the ACC of the definition, the PUSH of the let and
    the first ACC of the body into a PUSHACCMANY window that reads the
    slots it has just pushed (e.g. [Llet x (Lint 0) (Llet x (Lrel 0)
    (Llet x (Lrel 0) (Lrel 0)))] emits CONST0; PUSHACCMANY 0 3), which the
    VM executes correctly with the upstream fix of PUSHACCMANY
    (rocq-prover/rocq PR #22931, in Rocq 9.3.1, the target; Rocq 9.3.0 read
    unwritten slots there). [md] is the universe mode the code is compiled
    in ([Bytegen.uinstance]). *)
(** The condition on the universe levels of a sort or of an instance in
    the mode [md], given as [closed nu]: no variable from [nu] on. In the
    body of a polymorphic constant ([Bound nu]), the variables are those
    of the constant. In [Global] mode (the main program, the monomorphic
    bodies) there is none: the universe variables, those of the abstract
    context of the comparison, are compiled as constants. *)
Definition wf_univs (md : uinstance) (closed : nat -> bool) : bool :=
  if md is Bound nu then closed nu else true.
Arguments wf_univs md closed /.

Fixpoint wf_lamM (md : uinstance) (n : nat) (t : lambda) : bool :=
  match t with
  (* in the body of a polymorphic constant, [n] counts the instance, the
     last slot of the environment, which no variable reads *)
  | Lrel i => (if md is Bound _ then S i else i) <? n
  | Llam ids b => (0 <? #|ids|) && wf_lamM md (#|ids| + n) b
  | Lapp f args => (0 <? #|args|) && wf_lamM md n f && forallb (wf_lamM md n) args
  | Lint tag => is_immed tag
  | Lmakeblock tag args =>
      (* a block of tag 245 or more is nested ([nest_block]): its code
         loads the integer [tag - 245] as [Lint] does, [Kconst (Const_b0 _)],
         which is an immediate operand of the instruction under the same
         condition (for a tag below 245 the integer is 0) *)
      (1 <=? tag) && is_immed (tag - last_non_constant_constructor_tag) &&
      (0 <? #|args|) && forallb (wf_lamM md n) args
  | Lcase ci pt sc brs =>
      (* the sizes word of SWITCH has 24 bits for the number of constant
         entries (vmemitcodes.ml:523-532): those of the match, and those
         of the nested switch on the constructors with arguments of tag
         245 and more, [Kswitch lbl_eblocks [||]], which has
         [S #|nonconstant_branches brs| - 245] constant entries *)
      wf_lamM md n sc &&
      (Z.of_nat #|constant_branches brs| <? 2 ^ 24)%Z &&
      (Z.of_nat (S #|nonconstant_branches brs| - last_non_constant_constructor_tag) <? 2 ^ 24)%Z &&
      forallb (wf_lamM md n) (constant_branches brs) &&
      forallb (fun '(ids, b) => wf_lamM md (#|ids| + n) b) (nonconstant_branches brs) &&
      wf_lamM md n pt &&
      (* the arity of a constructor with arguments is the operand of the
         PUSHFIELDS of its branch, a 32-bit word of the code (out_int,
         vmemitcodes.ml:322-323, 533-534, which keeps its low 32 bits),
         [ar] for a tag below 245, [ar + 1] for a larger tag (the nested
         block also holds the tag); genlambda takes it from the reloc
         table (genlambda.ml:718-735), whose arities the conversion test
         reads back from the annotation of a stuck match; the check bounds
         the larger operand [ar + 1] *)
      forallb (fun '(ids, _) => (Z.of_nat (S #|ids|) <? 2 ^ 31)%Z) (nonconstant_branches brs)
  | Lsort s => wf_univs md (fun nu => Universes.closedu_sort nu s)
  | Lind _ u => wf_univs md (fun nu => Universes.closedu_level_instance nu u)
  | Lprod d c => wf_lamM md n d && wf_lamM md n c
  | Llet _ d b => wf_lamM md n d && wf_lamM md (S n) b
  | Lval c => wf_sconst c
  | Lfix init defs =>
      (* the function [init] is in the block; the types are code in the
         enclosing scope, the bodies under the [#|defs|] functions (a body
         need not be an abstraction, nor bind the recursive argument:
         [add_grabrec] emits [GRAB -1] for a body with a let-in before its
         first lambda); the number of functions is a 32-bit word of the
         code (CLOSUREREC, [out_int], vmemitcodes.ml:322-323, 493, which
         keeps its low 32 bits: a larger count would be truncated), read
         back by GRABREC from the info word [3 (n - j) - 1] of a function
         as an [Int_val] *)
      (init <? #|defs|) &&
      forallb (fun d => wf_lamM md n (lf_type d) && wf_lamM md (#|defs| + n) (lf_body d)) defs &&
      (Z.of_nat #|defs| <? 2 ^ 31)%Z
  (* the index is a 32-bit word of the code (PROJ, [out_int],
     vmemitcodes.ml:322-323), read back from the [ATOM_PROJ_TAG] block of
     a stuck projection as an [Int_val] *)
  | Lproj p c => (Z.of_nat (proj_arg p) <? 2 ^ 31)%Z && wf_lamM md n c
  | Lcofix init defs =>
      (init <? #|defs|) &&
      forallb (fun '(ty, bd) => wf_lamM md n ty && wf_lamM md (#|defs| + n) bd) defs
  | Lconst _ u => wf_univs md (fun nu => Universes.closedu_level_instance nu u)
  | Luint _ => true
  (* [CHECK<OP>INT63] takes its arguments in [accu] and [sp[0]]: the
     translation applies the operation to exactly its arity
     ([Translate.lambda_of_prim]) *)
  | Lprim _ op args => (#|args| =? prim_arity op) && forallb (wf_lamM md n) args
  | Lparray args def => forallb (wf_lamM md n) args && wf_lamM md n def
  (* the type parameter, then exactly [arr_nargs op] arguments
     ([CHECKCAMLCALL*] and the [APPLY] of the fallback code); the
     instance as for [Lconst] (the fallback code's [compile_get_global]) *)
  | Lcamlprim _ u op args =>
      (#|args| =? S (arr_nargs op)) && forallb (wf_lamM md n) args &&
      wf_univs md (fun nu => Universes.closedu_level_instance nu u)
  end.

Abbreviation wf_lam := (wf_lamM Global).

Lemma wf_rel_lt md i n : ((if md is Bound _ then S i else i) <? n) -> i < n.
Proof. by case: md => [|?] /Nat.ltb_lt; lia. Qed.

(** The body under the abstraction of a function of a block of
    fixpoints ([decompose_Llam]). *)
Lemma wf_lam_decompose {md} n t ids b :
  wf_lamM md n t -> decompose_Llam t = (ids, b) -> wf_lamM md (#|ids| + n) b.
Proof.
case: t => //= *; match goal with E : (_, _) = (_, _) |- _ => case: E => <- <- end => //.
by match goal with H : is_true (_ && _) |- _ => case/andP: H end.
Qed.

Lemma wf_lamM_mono md t : forall n n', n <= n' -> wf_lamM md n t -> wf_lamM md n' t.
Proof.
have Hfa : forall (A : Type) (f g : A -> bool) l,
    (forall x, In x l -> f x -> g x) -> forallb f l -> forallb g l.
{ move=> A f g l H /forallb_forall Hf; apply/forallb_forall => x Hx; exact: H x Hx (Hf x Hx). }
elim/lambda_ind_decompose: t => [i|ids b IH|f args IHf /Forall_forall IHa|tag
  |tag args /Forall_forall IHa|ci pt sc brs IHpt IHsc /Forall_forall IHc /Forall_forall IHb|s|ind u
  |d c IHd IHc|na d b IHd IHb|c|init defs /Forall_forall IH|p c IHc|init defs /Forall_forall IH
  |kn u|i|kn op args /Forall_forall IHa|args def /Forall_forall IHa IHd|kn u op args /Forall_forall IHa]
  n n' Hn /=; try done.
- by move=> /Nat.ltb_lt Hi; apply/Nat.ltb_lt; lia.
- by move=> /andP [-> /IH H] /=; apply: H; lia.
- move=> /andP [/andP [-> /IHf -> //] Has] /=; apply: (Hfa _ _ _ _ _ Has) => a Ha; exact: IHa.
- move=> /andP [-> Has]; apply: (Hfa _ _ _ _ _ Has) => a Ha; exact: IHa.
- move=> /andP [/andP [/andP [/andP [/andP [/andP [/IHsc -> // -> ] ->] Hc] Hb] /IHpt -> //] ->].
  rw /= !andbT; apply/andP; split; first by apply: (Hfa _ _ _ _ _ Hc) => a Ha; exact: IHc.
  apply: (Hfa _ _ _ _ _ Hb) => -[ids b] Hib; apply: IHb Hib _ _ _; lia.
- by move=> /andP [/IHd -> // /IHc ->].
- by move=> /andP [/IHd -> // /IHb ->] //; lia.
- move=> /andP [/andP [-> Hds] ->]; rw andbT /=.
  apply: (Hfa _ _ _ _ _ Hds) => d Hd /andP [/(proj1 (IH d Hd)) -> //].
  move=> /(proj1 (proj2 (IH d Hd))) -> //; lia.
- by move=> /andP [-> /IHc ->].
- move=> /andP [-> Hds].
  apply: (Hfa _ _ _ _ _ Hds) => -[ty bd] Hd /andP [/(proj1 (IH _ Hd)) -> //].
  move=> /(proj1 (proj2 (IH _ Hd))) -> //; lia.
- move=> /andP [-> Has]; apply: (Hfa _ _ _ _ _ Has) => a Ha; exact: IHa.
- move=> /andP [Has /IHd -> //]; rw andbT.
  apply: (Hfa _ _ _ _ _ Has) => a Ha; exact: IHa.
- move=> /andP [/andP [-> Has] ->]; rw andbT /=.
  apply: (Hfa _ _ _ _ _ Has) => a Ha; exact: IHa.
Qed.

(** A linked body that the proofs cover: a closed monomorphic body, or
    the body of a polymorphic constant with [nu > 0] universe variables
    ([Bound nu]), closed under its leading abstractions
    ([compile_poly_lam]). As [compile_link_at], a body with no universe
    variable is a monomorphic one. *)
Definition link_ok (kb : kername * uinstance * lambda) : bool :=
  match kb.1.2 with
  | Bound (S _ as nu) => wf_lamM (Bound nu) (S #|(decompose_Llam kb.2).1|) (decompose_Llam kb.2).2
  | _ => wf_lam 0 kb.2
  end.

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

Lemma set_max_stack_size_st n st st' :
  set_max_stack_size n st = (tt, st') ->
  cs_fv st' = cs_fv st /\ cs_funs st' = cs_funs st /\ cs_lbl st' = cs_lbl st.
Proof. by rw /set_max_stack_size /bind /get_max /=; case: Nat.ltb => -[<-]. Qed.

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
case: Nat.leb.
  by move=> [_ <-] H; split => //; exact: st_le_refl.
rw /bind /get_fv /=; case: find_at => [p [_ <-]|[_ <-]] H.
  by split => //; exact: st_le_refl.
split; last by rw /fv_ok /= H.
by split; [eexists [_]|split; [exists []|]].
Qed.

Lemma mono_pos_instance r sz : mono (pos_instance r sz).
Proof.
move=> st a st'; rw /pos_instance; case: toplevel_univs.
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
Fixpoint args_loop {A} (comp : A -> nat -> bytecodes -> M bytecodes) (base i : nat)
    (args : list A) (c : bytecodes) : M bytecodes :=
  match args with
  | [] => ret c
  | a :: args =>
      bind (comp a (base - i) (if i =? 0 then c else Kpush :: c))
        (fun c => args_loop comp base (S i) args c)
  end.

Lemma comp_args_loop {A} (comp : A -> nat -> bytecodes -> M bytecodes) args sz cont st :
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

(** ** The fixpoint case of [compile_lam], with its loops as top-level
    functions *)

(** The loop over the types of a block of fixpoints: each type is
    compiled with its own maximal stack size, labelled and pushed as a
    function code. *)
Definition fix_type_loop (env : glob_env) : list lfixdef -> M (list label) :=
  fix loop (ds : list lfixdef) : M (list label) :=
           match ds with
           | [] => ret []
           | (mk_lfixdef _ ty _) :: ds =>
               set_max 0 ;;;
               fcode <- compile_lam env comp_env_fix_type ty 0 [Kstop] ;;
               mx <- get_max ;;
               let fcode := ensure_stack_capacity mx fcode in
               '(lbl, fcode) <- label_code fcode ;;
               push_fun fcode ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end.

(** The loop over the bodies of a block of [ndef] fixpoints: each body,
    [b] under the abstraction [ids] ([decompose_Llam]), is compiled as a function of arity [#|ids|] in
    [comp_env_fix ndef #|ids|], with its own maximal stack size, and
    pushed with its [add_grabrec] header. *)
Definition fix_body_loop (env : glob_env) (ndef : nat) : list lfixdef -> M (list label) :=
  fix loop (ds : list lfixdef) : M (list label) :=
           match ds with
           | [] => ret []
           | (mk_lfixdef r _ bd) :: ds =>
               let ar := #|fst (decompose_Llam bd)| in
               set_max 0 ;;;
               cont1 <- (match bd with
                         | Llam _ body => compile_lam env (comp_env_fix ndef ar) body ar [Kreturn ar]
                         | _ => compile_lam env (comp_env_fix ndef ar) bd ar [Kreturn ar]
                         end) ;;
               mx <- get_max ;;
               let cont1 := ensure_stack_capacity mx cont1 in
               lbl <- new_label ;;
               push_fun (add_grabrec r ar lbl cont1) ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end.

(** The code compiled for a body [bd] of [fix_body_loop]. *)
Lemma fix_body_match env ndef ar bd :
  match bd with
  | Llam _ body => compile_lam env (comp_env_fix ndef ar) body ar [Kreturn ar]
  | _ => compile_lam env (comp_env_fix ndef ar) bd ar [Kreturn ar]
  end = compile_lam env (comp_env_fix ndef ar) (snd (decompose_Llam bd)) ar [Kreturn ar].
Proof. by case: bd. Qed.

Lemma compile_lam_fix env cenv init defs sz cont :
  compile_lam env cenv (Lfix init defs) sz cont =
  (set_max_stack_size sz ;;;
      let ndef := #|defs| in
      fv0 <- get_fv ;; max0 <- get_max ;;
      set_fv empty_fv ;;;
      lbl_types <- fix_type_loop env defs ;;
      lbl_bodies <- fix_body_loop env ndef defs ;;
      fv <- get_fv ;; set_fv fv0 ;;; set_max max0 ;;;
      compile_fv cenv (fv_rev fv) sz
        (Kclosurerec (size fv) init lbl_types lbl_bodies :: cont)).
Proof. reflexivity. Qed.

(** Running the fixpoint case: the loops run from a state [s0] with an
    empty free-variable table and the function codes and labels of [st];
    the shared table is the one they end with ([cs_fv s1]); the closures
    are then built from the state [s2], which has the free variables of
    [st] and the function codes and labels of [s1]. *)
Lemma compile_lam_fix_inv env cenv init defs sz cont st code st' :
  compile_lam env cenv (Lfix init defs) sz cont st = (code, st') ->
  exists lts lbs s0 s01 s1 s2,
    cs_fv s0 = empty_fv /\ cs_funs s0 = cs_funs st /\ cs_lbl s0 = cs_lbl st /\
    fix_type_loop env defs s0 = (lts, s01) /\
    fix_body_loop env #|defs| defs s01 = (lbs, s1) /\
    cs_fv s2 = cs_fv st /\ cs_funs s2 = cs_funs s1 /\ cs_lbl s2 = cs_lbl s1 /\
    compile_fv cenv (fv_rev (cs_fv s1)) sz
      (Kclosurerec (size (cs_fv s1)) init lts lbs :: cont) s2 = (code, st').
Proof.
rw compile_lam_fix /bind /get_fv /get_max /set_fv /set_max.
case Ea: (set_max_stack_size sz st) => [[] sa] /=.
case Ee: (fix_type_loop env defs _) => [lts se].
case Ef: (fix_body_loop env #|defs| defs se) => [lbs sf] H.
have [Fva [Fa La]] := set_max_stack_size_st _ _ _ Ea.
do 6 eexists.
refine (conj _ (conj _ (conj _ (conj Ee (conj Ef (conj _ (conj _ (conj _ H)))))))).
all: by rw /= ?Fva ?Fa ?La.
Qed.

(** ** The cofixpoint case of [compile_lam], with its loops as top-level
    functions *)

(** The loop over the types of a block of [ndef] cofixpoints, as
    [fix_type_loop], in [comp_env_cofix_type ndef]. *)
Definition cofix_type_loop (env : glob_env) (ndef : nat) :
    list (lambda * lambda) -> M (list label) :=
  fix loop (ds : list (lambda * lambda)) : M (list label) :=
           match ds with
           | [] => ret []
           | (ty, _) :: ds =>
               set_max 0 ;;;
               fcode <- compile_lam env (comp_env_cofix_type ndef) ty 0 [Kstop] ;;
               mx <- get_max ;;
               let fcode := ensure_stack_capacity mx fcode in
               '(lbl, fcode) <- label_code fcode ;;
               push_fun fcode ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end.

(** The loop over the bodies of a block of [ndef] cofixpoints: each body,
    [b] under the abstraction [ids] ([decompose_Llam]), is compiled at
    depth [#|ids| + 1] in [comp_env_cofix ndef #|ids|] with the
    continuation [cont_cofix #|ids|], with its own maximal stack size, and
    pushed with its [add_grab (#|ids| + 1)] header. *)
Definition cofix_body_loop (env : glob_env) (ndef : nat) :
    list (lambda * lambda) -> M (list label) :=
  fix loop (ds : list (lambda * lambda)) : M (list label) :=
           match ds with
           | [] => ret []
           | (_, bd) :: ds =>
               let ar := #|fst (decompose_Llam bd)| in
               set_max 0 ;;;
               lbl <- new_label ;;
               set_max_stack_size (ar + 4) ;;;
               cont1 <- (match bd with
                         | Llam _ body =>
                             compile_lam env (comp_env_cofix ndef ar) body (ar + 1) (cont_cofix ar)
                         | _ => compile_lam env (comp_env_cofix ndef ar) bd (ar + 1) (cont_cofix ar)
                         end) ;;
               mx <- get_max ;;
               let cont1 := ensure_stack_capacity mx cont1 in
               push_fun (add_grab (ar + 1) lbl cont1) ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end.

(** The code compiled for a body [bd] of [cofix_body_loop]. *)
Lemma cofix_body_match env ndef ar bd :
  match bd with
  | Llam _ body => compile_lam env (comp_env_cofix ndef ar) body (ar + 1) (cont_cofix ar)
  | _ => compile_lam env (comp_env_cofix ndef ar) bd (ar + 1) (cont_cofix ar)
  end = compile_lam env (comp_env_cofix ndef ar) (snd (decompose_Llam bd)) (ar + 1) (cont_cofix ar).
Proof. by case: bd. Qed.

Lemma compile_lam_cofix env cenv init defs sz cont :
  compile_lam env cenv (Lcofix init defs) sz cont =
  (set_max_stack_size sz ;;;
      let ndef := #|defs| in
      fv0 <- get_fv ;; max0 <- get_max ;;
      set_fv empty_fv ;;;
      lbl_types <- cofix_type_loop env ndef defs ;;
      lbl_bodies <- cofix_body_loop env ndef defs ;;
      fv <- get_fv ;; set_fv fv0 ;;; set_max max0 ;;;
      set_max_stack_size (sz + size fv + ndef + 2) ;;;
      compile_fv cenv (fv_rev fv) sz
        (Kclosurecofix (size fv) init lbl_types lbl_bodies :: cont)).
Proof. reflexivity. Qed.

(** Running the cofixpoint case, as [compile_lam_fix_inv]. *)
Lemma compile_lam_cofix_inv env cenv init defs sz cont st code st' :
  compile_lam env cenv (Lcofix init defs) sz cont st = (code, st') ->
  exists lts lbs s0 s01 s1 s2,
    cs_fv s0 = empty_fv /\ cs_funs s0 = cs_funs st /\ cs_lbl s0 = cs_lbl st /\
    cofix_type_loop env #|defs| defs s0 = (lts, s01) /\
    cofix_body_loop env #|defs| defs s01 = (lbs, s1) /\
    cs_fv s2 = cs_fv st /\ cs_funs s2 = cs_funs s1 /\ cs_lbl s2 = cs_lbl s1 /\
    compile_fv cenv (fv_rev (cs_fv s1)) sz
      (Kclosurecofix (size (cs_fv s1)) init lts lbs :: cont) s2 = (code, st').
Proof.
rw compile_lam_cofix /bind /get_fv /get_max /set_fv /set_max.
case Ea: (set_max_stack_size sz st) => [[] sa] /=.
case Ee: (cofix_type_loop env #|defs| defs _) => [lts se].
case Ef: (cofix_body_loop env #|defs| defs se) => [lbs sf] /=.
case Eg: (set_max_stack_size _ _) => [[] sg] H.
have [Fva [Fa La]] := set_max_stack_size_st _ _ _ Ea.
have [Fvg [Fg Lg]] := set_max_stack_size_st _ _ _ Eg.
do 6 eexists.
refine (conj _ (conj _ (conj _ (conj Ee (conj Ef (conj _ (conj _ (conj _ H)))))))).
all: by rw /= ?Fvg ?Fg ?Lg ?Fva ?Fa ?La.
Qed.

(** ** The parameters of a function ([add_param]) *)

Lemma add_param_eq n sz l : add_param n sz l = map (fun i => S i + sz) (seq 0 n) ++ l.
Proof.
elim: n l => [|n IH] l //.
by rw (_ : add_param (S n) sz l = add_param n sz ((S n + sz) :: l)) // IH seq_S map_app
  -app_assoc.
Qed.

Lemma length_add_param n sz l : #|add_param n sz l| = n + #|l|.
Proof. by rw add_param_eq length_app length_map length_seq. Qed.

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
    | exact: mono_pos_rel | exact: mono_pos_instance ].

Lemma mono_args_loop {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i args c :
  (forall a d c, In a args -> mono (comp a d c)) -> mono (args_loop comp base i args c).
Proof.
elim: args i c => [|a args IH] i c H /=; first exact: mono_ret.
apply: mono_bind => [|c']; first by apply: H; left.
by apply: IH => a' d c'' Ha; apply: H; right.
Qed.

Lemma mono_comp_app {A B} (cf : A -> nat -> bytecodes -> M bytecodes)
    (ca : B -> nat -> bytecodes -> M bytecodes) f args sz cont :
  (forall sz c, mono (cf f sz c)) -> (forall a, In a args -> forall sz c, mono (ca a sz c)) ->
  mono (comp_app cf ca f args sz cont).
Proof.
move=> Hf Ha; rw /comp_app; case: Nat.eqb; first exact: Hf.
case: is_tailcall => [k|]; last case: Nat.leb.
- apply: mono_bind => [|c]; first exact: Hf.
  by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' /Ha.
- apply: mono_bind => [|c]; first exact: Hf.
  by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' /Ha.
- apply: mono_bind => [|[lbl cont1]]; first exact: mono_label_code.
  apply: mono_bind => [|c]; first exact: Hf.
  apply: mono_bind => [|c']; last exact: mono_ret.
  by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c'' /Ha.
Qed.


Lemma mono_compile_instance r u sz cont : mono (compile_instance env r u sz cont).
Proof. by rw /compile_instance /compile_structured_constant; mono_tac. Qed.

Lemma mono_compile_sort_instance r u sz cont : mono (compile_sort_instance r u sz cont).
Proof. by rw /compile_sort_instance; mono_tac. Qed.

Lemma mono_compile_constant r kn u args sz cont :
  (forall a, In a args -> forall sz c, mono (a sz c)) ->
  mono (compile_constant env r kn u args sz cont).
Proof.
move=> Ha; rw /compile_constant; apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
apply: mono_comp_app => [sz' c|a [<-|/Ha] //]; first exact: mono_ret.
exact: mono_compile_instance.
Qed.

Lemma mono_compile_fv cenv l sz cont : mono (compile_fv cenv l sz cont).
Proof.
elim: l sz cont => [|[i|] [|fv l] IH] sz cont /=; first exact: mono_ret.
all: first [by rw /compile_fv_elem; mono_tac
           |by apply: mono_bind => [|c]; [exact: IH|rw /compile_fv_elem; mono_tac]].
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

Lemma mono_fix_type_loop defs :
  (forall d, In d defs -> forall cenv sz cont, mono (compile_lam env cenv (lf_type d) sz cont)) ->
  mono (fix_type_loop env defs).
Proof.
elim: defs => [|[rk ty bd] defs IH] H /=; first exact: mono_ret.
apply: mono_bind => [|_]; first exact: mono_set_max.
apply: mono_bind => [|fcode]; first exact: (H (mk_lfixdef rk ty bd) (or_introl erefl)).
apply: mono_bind => [|mx]; first exact: mono_get_max.
apply: mono_bind => [|[lbl fc]]; first exact: mono_label_code.
apply: mono_bind => [|_]; first exact: mono_push_fun.
apply: mono_bind => [|lbls]; last exact: mono_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma mono_fix_body_loop ndef defs :
  (forall d, In d defs -> forall cenv sz cont,
     mono (compile_lam env cenv (snd (decompose_Llam (lf_body d))) sz cont)) ->
  mono (fix_body_loop env ndef defs).
Proof.
elim: defs => [|[rk ty bd] defs IH] H /=; first exact: mono_ret.
have Hb := H (mk_lfixdef rk ty bd) (or_introl erefl); rw /= in Hb.
apply: mono_bind => [|_]; first exact: mono_set_max.
apply: mono_bind => [|c1].
  by case: bd Hb {H} => [?|? ?|? ?|?|? ?|? ? ? ?|?|? ?|? ?|? ? ?|?|? ?|? ?|? ?|? ?|?|? ? ?|? ?|? ? ? ?] Hb; exact: Hb.
apply: mono_bind => [|mx]; first exact: mono_get_max.
apply: mono_bind => [|lbl]; first exact: mono_new_label.
apply: mono_bind => [|_]; first exact: mono_push_fun.
apply: mono_bind => [|lbls]; last exact: mono_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma mono_cofix_type_loop ndef defs :
  (forall d, In d defs -> forall cenv sz cont, mono (compile_lam env cenv d.1 sz cont)) ->
  mono (cofix_type_loop env ndef defs).
Proof.
elim: defs => [|[ty bd] defs IH] H /=; first exact: mono_ret.
apply: mono_bind => [|_]; first exact: mono_set_max.
apply: mono_bind => [|fcode]; first exact: (H (ty, bd) (or_introl erefl)).
apply: mono_bind => [|mx]; first exact: mono_get_max.
apply: mono_bind => [|[lbl fc]]; first exact: mono_label_code.
apply: mono_bind => [|_]; first exact: mono_push_fun.
apply: mono_bind => [|lbls]; last exact: mono_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma mono_cofix_body_loop ndef defs :
  (forall d, In d defs -> forall cenv sz cont,
     mono (compile_lam env cenv (snd (decompose_Llam d.2)) sz cont)) ->
  mono (cofix_body_loop env ndef defs).
Proof.
elim: defs => [|[ty bd] defs IH] H /=; first exact: mono_ret.
have Hb := H (ty, bd) (or_introl erefl); rw /= in Hb.
apply: mono_bind => [|_]; first exact: mono_set_max.
apply: mono_bind => [|lbl]; first exact: mono_new_label.
apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
apply: mono_bind => [|c1]; first by rw cofix_body_match; exact: Hb.
apply: mono_bind => [|mx]; first exact: mono_get_max.
apply: mono_bind => [|_]; first exact: mono_push_fun.
apply: mono_bind => [|lbls]; last exact: mono_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma compile_lam_mono r t sz cont : mono (compile_lam env r t sz cont).
Proof.
elim/lambda_ind_decompose: t r sz cont.
- by move=> n r sz cont /=; mono_tac.
- move=> ids b IH r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|lbl]; first exact: mono_new_label.
  apply: mono_bind => [|[[cf fv] mx]]; first by apply: mono_in_new_function; exact: IH.
  by apply: mono_bind => [|_]; [exact: mono_push_fun|exact: mono_compile_fv].
- move=> f args IHf IHargs r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  case: const_head => [[kn u]|].
    apply: mono_compile_constant => a /in_map_iff [a' [<- Ha']] sz' c.
    by move: IHargs => /Forall_forall /(_ a' Ha').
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
- move=> s r sz cont /=; rw /compile_structured_constant; mono_tac.
  apply: mono_comp_app => *; [rw /compile_structured_constant; mono_tac|exact: mono_compile_sort_instance].
- move=> ind uind r sz cont /=; rw /compile_structured_constant; mono_tac.
  apply: mono_comp_app => *; [rw /compile_structured_constant; mono_tac|exact: mono_compile_instance].
- move=> d c IHd IHc r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|c1]; first exact: IHd.
  exact: IHc.
- move=> na d b IHd IHb r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|cb]; first exact: IHb.
  exact: IHd.
- by move=> c r sz cont /=; rw /compile_structured_constant; mono_tac.
- move=> init defs /Forall_forall IH r sz cont st x st'.
  move=> /compile_lam_fix_inv [lts [lbs [s0 [s01 [s1 [s2 [F0 [Fu0 [L0 [Et [Eb [F2 [Fu2 [L2 Ec]]]]]]]]]]]]]] Hok.
  have Hok0 : fv_ok s0 by rw /fv_ok F0.
  have [Le1 Hok01] := mono_fix_type_loop defs
    (fun d Hd => proj1 (IH d Hd)) _ _ _ Et Hok0.
  have [Le2 Hok1] := mono_fix_body_loop #|defs| defs
    (fun d Hd => proj2 (proj2 (IH d Hd))) _ _ _ Eb Hok01.
  have Hok2 : fv_ok s2 by rw /fv_ok F2.
  have [Le3 Hok3] := mono_compile_fv _ _ _ _ _ _ _ Ec Hok2.
  split => //; apply: st_le_trans Le3.
  have [_ [[fs Efs] Ll]] := st_le_trans _ _ _ Le1 Le2.
  split; first by exists []; rw F2.
  by split; [exists fs; rw Fu2 Efs Fu0|lia].
- move=> p c IHc r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  exact: IHc.
- move=> init defs /Forall_forall IH r sz cont st x st'.
  move=> /compile_lam_cofix_inv [lts [lbs [s0 [s01 [s1 [s2 [F0 [Fu0 [L0 [Et [Eb [F2 [Fu2 [L2 Ec]]]]]]]]]]]]]] Hok.
  have Hok0 : fv_ok s0 by rw /fv_ok F0.
  have [Le1 Hok01] := mono_cofix_type_loop #|defs| defs
    (fun d Hd => proj1 (IH d Hd)) _ _ _ Et Hok0.
  have [Le2 Hok1] := mono_cofix_body_loop #|defs| defs
    (fun d Hd => proj2 (proj2 (IH d Hd))) _ _ _ Eb Hok01.
  have Hok2 : fv_ok s2 by rw /fv_ok F2.
  have [Le3 Hok3] := mono_compile_fv _ _ _ _ _ _ _ Ec Hok2.
  split => //; apply: st_le_trans Le3.
  have [_ [[fs Efs] Ll]] := st_le_trans _ _ _ Le1 Le2.
  split; first by exists []; rw F2.
  by split; [exists fs; rw Fu2 Efs Fu0|lia].
- move=> kn [|l u] r sz cont /=; first by mono_tac.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  exact: mono_compile_constant.
- by move=> i r sz cont /=; rw /compile_structured_constant; mono_tac.
- move=> kn op args IHargs r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' Ha;
     move: IHargs => /Forall_forall /(_ a Ha).
- move=> args def IHargs IHdef r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  case: as_value => [vs|].
  + apply: mono_bind => [|lbl]; first exact: mono_new_label.
    apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
    apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
    apply: mono_bind => [|c]; first by rw /compile_structured_constant; mono_tac.
    exact: IHdef.
  + apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
    apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
    apply: mono_bind => [|c]; last exact: IHdef.
    case: Nat.eqb; first exact: mono_ret.
    by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' Ha;
       move: IHargs => /Forall_forall /(_ a Ha).
- move=> kn u op args IHargs r sz cont /=.
  apply: mono_bind => [|_]; first exact: mono_set_max_stack_size.
  apply: mono_bind => [|[jump cont']]; first exact: mono_make_branch.
  apply: mono_bind => [|lbl]; first exact: mono_new_label.
  apply: mono_bind => [|cg].
    rw /compile_get_global; case: u => [|l u]; first by mono_tac.
    by apply: mono_compile_constant.
  case: args IHargs => [|p args] IHargs; first exact: mono_ret.
  apply: mono_bind => [|cp]; first by move: IHargs => /Forall_forall /(_ p (or_introl erefl)).
  apply: mono_bind => [|_]; first exact: mono_push_fun.
  by move=> st x st'; rw comp_args_loop; apply: mono_args_loop => a d c' Ha;
     move: IHargs => /Forall_forall /(_ a (or_intror Ha)).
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
elim: l sz cont st code st' => [|d [|fv l] IH] sz cont st code st' /=.
- by case=> <- _; exists [].
- move=> H; apply bind_inv in H as [? [st1 [_ H]]].
  by case: d H => [i|] H; apply bind_inv in H as [k [st2 [_ [= <- _]]]]; exists [k].
- move=> H; apply bind_inv in H as [c [st1 [E H]]]; have [Y Ec] := IH _ _ _ _ _ E; subst c.
  by case: d H => [i|] H; apply bind_inv in H as [k [st2 [_ [= <- _]]]];
    exists (k :: Kpush :: Y).
Qed.

Lemma args_loop_sfx {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i args c st code st' :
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
set Q := _ \/ _.
(* no [Kreturn] found: a branch *)
have Hb : make_branch_2 lbl 0 cont [] st = ((br, cont1), st') -> Q.
  by rw {}/Q; case: lbl => [l|] [<- <- _]; right; eexists; split => //; [left|right].
elim: c n => [|i c IH] n //; case: i; try by move=> *; apply: Hb.
- by move=> l; exact: IH.
- by move=> m; exact: IH.
- by rw /Q => m [<- <- _]; left; exists (n + m).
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
elim: c n => [|i c IH] n /=; first by case: lbl.
case: i => //=; try by case: (lbl).
- by move=> _ /IH.
- by move=> m /IH [k' [-> ->]]; exists (m + k'); split => //; lia.
- by move=> m [<- _ _]; exists m.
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

Lemma comp_app_sfx {A B} (cf : A -> nat -> bytecodes -> M bytecodes)
    (ca : B -> nat -> bytecodes -> M bytecodes) f args sz cont st code st' :
  (forall sz c st code st', cf f sz c st = (code, st') -> sfx c code) ->
  (forall a d c st code st', In a args -> ca a d c st = (code, st') -> sfx c code) ->
  comp_app cf ca f args sz cont st = (code, st') -> sfx cont code.
Proof.
move=> IHf Ha.
rw /comp_app; case: (#|args| =? 0) => H; first exact: IHf H.
case: (is_tailcall cont) H => [k|] H.
  binv H; rw comp_args_loop in H.
  apply: sfx_comp (args_loop_sfx _ _ _ _ _ _ _ _ Ha H) _.
  apply: sfx_comp (sfx_cons _ _) _.
  exact: sfx_comp (IHf _ _ _ _ _ E) (sfx_cons_dd _ _).
case: (#|args| <=? 4) H => H.
  binv H; rw comp_args_loop in H.
  apply: sfx_comp (args_loop_sfx _ _ _ _ _ _ _ _ Ha H) _.
  apply: sfx_comp (sfx_cons _ _) _.
  exact: sfx_comp (IHf _ _ _ _ _ E) (sfx_cons _ _).
binv H; binv H; binv H; move: H => [= <- _]; rw comp_args_loop in E1.
apply: sfx_comp (sfx_cons _ _) _.
apply: sfx_comp (args_loop_sfx _ _ _ _ _ _ _ _ Ha E1) _.
apply: sfx_comp (sfx_cons _ _) _.
apply: sfx_comp (IHf _ _ _ _ _ E0) _.
exact: sfx_comp (sfx_cons _ _) (label_code_sfx' _ _ _ _ _ E).
Qed.

Lemma pos_instance_code r sz cont st code st' :
  (k <- pos_instance r sz ;; ret (k :: cont)) st = (code, st') -> exists k, code = k :: cont.
Proof. by move=> H; binv H; move: H => [= <- _]; eexists. Qed.

Lemma compile_instance_sfx r u sz cont st code st' :
  compile_instance env r u sz cont st = (code, st') -> sfx cont code.
Proof.
rw /compile_instance => H; binv H; case: is_toplevel_inst H => H.
  by have [k ->] := pos_instance_code _ _ _ _ _ _ H; exact: sfx_cons.
case: is_closed_inst H => H.
  by rw /compile_structured_constant in H; binv H; move: H => [= <- _]; exact: sfx_cons.
have [k ->] := pos_instance_code _ _ _ _ _ _ H; exact: (sfx_app [_; _]).
Qed.

Lemma compile_sort_instance_sfx r u sz cont st code st' :
  compile_sort_instance r u sz cont st = (code, st') -> sfx cont code.
Proof.
rw /compile_sort_instance => H; binv H.
by have [k ->] := pos_instance_code _ _ _ _ _ _ H; exact: sfx_cons.
Qed.

Lemma compile_constant_sfx r kn u args sz cont st code st' :
  (forall a d c st code st', In a args -> a d c st = (code, st') -> sfx c code) ->
  compile_constant env r kn u args sz cont st = (code, st') -> sfx cont code.
Proof.
move=> Ha; rw /compile_constant => H; binv H.
apply: comp_app_sfx H; first by move=> ? c ? ? ? [<- _]; exact: sfx_cons.
move=> a d c st1 code1 st1' [<-|Hin]; first exact: compile_instance_sfx.
exact: Ha.
Qed.

(** The array cases of [compile_lam_sfx]. *)
(* lot D *)
Lemma compile_lam_sfx_parray args def :
  Forall (fun t => forall r sz cont st code st',
    compile_lam env r t sz cont st = (code, st') -> sfx cont code) args ->
  (forall r sz cont st code st',
    compile_lam env r def sz cont st = (code, st') -> sfx cont code) ->
  forall r sz cont st code st',
    compile_lam env r (Lparray args def) sz cont st = (code, st') -> sfx cont code.
Proof.
move=> /Forall_forall IHargs IHdef r sz cont st code st' /= H; binv H.
case: as_value H => [vs|] H.
- binv H; binv H; binv H; binv H.
  apply: sfx_comp (IHdef _ _ _ _ _ _ H) _.
  apply: sfx_comp (sfx_cons _ _) _.
  rw /compile_structured_constant in E3; binv E3; move: E3 => [= <- _].
  exact: (sfx_app [_; _; _; _; _]).
- binv H; binv H; binv H.
  apply: sfx_comp (IHdef _ _ _ _ _ _ H) _.
  apply: sfx_comp (sfx_cons _ _) _.
  apply: sfx_comp _ (sfx_app [_; _; _] _).
  case: (_ =? 0) E2 => E2; first by move: E2 => [= <- _]; exact: sfx_refl.
  rw comp_args_loop in E2; apply: args_loop_sfx _ _ _ _ _ _ _ _ _ E2 => a d c t0 cd t1 Ha.
  exact: IHargs a Ha r d c t0 cd t1.
Qed.

(* lot D *)
Lemma compile_lam_sfx_camlprim kn u op args :
  Forall (fun t => forall r sz cont st code st',
    compile_lam env r t sz cont st = (code, st') -> sfx cont code) args ->
  forall r sz cont st code st',
    compile_lam env r (Lcamlprim kn u op args) sz cont st = (code, st') -> sfx cont code.
Proof.
move=> /Forall_forall IHargs r sz cont st code st' /= H; binv H; binv H.
have Hc : sfx cont l.
  case: (make_branch_spec _ _ _ _ _ E0) => [[k [_ [-> _]]]|[lb [c' [_ [-> [<-|->]]]]]];
    [exact: sfx_refl|exact: sfx_refl|exact: sfx_cons].
binv H; binv H.
case: args IHargs H => [|p args] IHargs H; first by move: H => [= <- _].
binv H; binv H.
apply: sfx_comp _ Hc; apply: sfx_comp _ (sfx_cons _ _).
rw comp_args_loop in H; apply: args_loop_sfx _ _ _ _ _ _ _ _ _ H => a d c t0 cd t1 Ha.
exact: IHargs a (or_intror Ha) r d c t0 cd t1.
Qed.

(** The code ends with the continuation (up to dead code). *)
Lemma compile_lam_sfx r t sz cont st code st' :
  compile_lam env r t sz cont st = (code, st') -> sfx cont code.
Proof.
elim/lambda_ind_decompose: t r sz cont st code st'.
- move=> n r sz cont st code st' /= H; binv H; binv H.
  by move: H => [= <- _]; exact: sfx_cons.
- move=> ids b _ r sz cont st code st' /= H; do 4 binv H.
  have [Y ->] := compile_fv_sfx _ _ _ _ _ _ _ H.
  exact: sfx_comp (sfx_app Y _) (sfx_cons _ _).
- move=> f args IHf /Forall_forall IHargs r sz cont st code st' /= H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> sfx c code.
    by move=> a d c0 t0 cd t1 Ha; exact: IHargs a Ha r d c0 t0 cd t1.
  case: const_head H => [[kn u]|] H.
    apply: compile_constant_sfx H => a d c st1 code1 st1' /in_map_iff [a' [<- Ha']].
    exact: Ha.
  exact: comp_app_sfx (IHf _) Ha H.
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
- move=> s r sz cont st code st' /= H; binv H; case: closed_sort H => H.
    by rw /compile_structured_constant in H; binv H; move: H => [= <- _]; exact: sfx_cons.
  apply: comp_app_sfx H => [? ? ? ? ? H|? ? ? ? ? ? _]; last exact: compile_sort_instance_sfx.
  by rw /compile_structured_constant in H; binv H; move: H => [= <- _]; exact: sfx_cons.
- move=> ind [|l u] r sz cont st code st' /= H; binv H.
    by rw /compile_structured_constant in H; binv H; move: H => [= <- _]; exact: sfx_cons.
  apply: comp_app_sfx H => [? ? ? ? ? H|? ? ? ? ? ? _]; last exact: compile_instance_sfx.
  by rw /compile_structured_constant in H; binv H; move: H => [= <- _]; exact: sfx_cons.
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
- move=> init defs _ r sz cont st code st'.
  move=> /compile_lam_fix_inv [lts [lbs [s0 [s01 [s1 [s2 [_ [_ [_ [_ [_ [_ [_ [_ Ec]]]]]]]]]]]]]].
  have [Y ->] := compile_fv_sfx _ _ _ _ _ _ _ Ec.
  exact: sfx_comp (sfx_app Y _) (sfx_cons _ _).
- move=> p c IHc r sz cont st code st' /= H; binv H.
  exact: sfx_comp (IHc _ _ _ _ _ _ H) (sfx_cons _ _).
- move=> init defs _ r sz cont st code st'.
  move=> /compile_lam_cofix_inv [lts [lbs [s0 [s01 [s1 [s2 [_ [_ [_ [_ [_ [_ [_ [_ Ec]]]]]]]]]]]]]].
  have [Y ->] := compile_fv_sfx _ _ _ _ _ _ _ Ec.
  exact: sfx_comp (sfx_app Y _) (sfx_cons _ _).
- move=> kn [|l u] r sz cont st code st' /= H; binv H; first by move: H => [= <- _]; exact: sfx_cons.
  by apply: compile_constant_sfx H.
- move=> i r sz cont st code st' /= H; rw /compile_structured_constant in H.
  by binv H; binv H; move: H => [= <- _]; exact: sfx_cons.
- move=> kn op args /Forall_forall IHargs r sz cont st code st' /= H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> sfx c code.
    by move=> a d c0 t0 cd t1 Ha; exact: IHargs a Ha r d c0 t0 cd t1.
  apply: sfx_comp _ (sfx_cons _ _).
  rw comp_args_loop in H; exact: args_loop_sfx _ _ _ _ _ _ _ _ Ha H.
- exact: compile_lam_sfx_parray.
- exact: compile_lam_sfx_camlprim.
Qed.

(** Free variables of a function body are in its scope. *)
(** A free variable in scope: a variable in [1, B], or the current
    instance when [U] holds. *)
Definition fv_in (U : bool) (B : nat) (d : fv_elem) : Prop :=
  match d with FVrel j => 1 <= j <= B | FVuniv => U end.

(** Code compiled in [Bound] mode may take the current instance as a free
    variable, except at the top level of a polymorphic body, where it is
    a stack slot. *)
Definition isB (md : uinstance) : bool := if md is Bound _ then true else false.

Definition univ_ok (md : uinstance) (r : comp_env) (U : bool) : bool :=
  if md is Bound _ then toplevel_univs r || U else true.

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

Definition Pfv (U : bool) (B : nat) (e : vm_env) : Prop := Forall (fv_in U B) (fv_rev e).

(** The variables of a function body are numbered: the stack variables
    ([nb_stack]), then the functions of its block of fixpoints
    ([pos_rec]), then its free variables, in [1, B]. *)
Lemma pos_rel_pres i r sz U B :
  1 <= i <= nb_stack r + (#|pos_rec r| + B) -> pres (Pfv U B) (pos_rel i r sz).
Proof.
move=> Hi st a st'; rw /pos_rel; case: (Nat.leb_spec i (nb_stack r)) => Hle.
  by move=> [_ <-].
case: (Nat.leb_spec (i - nb_stack r) #|pos_rec r|) => Hle'.
  by move=> [_ <-].
rw /bind /get_fv /=; case: find_at => [p [_ <-]|[_ <-]] // H.
by constructor => //=; lia.
Qed.

Lemma pos_instance_pres r sz U B : toplevel_univs r || U -> pres (Pfv U B) (pos_instance r sz).
Proof.
move=> HU st a st'; rw /pos_instance; case Et: toplevel_univs; first by move=> [_ <-].
rw Et /= in HU; rw /bind /get_fv /=; case: find_at => [p [_ <-]|[_ <-]] // H.
by constructor.
Qed.

Lemma compile_fv_pres r l sz cont U U' B :
  Forall (fv_in U' (nb_stack r + (#|pos_rec r| + B))) l -> (U' -> toplevel_univs r || U) ->
  pres (Pfv U B) (compile_fv r l sz cont).
Proof.
move=> Hl HU; elim: l sz cont Hl => [|[i|] [|fv l] IH] sz cont /=;
  first by move=> _; apply: pres_keep; exact: keep_ret.
all: move=> /Forall_cons_iff [Hi Hl].
- apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  rw /compile_fv_elem; apply: pres_bind => [|k]; first exact: pos_rel_pres.
  by apply: pres_keep; exact: keep_ret.
- apply: pres_bind => [|c]; first exact: IH.
  rw /compile_fv_elem; apply: pres_bind => [|k]; first exact: pos_rel_pres.
  by apply: pres_keep; exact: keep_ret.
- apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  rw /compile_fv_elem; apply: pres_bind => [|k]; first by apply: pos_instance_pres; exact: HU.
  by apply: pres_keep; exact: keep_ret.
- apply: pres_bind => [|c]; first exact: IH.
  rw /compile_fv_elem; apply: pres_bind => [|k]; first by apply: pos_instance_pres; exact: HU.
  by apply: pres_keep; exact: keep_ret.
Qed.

Lemma pres_args_loop Q {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i args c :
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

Lemma pres_fix_type_loop Q defs :
  (forall d, In d defs -> pres Q (compile_lam env comp_env_fix_type (lf_type d) 0 [Kstop])) ->
  pres Q (fix_type_loop env defs).
Proof.
elim: defs => [|[rk ty bd] defs IH] H /=; first by apply: pres_keep; exact: keep_ret.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max.
apply: pres_bind => [|fcode]; first exact: (H (mk_lfixdef rk ty bd) (or_introl erefl)).
apply: pres_bind => [|mx]; first by apply: pres_keep; exact: keep_get_max.
apply: pres_bind => [|[lbl fc]]; first by apply: pres_keep; exact: keep_label_code.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_push_fun.
apply: pres_bind => [|lbls]; last by apply: pres_keep; exact: keep_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma pres_fix_body_loop Q ndef defs :
  (forall d, In d defs -> exists ids b, decompose_Llam (lf_body d) = (ids, b) /\
     pres Q (compile_lam env (comp_env_fix ndef #|ids|) b #|ids| [Kreturn #|ids|])) ->
  pres Q (fix_body_loop env ndef defs).
Proof.
elim: defs => [|[rk ty bd] defs IH] H /=; first by apply: pres_keep; exact: keep_ret.
have [ids [b [/= Ebd Hb]]] := H (mk_lfixdef rk ty bd) (or_introl erefl).
rw fix_body_match Ebd /=.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max.
apply: pres_bind => [|c1]; first exact: Hb.
apply: pres_bind => [|mx]; first by apply: pres_keep; exact: keep_get_max.
apply: pres_bind => [|lbl]; first by apply: pres_keep; exact: keep_new_label.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_push_fun.
apply: pres_bind => [|lbls]; last by apply: pres_keep; exact: keep_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma pres_cofix_type_loop Q ndef defs :
  (forall d, In d defs -> pres Q (compile_lam env (comp_env_cofix_type ndef) d.1 0 [Kstop])) ->
  pres Q (cofix_type_loop env ndef defs).
Proof.
elim: defs => [|[ty bd] defs IH] H /=; first by apply: pres_keep; exact: keep_ret.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max.
apply: pres_bind => [|fcode]; first exact: (H (ty, bd) (or_introl erefl)).
apply: pres_bind => [|mx]; first by apply: pres_keep; exact: keep_get_max.
apply: pres_bind => [|[lbl fc]]; first by apply: pres_keep; exact: keep_label_code.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_push_fun.
apply: pres_bind => [|lbls]; last by apply: pres_keep; exact: keep_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma pres_cofix_body_loop Q ndef defs :
  (forall d, In d defs -> exists ids b, decompose_Llam d.2 = (ids, b) /\
     pres Q (compile_lam env (comp_env_cofix ndef #|ids|) b (#|ids| + 1) (cont_cofix #|ids|))) ->
  pres Q (cofix_body_loop env ndef defs).
Proof.
elim: defs => [|[ty bd] defs IH] H /=; first by apply: pres_keep; exact: keep_ret.
have [ids [b [/= Ebd Hb]]] := H (ty, bd) (or_introl erefl).
rw cofix_body_match Ebd /=.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max.
apply: pres_bind => [|lbl]; first by apply: pres_keep; exact: keep_new_label.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
apply: pres_bind => [|c1]; first exact: Hb.
apply: pres_bind => [|mx]; first by apply: pres_keep; exact: keep_get_max.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_push_fun.
apply: pres_bind => [|lbls]; last by apply: pres_keep; exact: keep_ret.
by apply: IH => d Hd; apply: H; right.
Qed.

Lemma pres_comp_app Q {A B'} (cf : A -> nat -> bytecodes -> M bytecodes)
    (ca : B' -> nat -> bytecodes -> M bytecodes) f args sz cont :
  (forall d c, pres Q (cf f d c)) -> (forall a d c, In a args -> pres Q (ca a d c)) ->
  pres Q (comp_app cf ca f args sz cont).
Proof.
move=> Hf Ha; rw /comp_app; case: Nat.eqb; first exact: Hf.
case: is_tailcall => [k|].
  apply: pres_bind => [|c]; first exact: Hf.
  by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
case: Nat.leb.
  apply: pres_bind => [|c]; first exact: Hf.
  by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
apply: pres_bind => [|[lbl cont1]]; first by apply: pres_keep; exact: keep_label_code.
apply: pres_bind => [|c]; first exact: Hf.
apply: pres_bind => [|c']; last by apply: pres_keep; exact: keep_ret.
by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
Qed.

Lemma pres_compile_instance r u sz cont U B :
  (toplevel_univs r || U) \/ (u <> [] /\ ge_univ env = Global) ->
  pres (Pfv U B) (compile_instance env r u sz cont).
Proof.
move=> [HU|[Hu Hg]]; rw /compile_instance.
2: { rw Hg /=.
     apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
     by rw /compile_structured_constant; apply: pres_keep; keep_tac. }
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
case: is_toplevel_inst; last case: is_closed_inst.
- apply: pres_bind => [|k]; first exact: pos_instance_pres.
  by apply: pres_keep; exact: keep_ret.
- by rw /compile_structured_constant; apply: pres_keep; keep_tac.
- apply: pres_bind => [|k]; first exact: pos_instance_pres.
  by apply: pres_keep; exact: keep_ret.
Qed.

Lemma pres_compile_constant r kn u args sz cont U B :
  (toplevel_univs r || U) \/ (u <> [] /\ ge_univ env = Global) -> (forall a d c, In a args -> pres (Pfv U B) (a d c)) ->
  pres (Pfv U B) (compile_constant env r kn u args sz cont).
Proof.
move=> HU Ha; rw /compile_constant.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
apply: pres_comp_app => [d c|a d c /= [<-|Hin]]; first by apply: pres_keep; exact: keep_ret.
- exact: pres_compile_instance.
- exact: Ha.
Qed.

Lemma const_head_some f kn u : const_head f = Some (kn, u) -> f = Lconst kn u /\ u <> [].
Proof. by case: f => //= kn' [|l u'] // [<- <-]. Qed.

(** The slot of the instance in the scope of code of mode [md]. *)
Definition inst_slot (md : uinstance) : nat := if md is Bound _ then 1 else 0.

Lemma wf_rel_slot md i n :
  ((if md is Bound _ then S i else i) <? n + inst_slot md) -> i < n.
Proof. by case: md => [|?] /Nat.ltb_lt /=; lia. Qed.

(** The array cases of [compile_lam_pres_slot]. *)
(* lot D *)
Lemma compile_lam_pres_slot_parray {md} :
  (md = Global -> ge_univ env = Global) ->
  forall args def,
  Forall (fun t => forall r sz cont U B, wf_lamM md (nb_stack r + (#|pos_rec r| + B) + inst_slot md) t -> univ_ok md r U -> pres (Pfv U B) (compile_lam env r t sz cont)) args ->
  (forall r sz cont U B, wf_lamM md (nb_stack r + (#|pos_rec r| + B) + inst_slot md) def -> univ_ok md r U -> pres (Pfv U B) (compile_lam env r def sz cont)) ->
  forall r sz cont U B, wf_lamM md (nb_stack r + (#|pos_rec r| + B) + inst_slot md) (Lparray args def) -> univ_ok md r U -> pres (Pfv U B) (compile_lam env r (Lparray args def) sz cont).
Proof.
move=> HE args def /Forall_forall IHargs IHdef r sz cont U B /= /andP [/forallb_forall Hargs Hdef] HU.
have Ha : forall a d c, In a args -> pres (Pfv U B) (compile_lam env r a d c).
  by move=> a d c Ha; apply: IHargs => //; exact: Hargs.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
case: as_value => [vs|].
- apply: pres_bind => [|lbl]; first by apply: pres_keep; exact: keep_new_label.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|c]; first by rw /compile_structured_constant; apply: pres_keep; keep_tac.
  exact: IHdef.
- apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|c]; last exact: IHdef.
  case: Nat.eqb; first by apply: pres_keep; exact: keep_ret.
  by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
Qed.

(* lot D *)
Lemma compile_lam_pres_slot_camlprim {md} :
  (md = Global -> ge_univ env = Global) ->
  forall kn u op args,
  Forall (fun t => forall r sz cont U B, wf_lamM md (nb_stack r + (#|pos_rec r| + B) + inst_slot md) t -> univ_ok md r U -> pres (Pfv U B) (compile_lam env r t sz cont)) args ->
  forall r sz cont U B, wf_lamM md (nb_stack r + (#|pos_rec r| + B) + inst_slot md) (Lcamlprim kn u op args) -> univ_ok md r U -> pres (Pfv U B) (compile_lam env r (Lcamlprim kn u op args) sz cont).
Proof.
move=> HE kn u op args /Forall_forall IHargs r sz cont U B /= /andP [/andP [_ /forallb_forall Hargs] _] HU.
have Ha : forall a d c, In a args -> pres (Pfv U B) (compile_lam env r a d c).
  by move=> a d c Ha; apply: IHargs => //; exact: Hargs.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
apply: pres_bind => [|[jump cont']]; first by apply: pres_keep; exact: keep_make_branch.
apply: pres_bind => [|lbl]; first by apply: pres_keep; exact: keep_new_label.
apply: pres_bind => [|cg].
  rw /compile_get_global; case: u => [|l u]; first by apply: pres_keep; keep_tac.
  by apply: pres_compile_constant => //; destruct md; [right; split => //; exact: HE|left].
case: args Ha {IHargs Hargs} => [|p args] Ha; first by apply: pres_keep; exact: keep_ret.
apply: pres_bind => [|cp]; first by apply: Ha; left.
apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_push_fun.
by move=> st x st'; rw comp_args_loop; apply: pres_args_loop => a d c Hin; apply: Ha; right.
Qed.

(** The free variables of compiled code are in scope (the table is
    extended with variables in [1, B], and with the current instance
    when [U] allows it, [univ_ok]). *)
Lemma compile_lam_pres_slot {md} r t sz cont U B :
  (md = Global -> ge_univ env = Global) ->
  wf_lamM md (nb_stack r + (#|pos_rec r| + B) + inst_slot md) t -> univ_ok md r U ->
  pres (Pfv U B) (compile_lam env r t sz cont).
Proof.
move=> HE.
have HUf : forall n, univ_ok md (comp_env_fun n) (isB md) by destruct md.
have HUx : forall n m, univ_ok md (comp_env_fix n m) (isB md) by destruct md.
have HUt : univ_ok md comp_env_fix_type (isB md) by destruct md.
have HUc : forall n m, univ_ok md (comp_env_cofix n m) (isB md) by destruct md.
have HUct : forall n, univ_ok md (comp_env_cofix_type n) (isB md) by destruct md.
have HUo : forall r U, univ_ok md r U -> isB md -> toplevel_univs r || U.
  by move=> r0 U0; destruct md.
elim/lambda_ind_decompose: t r sz cont U B.
- move=> n r sz cont U B /= /wf_rel_slot Hn _.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|k]; first by apply: pos_rel_pres; lia.
  by apply: pres_keep; exact: keep_ret.
- move=> ids b IH r sz cont U B /= /andP [_ Hwf] HU.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|lbl]; first by apply: pres_keep; exact: keep_new_label.
  apply: pres_bind_inv => [|st0 [[cf fv] mx] st1 Ein]; first by apply: pres_keep; exact: keep_in_new_function.
  have [s0 [s1 [Em [E0 E1]]]] := in_new_function_inv _ _ _ _ _ _ Ein.
  have Hfv : Pfv (isB md) (nb_stack r + (#|pos_rec r| + B)) fv.
    rw -E1; apply: (IH (comp_env_fun #|ids|) #|ids| [Kreturn #|ids|]
                      (isB md) (nb_stack r + (#|pos_rec r| + B)) _ (HUf _) _ _ _ Em).
      by move: Hwf; congr (wf_lamM _ _ _ = true); rw /=; lia.
    by rw E0.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_push_fun.
  by apply: (compile_fv_pres _ _ _ _ _ (isB md)); [exact: Hfv|exact: HUo].
- move=> f args IHf /Forall_forall IHargs r sz cont U B /= /andP [/andP [_ Hf]] /forallb_forall Hargs HU.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  have Ha : forall a d c, In a args -> pres (Pfv U B) (compile_lam env r a d c).
    by move=> a d c Ha; apply: IHargs => //; exact: Hargs.
  case Eh: (const_head f) => [[kn u]|].
    have [Ef Hu] := const_head_some _ _ _ Eh; subst f.
    have HU' : (toplevel_univs r || U) \/ (u <> [] /\ ge_univ env = Global).
      by destruct md; [right; split => //; exact: HE|left].
    apply: pres_compile_constant => // a d c /in_map_iff [a0 [<- Hin]].
    by apply: IHargs => //; exact: Hargs.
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
- move=> tag r sz cont U B _ _ /=; rw /compile_structured_constant.
  by apply: pres_keep; keep_tac.
- move=> tag args /Forall_forall IHargs r sz cont U B /= /andP [_ /forallb_forall Hargs] HU.
  have Ha : forall a d c, In a args -> pres (Pfv U B) (compile_lam env r a d c).
    by move=> a d c Ha; apply: IHargs => //; exact: Hargs.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|c]; first by apply: pres_keep; exact: keep_code_makeblock.
  case: Nat.eqb; first by apply: pres_keep; exact: keep_ret.
  by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
- move=> ci pt sc brs IHpt IHsc /Forall_forall IHc /Forall_forall IHb r sz cont U B Hwf HU.
  rw compile_lam_case; simpl in Hwf.
  move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [Hsc _] _] /forallb_forall Hc] /forallb_forall Hb] Hpt] _].
  have {}Hsc : forall sz cont, pres (Pfv U B) (compile_lam env r sc sz cont).
    by move=> sz' cont'; exact: IHsc.
  have {}Hpt : forall sz cont, pres (Pfv U B) (compile_lam env r pt sz cont).
    by move=> sz' cont'; exact: IHpt.
  have {}Hc : forall sz' branch c, pres (Pfv U B) (const_loop env r sz' branch c (constant_branches brs)).
    move=> sz' branch c; apply: pres_const_loop => b Hb' cont'.
    by apply: IHc => //; exact: Hc.
  have {}Hb : forall sz' branch le lb c,
      pres (Pfv U B) (block_loop env r sz' branch le lb c 0 (nonconstant_branches brs)).
    move=> sz' branch le lb c; apply: pres_block_loop => ids b Hb' cont'.
    apply: (IHb (ids, b)) => //=.
    have := Hb _ Hb'; rw /=; congr (wf_lamM _ _ _ = true); rw /=; lia.
  repeat first
    [ progress cbv beta iota zeta
    | apply: pres_bind; [|move=> ?]
    | match goal with |- pres _ (match ?x with _ => _ end) => destruct x end
    | exact: Hsc | exact: Hpt | exact: Hc | exact: Hb
    | (apply: pres_keep; exact: keep_alloc_labels)
    | (apply: pres_keep; keep_tac; fail) ].
- move=> s r sz cont U B /= Hs HU.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  destruct md as [|nu].
    by rw (HE erefl) /compile_structured_constant; apply: pres_keep; keep_tac.
  case: closed_sort; first by rw /compile_structured_constant; apply: pres_keep; keep_tac.
  apply: pres_comp_app => [d c|[] d c _].
    by rw /compile_structured_constant; apply: pres_keep; keep_tac.
  rw /compile_sort_instance.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|k]; first exact: pos_instance_pres.
  by apply: pres_keep; exact: keep_ret.
- move=> ind [|l u] r sz cont U B /= Hu HU.
    by rw /compile_structured_constant; apply: pres_keep; keep_tac.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_comp_app => [d c|a d c /= [<-|//]].
  + by rw /compile_structured_constant; apply: pres_keep; keep_tac.
  + by apply: pres_compile_instance => //; destruct md; [right; split => //; exact: HE|left].
- move=> d c IHd IHc r sz cont U B /= /andP [Hd Hc] HU.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|c1]; first exact: IHd.
  exact: IHc.
- move=> na d b IHd IHb r sz cont U B /= /andP [Hd Hb] HU.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  apply: pres_bind => [|cb]; first exact: (IHb (push_local sz r)).
  exact: IHd.
- move=> c r sz cont U B _ _ /=; rw /compile_structured_constant.
  by apply: pres_keep; keep_tac.
- move=> init defs /Forall_forall IH r sz cont U B /= /andP [/andP [_ /forallb_forall Hdefs] _] HU st code st'.
  move=> /compile_lam_fix_inv [lts [lbs [s0 [s01 [s1 [s2 [F0 [_ [_ [Et [Eb [F2 [_ [_ Ec]]]]]]]]]]]]]] HB.
  set n := nb_stack r + (#|pos_rec r| + B).
  have HT : forall d, In d defs ->
      pres (Pfv (isB md) n) (compile_lam env comp_env_fix_type (lf_type d) 0 [Kstop]).
    move=> [rk ty bd] Hd; have := Hdefs _ Hd; have [/= IHt _] := IH _ Hd.
    by move=> /andP [Ht _]; apply: IHt.
  have HB' : forall d, In d defs -> exists ids b, decompose_Llam (lf_body d) = (ids, b) /\
      pres (Pfv (isB md) n) (compile_lam env (comp_env_fix #|defs| #|ids|) b #|ids| [Kreturn #|ids|]).
    move=> [rk ty bd] Hd; have [_ [_ /= IHb]] := IH _ Hd.
    have /= /andP [_ Hbd] := Hdefs _ Hd.
    case Ebd: (decompose_Llam bd) IHb => [ids b] /= IHb.
    exists ids, b; split => //; apply: IHb; last exact: HUx.
    rw /= length_map length_seq; move: (wf_lam_decompose _ _ _ _ Hbd Ebd).
    by congr (wf_lamM _ _ _ = true); rw /n; lia.
  have H0 : Pfv (isB md) n (cs_fv s0) by rw F0; constructor.
  have H1 := pres_fix_type_loop (Pfv (isB md) n) defs HT _ _ _ Et H0.
  have H2 := pres_fix_body_loop (Pfv (isB md) n) #|defs| defs HB' _ _ _ Eb H1.
  apply: (compile_fv_pres _ _ _ _ U (isB md) B _ _ _ _ _ Ec); [exact: H2|exact: HUo|by rw F2].
- move=> p c IHc r sz cont U B /= /andP [_ Hc] HU.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  exact: IHc.
- move=> init defs /Forall_forall IH r sz cont U B /= /andP [_ /forallb_forall Hdefs] HU st code st'.
  move=> /compile_lam_cofix_inv [lts [lbs [s0 [s01 [s1 [s2 [F0 [_ [_ [Et [Eb [F2 [_ [_ Ec]]]]]]]]]]]]]] HB.
  set n := nb_stack r + (#|pos_rec r| + B).
  have HT : forall d, In d defs ->
      pres (Pfv (isB md) n) (compile_lam env (comp_env_cofix_type #|defs|) d.1 0 [Kstop]).
    move=> [ty bd] Hd; have := Hdefs _ Hd; have [/= IHt _] := IH _ Hd.
    by move=> /andP [Ht _]; apply: IHt.
  have HB' : forall d, In d defs -> exists ids b, decompose_Llam d.2 = (ids, b) /\
      pres (Pfv (isB md) n) (compile_lam env (comp_env_cofix #|defs| #|ids|) b (#|ids| + 1)
                      (cont_cofix #|ids|)).
    move=> [ty bd] Hd; have [_ [_ /= IHb]] := IH _ Hd.
    have /= /andP [_ Hbd] := Hdefs _ Hd.
    case Ebd: (decompose_Llam bd) IHb => [ids b] /= IHb.
    exists ids, b; split => //; apply: IHb; last exact: HUc.
    rw /= length_map length_seq; move: (wf_lam_decompose _ _ _ _ Hbd Ebd).
    by congr (wf_lamM _ _ _ = true); rw /n; lia.
  have H0 : Pfv (isB md) n (cs_fv s0) by rw F0; constructor.
  have H1 := pres_cofix_type_loop (Pfv (isB md) n) #|defs| defs HT _ _ _ Et H0.
  have H2 := pres_cofix_body_loop (Pfv (isB md) n) #|defs| defs HB' _ _ _ Eb H1.
  apply: (compile_fv_pres _ _ _ _ U (isB md) B _ _ _ _ _ Ec); [exact: H2|exact: HUo|by rw F2].
- move=> kn [|l u] r sz cont U B /= Hu HU.
    apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
    by apply: pres_keep; exact: keep_ret.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  by apply: pres_compile_constant => //; destruct md; [right; split => //; exact: HE|left].
- move=> i r sz cont U B _ _ /=; rw /compile_structured_constant.
  by apply: pres_keep; keep_tac.
- move=> kn op args /Forall_forall IHargs r sz cont U B /= /andP [_ /forallb_forall Hargs] HU.
  have Ha : forall a d c, In a args -> pres (Pfv U B) (compile_lam env r a d c).
    by move=> a d c Ha; apply: IHargs => //; exact: Hargs.
  apply: pres_bind => [|_]; first by apply: pres_keep; exact: keep_set_max_stack_size.
  by move=> st x st'; rw comp_args_loop; apply: pres_args_loop.
- exact: compile_lam_pres_slot_parray HE.
- exact: compile_lam_pres_slot_camlprim HE.
Qed.

Lemma compile_lam_pres {md} r t sz cont U B :
  (md = Global -> ge_univ env = Global) ->
  wf_lamM md (nb_stack r + (#|pos_rec r| + B)) t -> univ_ok md r U ->
  pres (Pfv U B) (compile_lam env r t sz cont).
Proof.
move=> HE /(wf_lamM_mono _ _ _ (nb_stack r + (#|pos_rec r| + B) + inst_slot md)) H.
by apply: compile_lam_pres_slot => //; apply: H; lia.
Qed.

Lemma compile_lam_scope_slot {md} r t sz cont st code st' U B :
  (md = Global -> ge_univ env = Global) ->
  wf_lamM md (nb_stack r + (#|pos_rec r| + B) + inst_slot md) t -> univ_ok md r U ->
  compile_lam env r t sz cont st = (code, st') ->
  Forall (fv_in U B) (fv_rev (cs_fv st)) -> Forall (fv_in U B) (fv_rev (cs_fv st')).
Proof. by move=> HE Hwf HU H HQ; exact: (compile_lam_pres_slot r t sz cont U B HE Hwf HU _ _ _ H HQ). Qed.

Lemma compile_lam_scopeU {md} r t sz cont st code st' U B :
  (md = Global -> ge_univ env = Global) ->
  wf_lamM md (nb_stack r + (#|pos_rec r| + B)) t -> univ_ok md r U ->
  compile_lam env r t sz cont st = (code, st') ->
  Forall (fv_in U B) (fv_rev (cs_fv st)) -> Forall (fv_in U B) (fv_rev (cs_fv st')).
Proof. by move=> HE Hwf HU H HQ; exact: (compile_lam_pres r t sz cont U B HE Hwf HU _ _ _ H HQ). Qed.

(** Code compiled in [Global] mode has no instance among its free variables. *)
Lemma compile_lam_scope r t sz cont st code st' B :
  ge_univ env = Global ->
  wf_lam (nb_stack r + (#|pos_rec r| + B)) t -> compile_lam env r t sz cont st = (code, st') ->
  Forall (fv_in false B) (fv_rev (cs_fv st)) -> Forall (fv_in false B) (fv_rev (cs_fv st')).
Proof.
by move=> HE Hwf H HQ; exact: (compile_lam_scopeU r t sz cont st code st' false B (fun _ => HE) Hwf erefl H HQ).
Qed.

(** The first instruction of compiled code (never a label, RESTART, ...). *)
Definition entry_instr (i : instruction) : bool :=
  match i with
  | Kacc _ | Kenvacc _ | Koffsetclosure _ | Kclosure _ _ | Kclosurerec _ _ _ _
  | Kclosurecofix _ _ _ _ | Kpush_retaddr _ | Kmakeblock _ _ => true
  | Kconst (Const_b0 k) => is_immed k
  | Kconst _ | Kgetglobal _ => true
  | _ => false
  end.

Definition head_ok (c : bytecodes) : Prop := exists i k, c = i :: k /\ entry_instr i.

(** In the compilation environments of the compiler, the functions of a
    block of fixpoints are accessed by OFFSETCLOSURE ([comp_env_fix]), the
    cofixpoints of a block by ENVACC ([comp_env_cofix]); no recursive
    variable in the other environments. *)
Definition rec_ok (r : comp_env) : bool :=
  forallb (fun k => match k with Koffsetclosure _ | Kenvacc _ => true | _ => false end)
    (pos_rec r).

Lemma rec_ok_fix ndef ar : rec_ok (comp_env_fix ndef ar).
Proof. by rw /rec_ok /= forallb_map; apply/forallb_forall. Qed.

Lemma rec_ok_cofix ndef ar : rec_ok (comp_env_cofix ndef ar).
Proof. by rw /rec_ok /= forallb_map; apply/forallb_forall. Qed.

Lemma pos_rel_entry i r sz st k st' :
  rec_ok r -> pos_rel i r sz st = (k, st') -> entry_instr k.
Proof.
move=> Hr; rw /pos_rel; case: (Nat.leb_spec i (nb_stack r)) => Hi; first by move=> [<- _].
case: (Nat.leb_spec (i - nb_stack r) #|pos_rec r|) => Hle.
  move=> [<- _].
  have : In (nth (i - nb_stack r - 1) (pos_rec r) Kstop) (pos_rec r) by apply: nth_In; lia.
  by move: Hr; rw /rec_ok => /forallb_forall H /H; case: (nth _ (pos_rec r) Kstop).
by rw /bind /get_fv /=; case: find_at => [p|] [<- _].
Qed.

Lemma pos_instance_entry r sz st k st' : pos_instance r sz st = (k, st') -> entry_instr k.
Proof.
by rw /pos_instance; case: toplevel_univs; [move=> [<- _]|rw /bind /get_fv /=; case: find_at => [p|] [<- _]].
Qed.

Lemma compile_fv_head r l sz cont st code st' :
  rec_ok r -> head_ok cont -> compile_fv r l sz cont st = (code, st') -> head_ok code.
Proof.
move=> Hr; elim: l sz cont st code st' => [|d [|fv l] IH] sz cont st code st' Hc /=.
- by case=> <- _.
- move=> H; binv H; rw /compile_fv_elem in H; case: d H => [i|] H; binv H; move: H => [= <- _].
  all: exists x0, cont; split => //; first [exact: pos_rel_entry Hr E0|exact: pos_instance_entry E0].
- move=> H; binv H; rw /compile_fv_elem in H; case: d H => [i|] H; binv H; move: H => [= <- _].
  all: exists x0, (Kpush :: x); split => //; first [exact: pos_rel_entry Hr E0|exact: pos_instance_entry E0].
Qed.

Lemma args_loop_head {A} (comp : A -> nat -> bytecodes -> M bytecodes) base i args c st code st' :
  (forall a d c st code st', In a args -> comp a d c st = (code, st') -> head_ok code) ->
  (args <> [] \/ head_ok c) -> args_loop comp base i args c st = (code, st') -> head_ok code.
Proof.
elim: args i c st => [|a args IH] i c st H Hne /=.
  by case: Hne => // Hc [<- _].
move=> E; binv E; apply: IH E => [a' d c' st1 code1 st1' Ha|]; first by apply: H; right.
by right; apply: H E0; left.
Qed.

Lemma comp_app_head {A B'} (cf : A -> nat -> bytecodes -> M bytecodes)
    (ca : B' -> nat -> bytecodes -> M bytecodes) f args sz cont st code st' :
  args <> [] -> (forall a d c st code st', In a args -> ca a d c st = (code, st') -> head_ok code) ->
  comp_app cf ca f args sz cont st = (code, st') -> head_ok code.
Proof.
move=> Hne Ha; rw /comp_app.
have -> : (#|args| =? 0) = false by apply/Nat.eqb_neq => /length_zero_iff_nil.
case: (is_tailcall cont) => [k|] H.
  by binv H; rw comp_args_loop in H; apply: args_loop_head H; [exact: Ha|left].
case: (#|args| <=? 4) H => H.
  by binv H; rw comp_args_loop in H; apply: args_loop_head H; [exact: Ha|left].
by binv H; binv H; binv H; move: H => [= <- _]; exists (Kpush_retaddr l), x0.
Qed.

Lemma compile_instance_head r u sz cont st code st' :
  compile_instance env r u sz cont st = (code, st') -> head_ok code.
Proof.
rw /compile_instance => H; binv H.
case: is_toplevel_inst H => H; [|case: is_closed_inst H => H].
- by binv H; move: H => [= <- _]; exists x0, cont; split => //; exact: pos_instance_entry E0.
- by rw /compile_structured_constant in H; binv H; move: H => [= <- _]; exists (Kconst (Const_univ_instance u)), cont.
- by binv H; move: H => [= <- _]; exists x0, (Ksubstinstance u :: cont); split => //; exact: pos_instance_entry E0.
Qed.

Lemma compile_constant_head r kn u args sz cont st code st' :
  (forall a d c st code st', In a args -> a d c st = (code, st') -> head_ok code) ->
  compile_constant env r kn u args sz cont st = (code, st') -> head_ok code.
Proof.
move=> Ha; rw /compile_constant => H; binv H.
apply: comp_app_head H => // a d c st0 cd st1 /= [<-|Hin]; first exact: compile_instance_head.
exact: Ha.
Qed.

(** The array cases of [compile_lam_head]. *)
(* lot D *)
Lemma compile_lam_head_parray {md} r :
  rec_ok r ->
  forall args def,
  Forall (fun t => forall n sz cont st code st', wf_lamM md n t -> compile_lam env r t sz cont st = (code, st') -> exists i k, code = i :: k /\ entry_instr i) args ->
  (forall n sz cont st code st', wf_lamM md n def -> compile_lam env r def sz cont st = (code, st') -> exists i k, code = i :: k /\ entry_instr i) ->
  forall n sz cont st code st', wf_lamM md n (Lparray args def) -> compile_lam env r (Lparray args def) sz cont st = (code, st') -> exists i k, code = i :: k /\ entry_instr i.
Proof.
move=> Hr args def _ IHdef n sz cont st code st' /= /andP [_ Hdef] H; binv H.
case: as_value H => [vs|] H; [do 4 binv H|do 3 binv H]; exact: IHdef _ _ _ _ _ _ Hdef H.
Qed.

(* lot D *)
Lemma compile_lam_head_camlprim {md} r :
  rec_ok r ->
  forall kn u op args,
  Forall (fun t => forall n sz cont st code st', wf_lamM md n t -> compile_lam env r t sz cont st = (code, st') -> exists i k, code = i :: k /\ entry_instr i) args ->
  forall n sz cont st code st', wf_lamM md n (Lcamlprim kn u op args) -> compile_lam env r (Lcamlprim kn u op args) sz cont st = (code, st') -> exists i k, code = i :: k /\ entry_instr i.
Proof.
move=> Hr kn u op args /Forall_forall IHargs n sz cont st code st' /=.
move=> /andP [/andP [/Nat.eqb_eq Hn /forallb_forall Hargs] _] H; do 4 binv H.
case: args Hn IHargs Hargs H => [|p args] //= /eq_add_S Hn IHargs Hargs H; do 2 binv H.
have Ha : forall a d c st code st', In a args ->
    compile_lam env r a d c st = (code, st') -> head_ok code.
  move=> a d c t0 cd t1 Ha.
  exact: IHargs a (or_intror Ha) n d c t0 cd t1 (Hargs a (or_intror Ha)).
have Hne : args <> [] by move=> Ea; move: Hn; rw Ea; clear; case: op.
by rw comp_args_loop in H; apply: args_loop_head H; [exact: Ha|left].
Qed.

Lemma compile_lam_head {md} n r t sz cont st code st' :
  rec_ok r -> wf_lamM md n t -> compile_lam env r t sz cont st = (code, st') ->
  exists i k, code = i :: k /\ entry_instr i.
Proof.
move=> Hr; elim/lambda_ind_decompose: t n sz cont st code st'.
- move=> m n sz cont st code st' _ /= H; binv H; binv H; move: H => [= <- _].
  by exists x0, cont; split => //; exact: pos_rel_entry Hr E0.
- move=> ids b _ n sz cont st code st' _ /= H; do 4 binv H.
  by apply: compile_fv_head Hr _ H; exists (Kclosure x0 (size v)), cont.
- move=> f args _ /Forall_forall IHargs n sz cont st code st' /=.
  move=> /andP [/andP [/Nat.ltb_lt Hn Hf0] /forallb_forall Hargs] H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> head_ok code.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n d c t0 cd t1 (Hargs a Ha).
  have Hne : args <> [] by move=> Ea; move: Hn; rw Ea /=; lia.
  case Eh: (const_head f) H => [[kn u]|] H.
    apply: compile_constant_head H => a d c st0 cd st1 /in_map_iff [a0 [<- Hin]].
    exact: Ha.
  move: H; rw /comp_app; have -> : (#|args| =? 0) = false by apply/Nat.eqb_neq; lia.
  case: (is_tailcall cont) => [k|] H.
    by binv H; rw comp_args_loop in H; apply: args_loop_head H; [exact: Ha|left].
  case: (#|args| <=? 4) H => H.
    by binv H; rw comp_args_loop in H; apply: args_loop_head H; [exact: Ha|left].
  by binv H; binv H; binv H; move: H => [= <- _]; exists (Kpush_retaddr l), x1.
- move=> tag n sz cont st code st' /= Hi; rw /compile_structured_constant => H.
  by binv H; binv H; move: H => [= <- _]; exists (Kconst (Const_b0 tag)), cont.
- move=> tag args /Forall_forall IHargs n sz cont st code st' /=.
  move=> /andP [/andP [_ /Nat.ltb_lt Hn] /forallb_forall Hargs] H; binv H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> head_ok code.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n d c t0 cd t1 (Hargs a Ha).
  have Hne : args <> [] by move=> Ea; move: Hn; rw Ea /=; lia.
  move: H; have -> : (#|args| =? 0) = false by apply/Nat.eqb_neq; lia.
  by rw comp_args_loop => H; apply: args_loop_head H; [exact: Ha|left].
- move=> ci pt sc brs _ IHsc _ _ n sz cont st code st' Hwf.
  rw compile_lam_case => H; simpl in Hwf.
  move: Hwf => /andP [/andP [/andP [/andP [/andP [/andP [Hsc _] _] _] _] _] _].
  do 2 binv H; do 8 binv H; destruct b as [kr|lr]; cbv beta iota in H; do 7 binv H.
  all: exact: IHsc _ _ _ _ _ _ Hsc H.
- move=> s n sz cont st code st' /= Hs H; binv H.
  case: closed_sort H => H.
    by rw /compile_structured_constant in H; binv H; move: H => [= <- _]; exists (Kconst (Const_sort s)), cont.
  apply: comp_app_head H => // -[] d c st0 cd st1 _ H.
  rw /compile_sort_instance in H; binv H; binv H; move: H => [= <- _].
  by exists x1, c; split => //; exact: pos_instance_entry E1.
- move=> ind [|l u] n sz cont st code st' /= _ H.
    by rw /compile_structured_constant in H; binv H; binv H; move: H => [= <- _];
      exists (Kconst (Const_ind ind)), cont.
  binv H.
  apply: comp_app_head H => // a d c st0 cd st1 /= [<-|//]; first exact: compile_instance_head.
- move=> d c _ IHc n sz cont st code st' /= /andP [_ Hc] H; binv H; binv H.
  exact: IHc _ _ _ _ _ _ Hc H.
- move=> na d b IHd _ n sz cont st code st' /= /andP [Hd _] H; binv H; binv H.
  exact: IHd _ _ _ _ _ _ Hd H.
- move=> c n sz cont st code st' _ /=; rw /compile_structured_constant => H.
  by binv H; binv H; move: H => [= <- _]; exists (Kconst (Const_val c)), cont.
- move=> init defs _ n sz cont st code st' _.
  move=> /compile_lam_fix_inv [lts [lbs [s0 [s01 [s1 [s2 [_ [_ [_ [_ [_ [_ [_ [_ Ec]]]]]]]]]]]]]].
  by apply: compile_fv_head Hr _ Ec; exists (Kclosurerec (size (cs_fv s1)) init lts lbs), cont.
- move=> p c IHc n sz cont st code st' /= /andP [_ Hc] H; binv H.
  exact: IHc _ _ _ _ _ _ Hc H.
- move=> init defs _ n sz cont st code st' _.
  move=> /compile_lam_cofix_inv [lts [lbs [s0 [s01 [s1 [s2 [_ [_ [_ [_ [_ [_ [_ [_ Ec]]]]]]]]]]]]]].
  by apply: compile_fv_head Hr _ Ec; exists (Kclosurecofix (size (cs_fv s1)) init lts lbs), cont.
- move=> kn [|l u] n sz cont st code st' /= _ H; binv H.
    by move: H => [= <- _]; exists (Kgetglobal kn), cont.
  by apply: compile_constant_head H => a d c st0 cd st1 [].
- move=> i n sz cont st code st' /= Hi; rw /compile_structured_constant => H.
  by binv H; binv H; move: H => [= <- _]; exists (Kconst (Const_uint i)), cont.
- move=> kn op args /Forall_forall IHargs n sz cont st code st' /=.
  move=> /andP [/Nat.eqb_eq Hn /forallb_forall Hargs] H; binv H.
  have Ha : forall a d c st code st', In a args ->
      compile_lam env r a d c st = (code, st') -> head_ok code.
    by move=> a d c t0 cd t1 Ha; exact: IHargs a Ha n d c t0 cd t1 (Hargs a Ha).
  have Hne : args <> [] by move=> Ea; move: Hn; rw Ea; clear; case: op.
  by move: H; rw comp_args_loop => H; apply: args_loop_head H; [exact: Ha|left].
- exact: compile_lam_head_parray Hr.
- exact: compile_lam_head_camlprim Hr.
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
  by split=> // -[|t] b'.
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

(** The entry of the branch of the constructor with arguments of tag
    [tag], with [ar] binders, in the code [rest] after the SWITCH of a
    match, whose table of block entries is [lb]: below 245, entry [tag]
    of [lb], PUSHFIELDS and the code [aux] of the branch; from 245 on,
    entry [tag - 245] of the table [le] of the nested switch, whose code
    reloads the block (the nested switch has pushed it and loaded its
    field 0), pushes its fields and pops the field 0
    (vmbytegen.ml:766-771). *)
Definition block_entry (lb le : list label) (rest : bytecodes) (tag ar : nat)
    (aux : bytecodes) : Prop :=
  exists l A,
    if tag <? last_non_constant_constructor_tag then
      nth_error lb tag = Some l /\ rest = A ++ Klabel l :: Kpushfields ar :: aux
    else
      nth_error le (tag - last_non_constant_constructor_tag) = Some l /\
      rest = A ++ Klabel l :: Kacc 0 :: Kpop 1 :: Kpushfields (ar + 1) :: Kpop 1 :: aux.

(** The nested switch of a match with constructors of tag 245 and more
    (a non-empty table [le]): entry 245 of [lb] pushes the block and
    switches on its field 0 (vmbytegen.ml:735-741). *)
Definition nested_entry (lb le : list label) (rest : bytecodes) : Prop :=
  le <> [] ->
  exists l A c', nth_error lb last_non_constant_constructor_tag = Some l /\
    rest = A ++ Klabel l :: Kpush :: Kfield 0 :: Kswitch le [] :: c'.

Lemma block_entry_app lb le A rest tag ar aux :
  block_entry lb le rest tag ar aux -> block_entry lb le (A ++ rest) tag ar aux.
Proof.
move=> [l [B H]]; exists l, (A ++ B); move: H.
by case: Nat.ltb => -[Hl ->]; rw app_assoc.
Qed.

Lemma nested_entry_app lb le A rest :
  nested_entry lb le rest -> nested_entry lb le (A ++ rest).
Proof.
move=> H /H [l [B [c' [Hl ->]]]]; exists l, (A ++ B), c'; split => //.
by rw app_assoc.
Qed.

Lemma length_alloc_labels n st ls st' : alloc_labels n st = (ls, st') -> #|ls| = n.
Proof.
elim: n st ls st' => [|n IH] st ls st' /=; first by case=> <-.
move=> E; apply bind_inv in E as [l [s1 [_ E]]].
apply bind_inv in E as [ls1 [s2 [E1 [= <- _]]]].
by rw /= (IH _ _ _ E1).
Qed.

Lemma block_loop_spec r sz_b branch le lbl_blocks c i bs st lb' c3 st'' :
  block_loop env r sz_b branch le lbl_blocks c i bs st = ((lb', c3), st'') -> fv_ok st ->
  (branch = Kjump \/ exists k, branch = Kreturn k) -> dd c = c ->
  i + #|bs| < last_non_constant_constructor_tag + #|le| ->
  i + #|bs| < #|lbl_blocks| \/ last_non_constant_constructor_tag <= #|lbl_blocks| ->
  #|lb'| = #|lbl_blocks| /\ (exists A, c3 = A ++ c) /\ dd c3 = c3 /\
  nth_error lb' 0 = nth_error lbl_blocks 0 /\
  nth_error lb' last_non_constant_constructor_tag =
    nth_error lbl_blocks last_non_constant_constructor_tag /\
  forall t ids b, nth_error bs t = Some (ids, b) ->
    exists ct st1 aux st2,
      fv_ok st1 /\ st_le st st1 /\ st_le st2 st'' /\
      compile_lam env (push_param #|ids| sz_b r) b (sz_b + #|ids|)
        (add_pop #|ids| (branch :: ct)) st1 = (aux, st2) /\
      block_entry lb' le c3 (S (i + t)) #|ids| aux.
Proof.
move=> E Hok Hbr Hdd.
elim: bs i st lb' c3 st'' E Hok => [|[ids b] bs IH] i st lb' c3 st'' E Hok Hi Hn.
  move: E => /= [<- <- _]; split=> //; split; first by exists [].
  by split=> //; split=> //; split=> // -[|t] ids b'.
apply bind_inv in E as [[lb1 c1] [s1 [E1 E]]].
apply bind_inv in E as [cb [s2 [E2 E]]].
apply bind_inv in E as [cb' [s3 [E3 E]]].
apply bind_inv in E as [[l cb''] [s4 [E4 [= <- <- <-]]]].
have [Hle1 Hok1] := mono_block_loop env r sz_b branch le lbl_blocks c (S i) bs
  (fun ids b _ cenv sz cont => compile_lam_mono env cenv b sz cont) _ _ _ E1 Hok.
have [Hle2 Hok2] := compile_lam_mono env _ _ _ _ _ _ _ E2 Hok1.
have [Hlen [[A1 HA1] [Hdd1 [H0 [H245 Hall]]]]] :=
  IH _ _ _ _ _ E1 Hok ltac:(move: Hi => /=; lia) ltac:(move: Hn => /=; lia).
have [X HX] := compile_lam_sfx _ _ _ _ _ _ _ E2.
rw (dd_add_pop _ _ _ Hbr) Hdd1 in HX.
case Htag: (S i <? last_non_constant_constructor_tag) E3 E4 => E3 E4.
- move/Nat.ltb_lt: (Htag) => Hlt.
  apply bind_inv in E3 as [? [s3' [E3a [= <- <-]]]].
  apply bind_inv in E4 as [l' [s5 [E5 [= <- <- <-]]]].
  have [Hle3 Hok3] := mono_set_max_stack_size _ _ _ _ E3a Hok2.
  have [Hle4 Hok4] := mono_new_label _ _ _ E5 Hok3.
  split; first by rw length_set_nth.
  split; first by exists (Klabel l' :: Kpushfields #|ids| :: X ++ A1); rw HX HA1 /= -app_assoc.
  split; first done.
  split; first by rw nth_error_set_nth_neq // H0.
  split; first by rw nth_error_set_nth_neq; [lia|exact: H245].
  move=> [|t] ids0 b0 Hb0.
    move: Hb0 => [= <- <-].
    exists c1, s1, cb, s2.
    split; first exact: Hok1.
    split; first exact: Hle1.
    split; first exact: st_le_trans _ _ _ Hle3 Hle4.
    split; first exact: E2.
    exists l', []; rw Nat.add_0_r Htag; split => //.
    by apply: nth_error_set_nth_eq; rw Hlen; move: Hn => /=; lia.
  have [ct [s1' [aux [s2' [Hok' [Hle' [Hle'' [Hc Hent]]]]]]]] := Hall _ _ _ Hb0.
  exists ct, s1', aux, s2'.
  split; first exact: Hok'.
  split; first exact: Hle'.
  split; first exact: st_le_trans _ _ _ Hle''
    (st_le_trans _ _ _ Hle2 (st_le_trans _ _ _ Hle3 Hle4)).
  split; first exact: Hc.
  have -> : S (i + S t) = S (S i + t) by lia.
  move: Hent => [l1 [A HA]]; exists l1, (Klabel l' :: Kpushfields #|ids| :: X ++ A).
  rw HX; move: HA; case: Nat.ltb => -[Hl ->]; (split; last by rw /= -app_assoc).
  + by rw nth_error_set_nth_neq; [lia|exact: Hl].
  + exact: Hl.
- move/Nat.ltb_ge: (Htag) => Hge.
  apply bind_inv in E3 as [? [s3' [E3a [= <- <-]]]].
  move: E4 => [= El <- <-].
  have [Hle3 Hok3] := mono_set_max_stack_size _ _ _ _ E3a Hok2.
  set pre := [Kacc 0; Kpop 1; Kpushfields (#|ids| + 1); Kpop 1].
  set l' := nth _ le 0 in El *.
  split; first done.
  split; first by exists (Klabel l' :: pre ++ X ++ A1); rw HX HA1 /= -app_assoc.
  split; first done.
  split; first exact: H0.
  split; first exact: H245.
  move=> [|t] ids0 b0 Hb0.
    move: Hb0 => [= <- <-].
    exists c1, s1, cb, s2.
    split; first exact: Hok1.
    split; first exact: Hle1.
    split; first exact: Hle3.
    split; first exact: E2.
    exists l', []; rw Nat.add_0_r Htag; split => //.
    by rw /l'; apply: nth_error_nth'; move: Hi Hge; rw /last_non_constant_constructor_tag /=; lia.
  have [ct [s1' [aux [s2' [Hok' [Hle' [Hle'' [Hc Hent]]]]]]]] := Hall _ _ _ Hb0.
  exists ct, s1', aux, s2'.
  split; first exact: Hok'.
  split; first exact: Hle'.
  split; first exact: st_le_trans _ _ _ Hle'' (st_le_trans _ _ _ Hle2 Hle3).
  split; first exact: Hc.
  have -> : S (i + S t) = S (S i + t) by lia.
  rw HX; exact: (block_entry_app _ _ (Klabel l' :: pre ++ X) _ _ _ _ Hent).
Qed.

(** ** Static facts about the fixpoint case *)

(** Compiled code is labelled by [label_code] with a fresh label. *)
Lemma label_code_entry c mx st l code st' :
  head_ok c -> label_code (ensure_stack_capacity mx c) st = ((l, code), st') ->
  code = Klabel l :: ensure_stack_capacity mx c.
Proof.
move=> [i [k [-> Hi]]] H.
case: (label_code_sfx _ _ _ _ _ H) => [//|[-> [c' Ec']]]; move: Ec'.
by rw /ensure_stack_capacity; case: Nat.ltb => // -[Ei]; rw Ei in Hi.
Qed.

Lemma st_le_funs st st' c : st_le st st' -> In c (cs_funs st) -> In c (cs_funs st').
Proof. by move=> [_ [[fs ->] _]] Hc; apply/in_or_app; right. Qed.

Lemma st_le_fv st st' : st_le st st' -> exists new, fv_rev (cs_fv st') = new ++ fv_rev (cs_fv st).
Proof. by case. Qed.

(** The loop over the types: the type of function [j] is compiled from a
    state [st1] (with a maximal stack size reset to 0) to a state [st2],
    and its code, labelled with the [j]-th label of [lts], is pushed. *)
Lemma fix_type_loop_spec {md} n defs st lts st' :
  fix_type_loop env defs st = (lts, st') -> fv_ok st ->
  (forall d, In d defs -> wf_lamM md n (lf_type d)) ->
  #|lts| = #|defs| /\ st_le st st' /\ fv_ok st' /\
  forall j d, nth_error defs j = Some d ->
    exists l st1 tcode st2,
      nth_error lts j = Some l /\ fv_ok st1 /\ st_le st st1 /\ st_le st2 st' /\
      cs_max st1 = 0 /\
      compile_lam env comp_env_fix_type (lf_type d) 0 [Kstop] st1 = (tcode, st2) /\
      In (Klabel l :: ensure_stack_capacity (cs_max st2) tcode) (cs_funs st').
Proof.
elim: defs st lts st' => [|[rk ty bd] defs IH] st lts st' /=.
  move=> [<- <-] Hok _; split => //; split; first exact: st_le_refl.
  by split => // -[|j] d.
move=> E Hok Hwf.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [tcode [sb [Eb E]]].
apply bind_inv in E as [mx [sc [Ec E]]].
apply bind_inv in E as [[l fc] [sd [Ed E]]].
apply bind_inv in E as [[] [se [Ee E]]].
apply bind_inv in E as [lbls [sf [Ef E]]]; move: E => [= <- <-].
have [Le_a Hok_a] := mono_set_max _ _ _ _ Ea Hok.
have Ma : cs_max sa = 0 by move: Ea => [= <-].
have [Le_b Hok_b] := compile_lam_mono env _ _ _ _ _ _ _ Eb Hok_a.
move: Ec => [= Emx Esc]; subst mx sc.
have [Le_d Hok_d] := mono_label_code _ _ _ _ Ed Hok_b.
have [Le_e Hok_e] := mono_push_fun _ _ _ _ Ee Hok_d.
have Fe : cs_funs se = fc :: cs_funs sd by move: Ee => [= <-].
have [Hlen [Le_f [Hok_f Hall]]] := IH _ _ _ Ef Hok_e (fun d Hd => Hwf d (or_intror Hd)).
have Hfc : fc = Klabel l :: ensure_stack_capacity (cs_max sb) tcode.
  apply: label_code_entry Ed.
  exact: compile_lam_head _ comp_env_fix_type _ _ _ _ _ _ erefl (Hwf _ (or_introl erefl)) Eb.
split; first by rw /= Hlen.
split; first by apply: st_le_trans Le_a (st_le_trans _ _ _ Le_b
  (st_le_trans _ _ _ Le_d (st_le_trans _ _ _ Le_e Le_f))).
split => // -[|j] d /= Hj.
- move: Hj => [<-]; exists l, sa, tcode, sb.
  split; first done. split; first exact: Hok_a. split; first exact: Le_a.
  split; first exact: st_le_trans Le_d (st_le_trans _ _ _ Le_e Le_f).
  split; first exact: Ma. split; first exact: Eb.
  by apply: st_le_funs Le_f _; rw Fe -Hfc; left.
- have [l1 [st1 [tc [st2 [Hl [Hok1 [Le1 [Le2 [M1 [Ec1 Hin]]]]]]]]]] := Hall _ _ Hj.
  exists l1, st1, tc, st2; split; first exact: Hl. split; first exact: Hok1.
  split => //.
  exact: st_le_trans (st_le_trans _ _ _ Le_a (st_le_trans _ _ _ Le_b
    (st_le_trans _ _ _ Le_d Le_e))) Le1.
Qed.

(** The loop over the bodies: the body [b] of function [j] under the
    abstraction [ids] ([decompose_Llam]),
    is compiled as a function of arity [#|ids|] from a state [st1] (with
    a maximal stack size reset to 0) to a state [st2], and its code,
    labelled with the [j]-th label of [lbs], is pushed. *)
Lemma fix_body_loop_spec ndef defs st lbs st' :
  fix_body_loop env ndef defs st = (lbs, st') -> fv_ok st ->
  #|lbs| = #|defs| /\ st_le st st' /\ fv_ok st' /\
  forall j d ids b, nth_error defs j = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    exists l st1 body st2,
      nth_error lbs j = Some l /\ fv_ok st1 /\ st_le st st1 /\ st_le st2 st' /\
      cs_max st1 = 0 /\
      compile_lam env (comp_env_fix ndef #|ids|) b #|ids| [Kreturn #|ids|] st1 = (body, st2) /\
      In (add_grabrec (lf_rarg d) #|ids| l (ensure_stack_capacity (cs_max st2) body))
        (cs_funs st').
Proof.
elim: defs st lbs st' => [|[rk ty bd] defs IH] st lbs st' /=.
  move=> [<- <-] Hok; split => //; split; first exact: st_le_refl.
  by split => // -[|j] d ids b.
move=> E Hok.
apply bind_inv in E as [[] [sa [Ea E]]].
apply bind_inv in E as [body [sb [Eb E]]].
apply bind_inv in E as [mx [sc [Ec E]]].
apply bind_inv in E as [l [sd [Ed E]]].
apply bind_inv in E as [[] [se [Ee E]]].
apply bind_inv in E as [lbls [sf [Ef E]]]; move: E => [= <- <-].
have [Le_a Hok_a] := mono_set_max _ _ _ _ Ea Hok.
have Ma : cs_max sa = 0 by move: Ea => [= <-].
have [Le_b Hok_b] : st_le sa sb /\ fv_ok sb.
  move: Eb; clear -Hok_a.
  by case: bd => [?|? ?|? ?|?|? ?|? ? ? ?|?|? ?|? ?|? ? ?|?|? ?|? ?|? ?|? ?|?|? ? ?|? ?|? ? ? ?] Eb; cbv beta iota in Eb;
    exact: compile_lam_mono env _ _ _ _ _ _ _ Eb Hok_a.
move: Ec => [= Emx Esc]; subst mx sc.
have [Le_d Hok_d] := mono_new_label _ _ _ Ed Hok_b.
have [Le_e Hok_e] := mono_push_fun _ _ _ _ Ee Hok_d.
have Fe : cs_funs se = add_grabrec rk #|fst (decompose_Llam bd)| l
                         (ensure_stack_capacity (cs_max sb) body) :: cs_funs sd.
  by move: Ee => [= <-].
have [Hlen [Le_f [Hok_f Hall]]] := IH _ _ _ Ef Hok_e.
split; first by rw /= Hlen.
split; first by apply: st_le_trans Le_a (st_le_trans _ _ _ Le_b
  (st_le_trans _ _ _ Le_d (st_le_trans _ _ _ Le_e Le_f))).
split => // -[|j] d ids b /= Hj.
- move: Hj => [<-] /= Ebd; exists l, sa, body, sb.
  split; first done. split; first exact: Hok_a. split; first exact: Le_a.
  split; first exact: st_le_trans Le_d (st_le_trans _ _ _ Le_e Le_f).
  split; first exact: Ma. split; first by move: Eb; rw fix_body_match Ebd.
  by apply: st_le_funs Le_f _; rw Fe Ebd; left.
- move=> Hb; have [l1 [st1 [bc [st2 [Hl [Hok1 [Le1 [Le2 [M1 [Ec1 Hin]]]]]]]]]] := Hall _ _ _ _ Hj Hb.
  exists l1, st1, bc, st2; split; first exact: Hl. split; first exact: Hok1.
  split => //.
  exact: st_le_trans (st_le_trans _ _ _ Le_a (st_le_trans _ _ _ Le_b
    (st_le_trans _ _ _ Le_d Le_e))) Le1.
Qed.

(** The code of a block of fixpoints [Lfix init defs] (well-scoped in
    [n]): the CLOSUREREC of the labels [lts] of the types and [lbs] of
    the bodies, with the free-variable table [FV] shared by the types and
    the bodies (its variables are in [1, n]), preceded by the code that
    pushes their values ([compile_fv], from state [s2], which has the
    free variables of [st]). For each function [j], with body [b] under
    the abstraction [ids] ([decompose_Llam]):
    - its type was compiled from [st1] (maximal stack size 0) to [st2],
      and its code, labelled with the [j]-th label of [lts], was pushed;
    - its body [b] was compiled as a function of arity [#|ids|] in
      [comp_env_fix #|defs| #|ids|] from [st1] (maximal stack size 0) to
      [st2], and its code, with the [add_grabrec] header of the [j]-th
      label of [lbs], was pushed;
    in both cases the free-variable table of [st2] is a suffix of
    [fv_rev FV] (positions in the table are kept), the function codes of
    [st2] are among those of [s2], and the free variables of [st1] are in
    [1, n]. *)
Lemma compile_lam_fix_spec {md} n cenv init defs sz cont st code st' :
  (md = Global -> ge_univ env = Global) ->
  wf_lamM md n (Lfix init defs) -> fv_ok st ->
  compile_lam env cenv (Lfix init defs) sz cont st = (code, st') ->
  exists lts lbs FV s2,
    #|lts| = #|defs| /\ #|lbs| = #|defs| /\
    size FV = #|fv_rev FV| /\ Forall (fv_in (isB md) n) (fv_rev FV) /\
    cs_fv s2 = cs_fv st /\ fv_ok s2 /\ st_le st s2 /\ st_le s2 st' /\
    compile_fv cenv (fv_rev FV) sz (Kclosurerec (size FV) init lts lbs :: cont) s2 = (code, st') /\
    forall j d, nth_error defs j = Some d ->
      (exists l st1 tcode st2,
         nth_error lts j = Some l /\ fv_ok st1 /\ cs_max st1 = 0 /\
         Forall (fv_in (isB md) n) (fv_rev (cs_fv st1)) /\
         compile_lam env comp_env_fix_type (lf_type d) 0 [Kstop] st1 = (tcode, st2) /\
         (exists new, fv_rev FV = new ++ fv_rev (cs_fv st2)) /\
         (exists fs, cs_funs s2 = fs ++ cs_funs st2) /\
         In (Klabel l :: ensure_stack_capacity (cs_max st2) tcode) (cs_funs s2)) /\
      (exists ids b l st1 body st2,
         decompose_Llam (lf_body d) = (ids, b) /\
         nth_error lbs j = Some l /\ fv_ok st1 /\ cs_max st1 = 0 /\
         Forall (fv_in (isB md) n) (fv_rev (cs_fv st1)) /\
         compile_lam env (comp_env_fix #|defs| #|ids|) b #|ids| [Kreturn #|ids|] st1 = (body, st2) /\
         (exists new, fv_rev FV = new ++ fv_rev (cs_fv st2)) /\
         (exists fs, cs_funs s2 = fs ++ cs_funs st2) /\
         In (add_grabrec (lf_rarg d) #|ids| l (ensure_stack_capacity (cs_max st2) body))
           (cs_funs s2)).
Proof.
move=> HE Hwf Hok E.
move: Hwf => /= /andP [/andP [_ /forallb_forall Hdefs] _].
have [lts [lbs [s0 [s01 [s1 [s2 [F0 [Fu0 [L0 [Et [Eb [F2 [Fu2 [L2 Ec]]]]]]]]]]]]]] :=
  compile_lam_fix_inv _ _ _ _ _ _ _ _ _ E.
have Hok0 : fv_ok s0 by rw /fv_ok F0.
have Hwt : forall d, In d defs -> wf_lamM md n (lf_type d).
  by move=> [rk ty bd] Hd; have /= /andP [] := Hdefs _ Hd.
have [Hlt [Le01 [Hok01 Ht]]] := fix_type_loop_spec _ _ _ _ _ Et Hok0 Hwt.
have [Hlb [Le1 [Hok1 Hb]]] := fix_body_loop_spec _ _ _ _ _ Eb Hok01.
(* the shared table is in scope *)
have HT : forall d, In d defs ->
    pres (Pfv (isB md) n) (compile_lam env comp_env_fix_type (lf_type d) 0 [Kstop]).
  by move=> d Hd; apply: (compile_lam_pres (md:=md)); [exact: HE|exact: Hwt|destruct md].
have HB : forall d, In d defs -> exists ids b, decompose_Llam (lf_body d) = (ids, b) /\
    pres (Pfv (isB md) n) (compile_lam env (comp_env_fix #|defs| #|ids|) b #|ids| [Kreturn #|ids|]).
  move=> [rk ty bd] Hd; have /= /andP [_ Hbd] := Hdefs _ Hd.
  case Ebd: (decompose_Llam bd) => [ids b].
  exists ids, b; split => //; apply: (compile_lam_pres (md:=md)) => //; last by destruct md.
  rw /= length_map length_seq; move: (wf_lam_decompose _ _ _ _ Hbd Ebd).
  by congr (wf_lamM _ _ _ = true); lia.
have H0 : Pfv (isB md) n (cs_fv s0) by rw F0; constructor.
have H1 := pres_fix_body_loop _ _ _ HB _ _ _ Eb (pres_fix_type_loop _ _ HT _ _ _ Et H0).
have Le02 : st_le st s2.
  have [_ [[fs Efs] Ll]] := st_le_trans _ _ _ Le01 Le1.
  split; first by exists []; rw F2.
  by split; [exists fs; rw Fu2 Efs Fu0|lia].
have Hok2 : fv_ok s2 by rw /fv_ok F2.
have [Le2' _] := mono_compile_fv _ _ _ _ _ _ _ Ec Hok2.
have Hsuf : forall st1, st_le st1 s1 -> Forall (fv_in (isB md) n) (fv_rev (cs_fv st1)).
  by move=> st1 /st_le_fv [new E1]; move: H1; rw /Pfv E1 => /Forall_app [].
have Hfs : forall st1, st_le st1 s1 -> exists fs, cs_funs s2 = fs ++ cs_funs st1.
  by move=> st1 [_ [[fs Efs] _]]; exists fs; rw Fu2 Efs.
exists lts, lbs, (cs_fv s1), s2.
split; first exact: Hlt. split; first exact: Hlb. split; first exact: Hok1.
split; first exact: H1. split; first exact: F2. split; first exact: Hok2.
split; first exact: Le02. split; first exact: Le2'. split; first exact: Ec.
move=> j d Hj; split.
- have [l [st1 [tc [st2 [Hl [Hok1' [Le_1 [Le_2 [M1 [Ec1 Hin]]]]]]]]]] := Ht _ _ Hj.
  have Le_21 := st_le_trans _ _ _ Le_2 Le1.
  have Le_12 := (compile_lam_mono env _ _ _ _ _ _ _ Ec1 Hok1').1.
  exists l, st1, tc, st2.
  split; first exact: Hl. split; first exact: Hok1'. split; first exact: M1.
  split; first exact: Hsuf (st_le_trans _ _ _ Le_12 Le_21).
  split; first exact: Ec1. split; first exact: st_le_fv Le_21.
  split; first exact: Hfs _ Le_21.
  by rw Fu2; apply: st_le_funs Le1 _.
- have [ids [b [Ebd _]]] := HB d (nth_error_In _ _ Hj).
  have [l [st1 [bc [st2 [Hl [Hok1' [Le_1 [Le_2 [M1 [Ec1 Hin]]]]]]]]]] := Hb _ _ _ _ Hj Ebd.
  have Le_12 := (compile_lam_mono env _ _ _ _ _ _ _ Ec1 Hok1').1.
  exists ids, b, l, st1, bc, st2.
  split; first exact: Ebd. split; first exact: Hl. split; first exact: Hok1'.
  split; first exact: M1.
  split; first exact: Hsuf (st_le_trans _ _ _ Le_12 Le_2).
  split; first exact: Ec1. split; first exact: st_le_fv Le_2.
  split; first exact: Hfs _ Le_2.
  by rw Fu2.
Qed.

End Static.
