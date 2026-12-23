(** * L1: the compiled bodies of the constants of an environment

    The kernel compiles the body of each constant when the constant is
    added to the environment ([Vmbytegen.compile_constant_body],
    vmbytegen.ml:986-1011) and stores the result in its [const_body_code]
    field ([Vmemitcodes.body_code]); genlambda reads it back to follow
    aliases and to erase unused arguments ([Genlambda.get_alias],
    [lambda_of_app]), and the linker to fill the global data slot of the
    constant ([Vmsymtable.slot_for_getglobal]). [ccode Σ] is that field for
    every constant of [Σ] ([ctable], Syntax.v), computed as the kernel does,
    from the oldest declaration to the newest: the body of a constant is
    translated with the table of the constants declared before it.

    [compile_constant_body]:
    - an axiom ([cst_body = None], also MetaRocq's opaque constants) is
      [BCconstant];
    - a body that is a constant with the empty universe instance (the
      monomorphic case of [is_univ_copy]) is an alias [BCalias] of that
      constant, after its own alias ([get_alias]), unless that constant is
      a primitive operation (vmbytegen.ml:998: then the body is compiled,
      as below, to the eta-expanded operation);
    - any other body is [BCdefined]: the mask of its used parameters
      ([body_mask]) and the code [vm_lambda_of_term] gives for it, i.e.
      the lambda term [Vmbytegen.compile] compiles
      ([Vmlambda.lambda_of_constr], with [Genlambda.optimize]).

    Deviations (on purpose):
    - a body outside the fragment of [vm_lambda_of_term] is [BCconstant],
      as the kernel's [BCuncompiled] (which the linker treats as
      [BCconstant]): the kernel would compile it, the model cannot;
    - universe-polymorphic constants are [BCconstant] (the universe
      instance is an extra argument of their code, [Ksubstinstance], not
      modelled), and so is a monomorphic constant whose body has a
      universe variable ([closedu 0 b] fails; never the case in a
      well-formed environment): the unfolding of [tConst kn []] in PCUIC
      is [subst_instance [] b], which is [b] for such bodies;
    - the translation reads inductive types in the whole environment
      (the kernel: in the environment of the declaration); in a
      well-formed environment the names are fresh and both agree. *)

From Stdlib Require Import List PeanoNat.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect.
From VMC.Spec Require Import PrimRed.
From VMC.Lambda Require Import Syntax Translate Optimize.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
Import ListNotations.

(** The table of primitive operations ([PrimRed.prim_table]) is read by
    the translation of the bodies. A constant of the table has no body
    ([PrimRed.prim_table_wf]): it is [BCconstant], as Rocq's
    [compile_constant_body] makes a [Primitive] constant. *)
Section CTable.
Context `{PT : prim_table}.

(** The constant a body is an alias of: the body is the constant with the
    empty universe instance ([is_univ_copy] for a monomorphic constant). *)
Definition alias_target (b : term) : option kername :=
  match b with
  | tConst kn [] => Some kn
  | _ => None
  end.

Lemma alias_target_spec b kn : alias_target b = Some kn -> b = tConst kn [].
Proof. by case: b => // k [|? ?] // [<-]. Qed.

(** The compilation of a body that is not an alias ([compile] in
    [Vmbytegen.compile_constant_body]). *)
Definition compile_body (Σ : global_env) (CT : ctable) (body : term) : body_code :=
  if closedu 0 body then
    match vm_lambda_of_term Σ CT body with
    | Some lb => BCdefined (body_mask lb) lb
    | None => BCconstant
    end
  else BCconstant.

(** [Vmbytegen.compile_constant_body] on a constant of [Σ], given the
    table [CT] of the constants declared before it. As
    vmbytegen.ml:991-1000, a body that is a constant is an alias of that
    constant after its own alias, unless that target is a primitive
    operation ([pt_op], the [Primitive _] body of vmbytegen.ml:998): then
    the body is compiled, to the eta-expansion of the operation
    ([Translate.lambda_of_prim] with no argument). *)
Definition compile_constant_body (Σ : global_env) (CT : ctable) (cb : constant_body)
    : body_code :=
  match cst_universes cb, cst_body cb with
  | Monomorphic_ctx, Some body =>
    match alias_target body with
    | Some kn' =>
      let kn := match CT kn' with Some (BCalias k) => k | _ => kn' end in
      match pt_op kn with
      | None => BCalias kn
      | Some _ => compile_body Σ CT body
      end
    | None => compile_body Σ CT body
    end
  | _, _ => BCconstant
  end.

Lemma compile_body_not_alias Σ CT body k : compile_body Σ CT body <> BCalias k.
Proof. by rw /compile_body; case: closedu => //; case: vm_lambda_of_term. Qed.

(** An alias comes from a body that is a constant. *)
Lemma compile_constant_body_alias Σ CT cb k :
  compile_constant_body Σ CT cb = BCalias k ->
  exists k1, cst_body cb = Some (tConst k1 []) /\
    k = match CT k1 with Some (BCalias k') => k' | _ => k1 end.
Proof.
rw /compile_constant_body; case: (cst_universes cb) => [|?]; last by [].
case: (cst_body cb) => [b|]; last by [].
case Ea: (alias_target b) => [k1|]; last by move/compile_body_not_alias.
case: pt_op => [?|]; first by move/compile_body_not_alias.
by move=> [<-]; exists k1; rw (alias_target_spec _ _ Ea).
Qed.

(** A defined constant comes from a closed body that the translation
    accepts. *)
Lemma compile_constant_body_defined Σ CT cb m lb :
  compile_constant_body Σ CT cb = BCdefined m lb ->
  exists b, cst_universes cb = Monomorphic_ctx /\ cst_body cb = Some b /\
    closedu 0 b /\ vm_lambda_of_term Σ CT b = Some lb /\ m = body_mask lb.
Proof.
have Hc : forall b, compile_body Σ CT b = BCdefined m lb ->
    closedu 0 b /\ vm_lambda_of_term Σ CT b = Some lb /\ m = body_mask lb.
  move=> b; rw /compile_body; case: closedu => //.
  by case: vm_lambda_of_term => [lb'|] // [<- <-].
rw /compile_constant_body; case: (cst_universes cb) => [|?]; last by [].
case: (cst_body cb) => [b|]; last by [].
case: (alias_target b) => [k1|]; last by move/Hc => H; exists b.
by case: pt_op => [?|] // /Hc H; exists b.
Qed.

(** The table of the declarations [decls] (newest first), translated in
    [Σ]. As [lookup_env], the newest declaration of a name hides the
    older ones (in a well-formed environment names are fresh). *)
Fixpoint ccode_decls (Σ : global_env) (decls : global_declarations) : ctable :=
  match decls with
  | [] => fun _ => None
  | (kn, ConstantDecl cb) :: decls =>
    let CT := ccode_decls Σ decls in
    fun kn' => if eqb kn' kn then Some (compile_constant_body Σ CT cb) else CT kn'
  | (kn, InductiveDecl _) :: decls =>
    let CT := ccode_decls Σ decls in
    fun kn' => if eqb kn' kn then None else CT kn'
  end.

(** The [const_body_code] of every constant of [Σ]. *)
Definition ccode (Σ : global_env) : ctable := ccode_decls Σ (declarations Σ).

(** ** Constants that evaluate

    L1 evaluates [Lconst kn u] only when [kn] is defined ([BCdefined],
    [BCdefined_poly], with an instance of its size) or an accumulator
    ([BCconstant]) in the table [G]: an alias or a missing
    constant is stuck ([SimBack.w_const]). The translation names only such
    constants ([get_alias]); [consts_ok G l] says the code [l] does
    ([CtableSound.vm_lambda_consts], [CtableSound.ccode_consts]). The
    constant of a primitive operation [Lprim kn op args] is an
    accumulator ([BCconstant], [prim_const_ok]): the fallback of the
    operation applies it ([Eval.eval_prim_accu]). *)
Definition const_ok (G : ctable) (kn : kername) : bool :=
  match G kn with
  | Some (BCdefined _ _) | Some (BCdefined_poly _ _ _) | Some BCconstant => true
  | _ => false
  end.

Definition prim_const_ok (G : ctable) (kn : kername) : bool :=
  match G kn with Some BCconstant => true | _ => false end.

Fixpoint consts_ok (G : ctable) (l : lambda) : bool :=
  match l with
  | Lrel _ | Lint _ | Lsort _ | Lind _ _ | Lval _ | Luint _ => true
  | Llam _ b => consts_ok G b
  | Lapp f args => consts_ok G f && forallb (consts_ok G) args
  | Lmakeblock _ args => forallb (consts_ok G) args
  | Lcase _ pt sc brs =>
    consts_ok G pt && consts_ok G sc && forallb (consts_ok G) (constant_branches brs) &&
    forallb (fun '(_, b) => consts_ok G b) (nonconstant_branches brs)
  | Lprod d c => consts_ok G d && consts_ok G c
  | Llet _ d b => consts_ok G d && consts_ok G b
  | Lfix _ defs =>
    forallb (fun '(mk_lfixdef _ ty bd) => consts_ok G ty && consts_ok G bd) defs
  | Lproj _ c => consts_ok G c
  | Lcofix _ defs =>
    forallb (fun '(ty, bd) => consts_ok G ty && consts_ok G bd) defs
  | Lconst kn _ => const_ok G kn
  | Lprim kn _ args => prim_const_ok G kn && forallb (consts_ok G) args
  end.

(** The compiled bodies of a table name only constants of the table that
    evaluate. *)
Definition consts_bodies (G : ctable) : Prop :=
  (forall kn m b, G kn = Some (BCdefined m b) -> consts_ok G b) /\
  (forall kn nu m b, G kn = Some (BCdefined_poly nu m b) -> consts_ok G b).

Lemma consts_ok_mkLlam G ids b : consts_ok G (mkLlam ids b) = consts_ok G b.
Proof. by case: ids => // ? ?; case: b. Qed.

(** The functions of a block of fixpoints. *)
Definition consts_defs (G : ctable) (defs : list lfixdef) : bool :=
  forallb (fun '(mk_lfixdef _ ty bd) => consts_ok G ty && consts_ok G bd) defs.


(** The mask of a compiled body is the one [body_mask] computes from its
    code. *)
Lemma ccode_decls_mask Σ decls k m lb :
  ccode_decls Σ decls k = Some (BCdefined m lb) -> m = body_mask lb.
Proof.
elim: decls => [|[kn [cb|mib]] decls IH] //=; case: (eqb k kn) => //.
by move=> [/compile_constant_body_defined [b [_ [_ [_ [_ ->]]]]]].
Qed.

Lemma ccode_mask Σ k m lb : ccode Σ k = Some (BCdefined m lb) -> m = body_mask lb.
Proof. exact: ccode_decls_mask. Qed.

(** [Vmbytegen.skip_suffix] keeps the positions that are not [true]. *)
Lemma nth_skip_suffix l i : nth i (skip_suffix l) true = nth i l true.
Proof.
rw /skip_suffix.
suff : match skip_suffix_aux l with
       | None => forall i, nth i l true = true
       | Some l' => forall i, nth i l' true = nth i l true
       end.
  by case: skip_suffix_aux => [l'|] H; rw H //; case: i.
clear i; elim: l => [|b l IH] /=; first by case.
case E: (skip_suffix_aux l) IH => [l'|] /= IH.
- by move=> -[|j] //=.
- case: b => /= -[|j] //=.
  by rw IH; case: j.
Qed.

(** An erased parameter of a compiled body does not occur in it. *)
Lemma body_mask_dead lb i :
  mask_keep (body_mask lb) i = false ->
  exists ids b, lb = Llam ids b /\ i < #|ids| /\ occurs (#|ids| - 1 - i) b = false.
Proof.
case: lb; try by rw /mask_keep /body_mask /=; case: i.
move=> ids b; rw /mask_keep /body_mask /= nth_skip_suffix nth_map_seq => H.
exists ids, b; split => //.
move: H; case: (Nat.ltb_spec i #|ids|) => // Hi H.
split => //.
by rw (_ : #|ids| - 1 - i = #|ids| - (0 + i) - 1); first lia.
Qed.

End CTable.
