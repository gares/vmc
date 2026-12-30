(** * Reduction of primitive operations, and conversion extended with it

    MetaRocq has the literals of primitive integers
    ([tPrim (primInt; primIntModel i)], abbreviated [tInt i]) and types
    them ([type_Prim]), but it has no reduction rule for the primitive
    operations: TemplateRocq quotes a [Primitive] constant as an axiom (a
    [constant_body] without body, [warn_primitive_turned_into_axiom]).
    This file adds those rules, as the kernel has them ([primred.ml],
    [CClosure]'s reduction of primitives), and the reduction and
    conversion relations extended with them, which become the conclusion
    of the main theorems.

    ** The table ([prim_table])

    Which constants are primitive operations is not visible in a MetaRocq
    environment, so it is a parameter: [pt_op kn = Some op] when Rocq
    declares [kn] as [Primitive op] (the [const_body = Primitive op] that
    [Genlambda.lambda_of_app] reads). The table also names the inductive
    types registered for the results, as the kernel's retroknowledge
    does ([Retroknowledge.retro_bool], [retro_cmp], [retro_carry],
    [retro_pair]): [pt_bool], [pt_cmp], [pt_carry] and [pt_pair], and the
    constant of the type [int] ([retro_int63]): [pt_int]. As in
    [Primred.add_retroknowledge] ([Register_ind]), the result [true] is
    the first constructor of [pt_bool] and [false] the second; [Eq], [Lt],
    [Gt] are the three constructors of [pt_cmp] in this order; [C0], [C1]
    those of [pt_carry], [pair] the one of [pt_pair]; a carry or a pair is
    the constructor applied to the parameters [int] and to the integers,
    as [CClosure.mkCarry] and [mkIntPair] build it (cClosure.ml:1356-1362)
    ([prim_res_term]).

    It is a type class so that the many statements that mention the
    translation ([Translate.lambda_of_term], which reads [pt_op], and
    everything built on it) take it as an implicit argument, found in the
    context: a section declares it once ([Context `{prim_table}]).

    The well-formedness of a table in an environment
    ([prim_table_wf]) is a hypothesis of the main theorems:
    - the type [int] is registered ([primitive_constant Σ primInt]) with
      the invariants that [type_Prim] requires;
    - each constant of the table is declared, without body, monomorphic,
      with the type of its operation ([prim_op_type]: [prim_arity op]
      arguments [int], and the result [int], [bool], [comparison],
      [carry int] or [prod int int]);
    - [pt_int] is the constant of [primitive_constant Σ primInt];
    - [pt_bool] is a monomorphic inductive type without parameter nor
      index, with two constructors without argument named [true] and
      [false], in this order, and [pt_cmp] one with three named [Eq], [Lt],
      [Gt]: the checks of [Safe_typing.register_inductive]
      (safe_typing.ml:1859-1910, [PIT_bool], [PIT_cmp]). With all
      constructors constant, the constructor of index [c] has the tag [c],
      which is what the C code assumes ([rocq_true = Val_int(0)],
      [rocq_false = Val_int(1)], [rocq_Eq], [rocq_Lt], [rocq_Gt] =
      [Val_int(0)], [Val_int(1)], [Val_int(2)]: rocq_values.h:34-41);
    - when the table has an operation with a carry (a pair) result,
      [pt_carry] is a monomorphic inductive type with one parameter in a
      sort and two constructors [C0], [C1] of one argument of the type of
      the parameter ([registered_carry]); [pt_pair] one with two
      parameters and one constructor [pair] of two arguments
      ([registered_pair]): [PIT_carry], [PIT_pair] of
      [Safe_typing.register_inductive]. The VM builds [C0 i] as a block of
      tag 1 ([rocq_tag_C0]), [C1 i] of tag 2, [pair i j] of tag 1
      ([rocq_tag_pair]), the tags of these constructors
      (rocq_values.h:34-36). The condition is conditional so that a table
      without such operations needs no such types.

    What is trusted beyond these hypotheses: that the table lists the
    primitive operations of the terms the theorems are applied to. A
    constant that Rocq declares [Primitive] but that is not in the table
    is translated by the model as an axiom ([Lconst]) while Rocq compiles
    it to a [CHECK*] instruction; such terms are outside the fragment
    ([Fragment.v]).

    ** The rules ([prim_step])

    One head rule per operation: the constant applied to as many
    literals as its arity reduces to the literal, boolean or comparison
    the operation computes ([PrimOps.prim_op_eval], the kernel's
    functions). Primitive operations are monomorphic constants: Rocq
    declares them with an empty universe context, and [prim_table_wf]
    requires [cst_universes = Monomorphic_ctx], so a well-typed reference
    to one has the empty universe instance. The rule is stated for that
    instance only ([tConst kn []]); the kernel does not look at the
    instance, which makes no difference on well-typed terms. The
    translation ([Translate.lambda_of_const]) also translates only
    references with the empty instance, for every constant. Extra
    arguments are handled by the congruence rules (the head
    [mkApps (tConst kn []) (map tInt is)] reduces under [tApp]).

    ** The extended relations, and why this shape

    - [red1p], [redp] ([Σ ;;; Γ |- t ⇝p* u]): MetaRocq's [red1] plus the
      head rule, closed under every one-hole context ([PCUICPosition]'s
      stacks, as [ConvEta.convη_ctx]), and its reflexive transitive
      closure. Evaluation (Lambda/Denote.v) is sound with respect to it.
    - [convSpecηp] ([Σ ;;; Γ |- t =ηp u]): generated by [convSpecη] (one
      rule, [convηp_eta]) and the head rule, under symmetry, transitivity
      (with the well-scopedness conditions of [convη_trans]) and the same
      congruence rule as [convSpecη].
    - [cumulSpecηp] ([≤ηp]) and [pbηp pb]: as [CumulEta.v], with
      [convSpecηp] for [convSpecη].

    The old relations are included by one constructor
    ([convSpecη_convSpecηp], [pbη_pbηp], [red_redp]), so every existing
    proof that concludes [=η], [≤η] or [red] is reused as it is, and only
    the steps that need the new rule are new. Adding a constructor to
    [convSpecη] itself was the alternative; it would change a relation
    that [EtaInv.eta_inv] and [ConvEtaWeak] are about and every
    induction on it. Since the primitive literals and the results of the
    rules are closed terms, the new rule needs no scoping condition.

    ** Facts later layers need

    Congruences (from the context rules), the inclusions above, the
    passage from reduction to conversion ([redp_convSpecηp]), and type
    preservation by the head rule under [prim_table_wf]
    ([prim_step_typing]), which MetaRocq's [PCUICSR] does not cover.
    MetaRocq's typing is not preserved by [⇝p] under a context (see the
    end of the file): the development types terms with the extended
    typing of RewTyping.v. *)

From Stdlib Require Import ssreflect ssrfun ssrbool.
From Stdlib Require Import List.
From Corelib Require Import PrimInt63.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive PCUICLiftSubst
     PCUICOnFreeVars PCUICTyping PCUICReduction PCUICCumulativitySpec
     PCUICWellScopedCumulativity PCUICConversion PCUICPosition PCUICClosedTyp
     PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICInversion PCUICArities PCUICSpine
     PCUICValidity PCUICFirstorder PCUICClosed PCUICEquality.
From Equations.Type Require Import Relation Relation_Properties.
From Equations Require Import Equations.
From VMC.Spec Require Import PrimOps ArrOps ConvEta CumulEta ConvEtaWeak.
From VMC.Util Require Import Lists.
From VMC.Util Require Import Pcuic.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The table *)

Class prim_table : Type := {
  (** [Some op] when the constant is declared [Primitive op] *)
  pt_op : kername -> option prim_op;
  (** the inductive registered as [kernel.ind_bool] *)
  pt_bool : inductive;
  (** the inductive registered as [kernel.ind_cmp] *)
  pt_cmp : inductive;
  (** the type [int] ([Retroknowledge.retro_int63]): the parameter of the
      carry and pair results ([CClosure]'s [fint], the constant at the
      empty instance) *)
  pt_int : kername;
  (** the inductive registered as [kernel.ind_carry] *)
  pt_carry : inductive;
  (** the inductive registered as [kernel.ind_pair] *)
  pt_pair : inductive;
  (** [Some op] when the constant is declared [Primitive op] for an
      operation on arrays *)
  pt_arr_op : kername -> option arr_op;
  (** the type [array] ([Retroknowledge.retro_array]) *)
  pt_array : kername;
  (** a constant is declared as one primitive at most *)
  pt_op_arr_op kn : pt_op kn <> None -> pt_arr_op kn = None }.

(** The table of an environment without primitive operations, for tests. *)
Definition no_prims : prim_table :=
  {| pt_op := fun _ => None;
     pt_bool := {| inductive_mind := (MPfile [], ""); inductive_ind := 0 |};
     pt_cmp := {| inductive_mind := (MPfile [], ""); inductive_ind := 0 |};
     pt_int := (MPfile [], "");
     pt_carry := {| inductive_mind := (MPfile [], ""); inductive_ind := 0 |};
     pt_pair := {| inductive_mind := (MPfile [], ""); inductive_ind := 0 |};
     pt_arr_op := fun _ => None;
     pt_array := (MPfile [], "");
     pt_op_arr_op _ _ := erefl |}.

Section Table.
Context `{PT : prim_table}.

(** The term of a result ([Primred]'s [E.mkInt], [E.mkBool],
    [E.mkCmp], [E.mkCarry], [E.mkIntPair]). A carry or a pair is the
    constructor applied to its parameters, the type [int] ([pt_int] at the
    empty instance: [CClosure]'s [fint]), and to its fields: [mkCarry env
    b e = mkFApp (if b then fC1 else fC0) [|fint; e|]], [mkIntPair env e1
    e2 = mkFApp fPair [|fint; fint; e1; e2|]] (cClosure.ml:1356-1362).
    The constructors are at the empty universe instance, as [fC0], [fC1],
    [fPair] ([mk_construct]): [carry] and [prod] are template polymorphic
    in Rocq, monomorphic in MetaRocq (TemplateRocq quotes a template
    inductive at its default universes). *)
Definition prim_res_term (r : prim_res) : term :=
  match r with
  | PRint i => tInt i
  | PRbool true => tConstruct pt_bool 0 []
  | PRbool false => tConstruct pt_bool 1 []
  | PRcmp Eq => tConstruct pt_cmp 0 []
  | PRcmp Lt => tConstruct pt_cmp 1 []
  | PRcmp Gt => tConstruct pt_cmp 2 []
  | PRcarry (C0 i) => mkApps (tConstruct pt_carry 0 []) [tConst pt_int []; tInt i]
  | PRcarry (C1 i) => mkApps (tConstruct pt_carry 1 []) [tConst pt_int []; tInt i]
  | PRpair (i, j) =>
      mkApps (tConstruct pt_pair 0 []) [tConst pt_int []; tConst pt_int []; tInt i; tInt j]
  end.

(** The type of the results of a kind. *)
Definition prim_kind_type (kint : kername) (k : prim_res_kind) : term :=
  match k with
  | PKint => tConst kint []
  | PKbool => tInd pt_bool []
  | PKcmp => tInd pt_cmp []
  | PKcarry => mkApps (tInd pt_carry []) [tConst kint []]
  | PKpair => mkApps (tInd pt_pair []) [tConst kint []; tConst kint []]
  end.

(** The type of an operation: [int -> .. -> int -> R], with [prim_arity
    op] arguments ([CPrimitives.types]). *)
Definition prim_op_type (kint : kername) (op : prim_op) : term :=
  Nat.iter (prim_arity op) (tImpl (tConst kint []))
    (prim_kind_type kint (prim_res_kind_of op)).

(** An inductive registered for results: no parameter, no index, one
    constructor without argument per name, in this order
    ([Safe_typing.register_inductive]). *)
Definition registered_ind (Σ : global_env) (ind : inductive) (names : list ident) : Prop :=
  exists mib oib,
    declared_inductive Σ ind mib oib /\
    ind_npars mib = 0 /\ ind_params mib = [] /\ ind_universes mib = Monomorphic_ctx /\
    ind_indices oib = [] /\
    map cstr_name (ind_ctors oib) = names /\
    Forall (fun c => cstr_args c = [] /\ cstr_indices c = []) (ind_ctors oib).

(** The inductive registered as [kernel.ind_carry]: one parameter, a
    [Type], two constructors [C0] and [C1] of one argument of the type of
    the parameter, no index ([PIT_carry], safe_typing.ml:1866-1882). In
    PCUIC, the argument [A] of a constructor is typed in the context of
    the parameters: [tRel 0]. Non-constant constructors of index [c] get
    the tag [c + 1] (tag 0 is the accumulators'): [rocq_tag_C0 = 1],
    [rocq_tag_C1 = 2] (rocq_values.h:34-35). *)
Definition registered_carry (Σ : global_env) (ind : inductive) : Prop :=
  exists mib oib na u,
    declared_inductive Σ ind mib oib /\
    ind_npars mib = 1 /\ ind_params mib = [vass na (tSort (sType u))] /\
    ind_universes mib = Monomorphic_ctx /\ ind_indices oib = [] /\
    map cstr_name (ind_ctors oib) = ["C0"; "C1"]%bs /\
    Forall (fun c => (exists na', cstr_args c = [vass na' (tRel 0)]) /\ cstr_indices c = [])
      (ind_ctors oib).

(** The inductive registered as [kernel.ind_pair]: two parameters [A],
    [B], [Type]s, one constructor [pair] of two arguments of types [A] and
    [B], no index ([PIT_pair], safe_typing.ml:1883-1898). The arguments
    [a : A] and [b : B] are, innermost first, [b : tRel 1] (below [a],
    [B]) and [a : tRel 1] (below [B], [A]). Its tag is
    [rocq_tag_pair = 1] (rocq_values.h:36). *)
Definition registered_pair (Σ : global_env) (ind : inductive) : Prop :=
  exists mib oib naA naB uA uB,
    declared_inductive Σ ind mib oib /\
    ind_npars mib = 2 /\
    ind_params mib = [vass naB (tSort (sType uB)); vass naA (tSort (sType uA))] /\
    ind_universes mib = Monomorphic_ctx /\ ind_indices oib = [] /\
    map cstr_name (ind_ctors oib) = ["pair"]%bs /\
    Forall (fun c => (exists na nb, cstr_args c = [vass nb (tRel 1); vass na (tRel 1)]) /\
                     cstr_indices c = [])
      (ind_ctors oib).

(** The universe variable of the operations on arrays, polymorphic in
    one universe ([array_uctx]), and the type [array A] at a universe. *)
Definition arr_univ : Universe.t := Universe.of_level (Level.lvar 0).

Definition arr_type_term (karr : kername) (u : Universe.t) (A : term) : term :=
  tApp (tConst karr [u]) A.

(** The type of an operation on arrays ([CPrimitives.types],
    cPrimitives.ml:373-384), [∀ A : Type@{u}, ..], with anonymous
    binders; a declaration has it up to the names ([ptw_arr_op]). *)
Definition arr_op_type (kint karr : kername) (op : arr_op) : term :=
  let an := {| binder_name := nAnon; binder_relevance := Relevant |} in
  let int := tConst kint [] in
  let arr := arr_type_term karr arr_univ in
  tProd an (tSort (sType arr_univ))
    match op with
    | Arraymake => tProd an int (tProd an (tRel 1) (arr (tRel 2)))
    | Arrayget => tProd an (arr (tRel 0)) (tProd an int (tRel 2))
    | Arraydefault => tProd an (arr (tRel 0)) (tRel 1)
    | Arrayset => tProd an (arr (tRel 0)) (tProd an int (tProd an (tRel 2) (arr (tRel 3))))
    | Arraycopy => tProd an (arr (tRel 0)) (arr (tRel 1))
    | Arraylength => tProd an (arr (tRel 0)) int
    end.

(** [arr_op_type] with the given binders and universe, and the binder of
    the [k]-th product of a type: a type equal to [arr_op_type] up to
    names is [arr_op_type] with its own binders ([arr_op_type_upto]). *)
Definition arr_op_type_n (n0 n1 n2 n3 : aname) (kint karr : kername) (w : Universe.t)
    (op : arr_op) : term :=
  let int := tConst kint [] in
  let arr := arr_type_term karr w in
  tProd n0 (tSort (sType w))
    match op with
    | Arraymake => tProd n1 int (tProd n2 (tRel 1) (arr (tRel 2)))
    | Arrayget => tProd n1 (arr (tRel 0)) (tProd n2 int (tRel 2))
    | Arraydefault => tProd n1 (arr (tRel 0)) (tRel 1)
    | Arrayset => tProd n1 (arr (tRel 0)) (tProd n2 int (tProd n3 (tRel 2) (arr (tRel 3))))
    | Arraycopy => tProd n1 (arr (tRel 0)) (arr (tRel 1))
    | Arraylength => tProd n1 (arr (tRel 0)) int
    end.

Fixpoint prod_name (k : nat) (T : term) : aname :=
  match T, k with
  | tProd na _ _, 0 => na
  | tProd _ _ B, S k => prod_name k B
  | _, _ => {| binder_name := nAnon; binder_relevance := Relevant |}
  end.

Local Ltac upto_inv :=
  repeat match goal with H : eq_term_upto_univ_napp _ _ _ _ _ _ (_ _) |- _ => depelim H end;
  repeat match goal with H : cmp_universe_instance _ _ _ |- _ =>
    rw /cmp_universe_instance in H; depelim H end;
  repeat match goal with H : Forall2 _ _ _ |- _ => depelim H end;
  by subst.

Lemma arr_op_type_upto kint karr op T : upto_names' T (arr_op_type kint karr op) ->
  T = arr_op_type_n (prod_name 0 T) (prod_name 1 T) (prod_name 2 T) (prod_name 3 T)
        kint karr arr_univ op.
Proof.
  case: op; rw /arr_op_type /arr_type_term => h.
  - upto_inv.
  - upto_inv.
  - upto_inv.
  - upto_inv.
  - upto_inv.
  - upto_inv.
Qed.

Lemma arr_univ_inst (v : Universe.t) : subst_instance_universe [v] arr_univ = v.
Proof. exact: (PCUICUnivSubstitutionConv.subst_instance_make'_make [v] (Level.lvar 0)). Qed.

Lemma arr_op_type_n_inst n0 n1 n2 n3 kint karr op (v : Universe.t) :
  subst_instance [v] (arr_op_type_n n0 n1 n2 n3 kint karr arr_univ op) =
  arr_op_type_n n0 n1 n2 n3 kint karr v op.
Proof.
  case: op; rw /arr_op_type_n /arr_type_term /= /subst_instance /= /subst_instance_instance /=.
  all: rw arr_univ_inst.
  all: by rw -[arr_univ@[[v]]]/(subst_instance_universe [v] arr_univ) arr_univ_inst.
Qed.

(** The table has an operation on arrays. *)
Definition pt_has_arr_op : Prop := exists kn op, pt_arr_op kn = Some op.

(** Some operation of the table returns a result of kind [k]. *)
Definition pt_has_kind (k : prim_res_kind) : Prop :=
  exists kn op, pt_op kn = Some op /\ prim_res_kind_of op = k.

(** The table has an operation. *)
Definition pt_has_op : Prop := exists kn op, pt_op kn = Some op.

Lemma pt_has_kind_op k : pt_has_kind k -> pt_has_op.
Proof. by move=> [kn [op [e _]]]; exists kn, op. Qed.

(** The requirements on [int] hold only when the table has an operation:
    the table without operation fits any environment, where [int] may be
    registered without being declared (a quoted environment has only the
    declarations a term depends on). *)
Record prim_table_wf (Σ : global_env) : Prop := {
  ptw_int kint : pt_has_op -> primitive_constant Σ primInt = Some kint ->
    exists cb, declared_constant Σ kint cb /\ primitive_invariants primInt cb;
  ptw_op kn op : pt_op kn = Some op ->
    exists kint cb,
      primitive_constant Σ primInt = Some kint /\
      declared_constant Σ kn cb /\ cst_body cb = None /\
      cst_universes cb = Monomorphic_ctx /\ cst_type cb = prim_op_type kint op;
  ptw_int_name kint : pt_has_op -> primitive_constant Σ primInt = Some kint -> kint = pt_int;
  (** The registered inductives are needed only when the table has an
      operation that returns one *)
  ptw_bool : pt_has_kind PKbool -> registered_ind Σ pt_bool ["true"; "false"]%bs;
  ptw_cmp : pt_has_kind PKcmp -> registered_ind Σ pt_cmp ["Eq"; "Lt"; "Gt"]%bs;
  ptw_carry : pt_has_kind PKcarry -> registered_carry Σ pt_carry;
  ptw_pair : pt_has_kind PKpair -> registered_pair Σ pt_pair;
  (** An operation on arrays is declared without body, polymorphic in one
      universe, with its type up to the names of the binders *)
  ptw_arr_op kn op : pt_arr_op kn = Some op ->
    exists kint cb,
      primitive_constant Σ primInt = Some kint /\
      declared_constant Σ kn cb /\ cst_body cb = None /\
      cst_universes cb = Polymorphic_ctx array_uctx /\
      ∥ upto_names' (cst_type cb) (arr_op_type kint pt_array op) ∥;
  (** With an operation on arrays, [int] and [array] are registered *)
  ptw_arr_int kint : pt_has_arr_op -> primitive_constant Σ primInt = Some kint ->
    kint = pt_int /\ exists cb, declared_constant Σ kint cb /\ primitive_invariants primInt cb;
  ptw_array : pt_has_arr_op ->
    primitive_constant Σ primArray = Some pt_array /\
    exists cb, declared_constant Σ pt_array cb /\ primitive_invariants primArray cb }.

(** ** The head rules *)

(** The views of terms as integers and as arrays of [arr_eval]: a literal.
    An array literal is seen only up to the length bound of the kernel's
    typing ([max_length], typeops.ml:794-796). *)
Definition term_int (t : term) : option int :=
  match t with
  | tPrim (primInt; primIntModel i) => Some i
  | _ => None
  end.

Definition term_arr (t : term) : option (list term * term) :=
  match t with
  | tPrim (primArray; primArrayModel a) =>
      if Nat.leb (length a.(array_value)) max_length_nat
      then Some (a.(array_value), a.(array_default)) else None
  | _ => None
  end.

(** An array literal. *)
Definition arr_lit (u : Universe.t) (ty d : term) (l : list term) : term :=
  tPrim (primArray; primArrayModel
    {| array_universe := u; array_type := ty; array_default := d; array_value := l |}).

(** The term of a result. A new array is a literal at the universe and
    the type parameter of the operation, not those of its argument, as
    the kernel builds it ([mkArray env u t' ty], primred.ml:383-410),
    also for [set] out of bounds. *)
Definition arr_res_term (u : Universe.t) (A : term) (r : arr_res term) : term :=
  match r with
  | ARval v => v
  | ARint i => tInt i
  | ARarr l d => arr_lit u A d l
  end.

(** The rules of the operations on arrays: the constant at an instance
    [[u]], applied to its type parameter and its real arguments. *)
Inductive arr_step : term -> term -> Type :=
| arr_step_intro kn op u A args r :
    pt_arr_op kn = Some op -> arr_eval term_int term_arr op args = Some r ->
    arr_step (mkApps (tConst kn [u]) (A :: args)) (arr_res_term u A r).

Inductive prim_step : term -> term -> Type :=
| prim_step_intro kn op xs r :
    pt_op kn = Some op -> prim_op_eval op xs = Some r ->
    prim_step (mkApps (tConst kn []) (map (fun i => tInt i) xs)) (prim_res_term r)
| prim_step_arr t u :
    arr_step t u -> prim_step t u.

(** ** Extended one-step and multi-step reduction *)

Inductive red1p (Σ : global_env) (Γ : context) : term -> term -> Type :=
| red1p_red1 t u : red1 Σ Γ t u -> red1p Σ Γ t u
| red1p_prim t u : prim_step t u -> red1p Σ Γ t u
| red1p_ctx (π : stack) t u :
    red1p Σ (Γ ,,, stack_context π) t u -> red1p Σ Γ (zipc t π) (zipc u π).

Definition redp (Σ : global_env) (Γ : context) : term -> term -> Type :=
  clos_refl_trans (red1p Σ Γ).

(** [arr_eval] on related arguments: a relation that keeps the integer
    literals and relates array literals to array literals with related
    elements and defaults gives related results. *)
Definition arr_res_rel (Rel : term -> term -> Type) (r r' : arr_res term) : Type :=
  match r, r' with
  | ARval v, ARval v' => Rel v v'
  | ARint i, ARint i' => i = i'
  | ARarr l d, ARarr l' d' => All2 Rel l l' × Rel d d'
  | _, _ => False
  end.

Lemma All2_nth_rel {A} (Rel : A -> A -> Type) l l' d d' n :
  All2 Rel l l' -> Rel d d' -> Rel (nth n l d) (nth n l' d').
Proof. by move=> h hd; elim: h n => [|x y l0 l0' hxy _ ih] [|n] //=. Qed.

Lemma All2_list_set {A} (Rel : A -> A -> Type) l l' n v v' :
  All2 Rel l l' -> Rel v v' -> All2 Rel (list_set l n v) (list_set l' n v').
Proof.
  move=> h hv; elim: h n => [|x y l0 l0' hxy h0 ih] [|n] /=;
    [exact: All2_nil|exact: All2_nil|exact: All2_cons hv h0|exact: All2_cons hxy (ih n)].
Qed.

Lemma All2_repeat {A} (Rel : A -> A -> Type) v v' n :
  Rel v v' -> All2 Rel (repeat v n) (repeat v' n).
Proof. by move=> hv; elim: n => [|n ih] /=; constructor. Qed.

Lemma arr_eval_rel (Rel : term -> term -> Type) op args args' r :
  (forall t t' i, Rel t t' -> term_int t = Some i -> term_int t' = Some i) ->
  (forall t t' l d, Rel t t' -> term_arr t = Some (l, d) ->
     ∑ l' d', term_arr t' = Some (l', d') × All2 Rel l l' × Rel d d') ->
  All2 Rel args args' -> arr_eval term_int term_arr op args = Some r ->
  ∑ r', arr_eval term_int term_arr op args' = Some r' × arr_res_rel Rel r r'.
Proof.
  move=> hi ha h; case: op; case: h => [|a a' ? ? hra [|b b' ? ? hrb [|c c' ? ? hrc [|? ? ? ? _ _]]]] //=.
  - case E: (term_int a) => [n|] // [<-]; rw (hi _ _ _ hra E).
    by eexists; split; first reflexivity; split => //; exact: All2_repeat.
  - case E: (term_arr a) => [[l d]|] //; case Eb: (term_int b) => [i|] // [<-].
    have [l' [d' [E' [hl hd]]]] := ha _ _ _ _ hra E; rw E' (hi _ _ _ hrb Eb).
    by eexists; split; first reflexivity; exact: All2_nth_rel.
  - case E: (term_arr a) => [[l d]|] // [<-].
    have [l' [d' [E' [hl hd]]]] := ha _ _ _ _ hra E; rw E'.
    by eexists; split; first reflexivity.
  - case E: (term_arr a) => [[l d]|] //; case Eb: (term_int b) => [i|] // [<-].
    have [l' [d' [E' [hl hd]]]] := ha _ _ _ _ hra E; rw E' (hi _ _ _ hrb Eb).
    by eexists; split; first reflexivity; split => //; exact: All2_list_set.
  - case E: (term_arr a) => [[l d]|] // [<-].
    have [l' [d' [E' [hl hd]]]] := ha _ _ _ _ hra E; rw E'.
    by eexists; split; first reflexivity.
  - case E: (term_arr a) => [[l d]|] // [<-].
    have [l' [d' [E' [hl hd]]]] := ha _ _ _ _ hra E; rw E'.
    by eexists; split; first reflexivity; rw /= /arr_length (All2_length hl).
Qed.

(** The result of a rule on arrays is a subterm of its left-hand side or
    built from its subterms. *)
Lemma arr_step_on_free_vars P t u : arr_step t u -> on_free_vars P t -> on_free_vars P u.
Proof.
  case=> kn op u0 A args r _ hev; rw on_free_vars_mkApps /= => /andP [hA hargs].
  pose Rel x y := ((x = y) * on_free_vars P x)%type.
  have hall : All2 Rel args args.
  { by elim: args hargs {hev} => //= x xs ih /andP [hx hxs]; constructor; [split|exact: ih]. }
  have hi : forall t t' i, Rel t t' -> term_int t = Some i -> term_int t' = Some i.
  { by move=> ? ? ? [<- _]. }
  have ha : forall t t' l d, Rel t t' -> term_arr t = Some (l, d) ->
    ∑ l' d', term_arr t' = Some (l', d') × All2 Rel l l' × Rel d d'.
  { move=> t0 t' l d [<- ht] E; exists l, d; split => //.
    case: t0 ht E => //= -[tag m]; case: m => //= a; case: ifP => // _.
    move=> /andP [/andP [hl hd] _] [<- <-]; split; last by split.
    by elim: (array_value a) hl => //= x xs ih /andP [hx hxs]; constructor; [split|exact: ih]. }
  have [r' [hev' hr]] := arr_eval_rel Rel op args args r hi ha hall hev.
  rw hev in hev'; case: hev' hr => <-; case: r {hev} => [v [_ hv]|i _|l d [hl [_ hd]]] //=.
  change (forallb (on_free_vars P) l && on_free_vars P d && on_free_vars P A).
  rw hA hd !andbT.
  by elim: hl => //= x y l0 l0' [e hx] _ ih; subst y; rw hx ih.
Qed.

End Table.

(** The table [no_prims] has no operation: it agrees with any environment. *)
Lemma no_prims_wf (Σ : global_env) : @prim_table_wf no_prims Σ.
Proof.
have Hn : ~ @pt_has_op no_prims by move=> [kn [op E]].
have Ha : ~ @pt_has_arr_op no_prims by move=> [kn [op E]].
by split=> [kint /Hn|kn op|kint /Hn|[kn [op [E _]]]|[kn [op [E _]]]|[kn [op [E _]]]|[kn [op [E _]]]
           |kn op|kint /Ha|/Ha].
Qed.

Notation " Σ ;;; Γ |- t ⇝p u " := (red1p Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.
Notation " Σ ;;; Γ |- t ⇝p* u " := (redp Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

(** ** Extended conversion and cumulativity *)

Inductive convSpecηp `{PT : prim_table} {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) : term -> term -> Type :=
| convηp_eta t u :
    Σ ;;; Γ |- t =η u ->
    convSpecηp Σ Γ t u
| convηp_prim t u :
    prim_step t u ->
    convSpecηp Σ Γ t u
| convηp_sym t u :
    convSpecηp Σ Γ t u ->
    convSpecηp Σ Γ u t
| convηp_trans t u v :
    is_closed_context Γ -> is_open_term Γ u ->
    convSpecηp Σ Γ t u ->
    convSpecηp Σ Γ u v ->
    convSpecηp Σ Γ t v
| convηp_ctx (π : stack) t u :
    convSpecηp Σ (Γ ,,, stack_context π) t u ->
    convSpecηp Σ Γ (zipc t π) (zipc u π).

Notation " Σ ;;; Γ |- t =ηp u " := (@convSpecηp _ _ Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

Inductive cumulSpecηp `{PT : prim_table} {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) : term -> term -> Type :=
| cumulηp_conv t u :
    Σ ;;; Γ |- t =ηp u ->
    cumulSpecηp Σ Γ t u
| cumulηp_spec t u :
    Σ ;;; Γ |- t <=s u ->
    cumulSpecηp Σ Γ t u
| cumulηp_trans t u v :
    is_closed_context Γ -> is_open_term Γ u ->
    cumulSpecηp Σ Γ t u ->
    cumulSpecηp Σ Γ u v ->
    cumulSpecηp Σ Γ t v.

Notation " Σ ;;; Γ |- t ≤ηp u " := (@cumulSpecηp _ _ Σ Γ t u)
  (at level 50, Γ, t, u at next level) : type_scope.

(** The relation of a conversion problem: [=ηp] or [≤ηp]. *)
Definition pbηp `{PT : prim_table} {cf : checker_flags} (pb : conv_pb)
    (Σ : global_env_ext) (Γ : context) (t u : term) : Type :=
  match pb with
  | Conv => Σ ;;; Γ |- t =ηp u
  | Cumul => Σ ;;; Γ |- t ≤ηp u
  end.

(** ** Facts *)

Section Facts.
Context `{PT : prim_table} {cf : checker_flags} (Σ : global_env_ext).
Implicit Types (Γ : context) (t u v : term) (pb : conv_pb).

(** Inclusions of the old relations. *)
Lemma convSpecη_convSpecηp Γ t u : Σ ;;; Γ |- t =η u -> Σ ;;; Γ |- t =ηp u.
Proof. exact: convηp_eta. Qed.

Lemma cumulSpecη_cumulSpecηp Γ t u : Σ ;;; Γ |- t ≤η u -> Σ ;;; Γ |- t ≤ηp u.
Proof.
  elim=> {t u} [t u h|t u h|t u v hΓ hu _ ih1 _ ih2].
  - by apply: cumulηp_conv; apply: convηp_eta.
  - exact: cumulηp_spec.
  - exact: cumulηp_trans ih1 ih2.
Qed.

Lemma pbη_pbηp pb Γ t u : pbη pb Σ Γ t u -> pbηp pb Σ Γ t u.
Proof. by case: pb => /=; [exact: convSpecη_convSpecηp | exact: cumulSpecη_cumulSpecηp]. Qed.

Lemma red1_red1p Γ t u : red1 Σ Γ t u -> Σ ;;; Γ |- t ⇝p u.
Proof. exact: red1p_red1. Qed.

Lemma red_redp Γ t u : red Σ Γ t u -> Σ ;;; Γ |- t ⇝p* u.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: red1p_red1.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

Lemma prim_step_redp Γ t u : prim_step t u -> Σ ;;; Γ |- t ⇝p* u.
Proof. by move=> h; apply: rt_step; apply: red1p_prim. Qed.

Lemma redp_refl Γ t : Σ ;;; Γ |- t ⇝p* t.
Proof. exact: rt_refl. Qed.

Lemma redp_trans Γ t u v : Σ ;;; Γ |- t ⇝p* u -> Σ ;;; Γ |- u ⇝p* v -> Σ ;;; Γ |- t ⇝p* v.
Proof. exact: rt_trans. Qed.

(** Congruence of multi-step reduction under one context. *)
Lemma redp_ctx Γ π t u :
  Σ ;;; Γ ,,, stack_context π |- t ⇝p* u -> Σ ;;; Γ |- zipc t π ⇝p* zipc u π.
Proof.
  elim=> [x y h|x|x y z _ ih1 _ ih2].
  - by apply: rt_step; apply: red1p_ctx.
  - exact: rt_refl.
  - exact: rt_trans ih1 ih2.
Qed.

(** Congruences under one context entry that binds no variable. *)
Lemma redp_hole Γ se t u : stack_entry_context se = [] ->
  Σ ;;; Γ |- t ⇝p* u -> Σ ;;; Γ |- fill_hole t se ⇝p* fill_hole u se.
Proof.
move=> Hse H; apply: (redp_ctx Γ [se] t u).
by rw /stack_context /= Hse.
Qed.

Lemma redp_case_c Γ ci p c c' brs : Σ ;;; Γ |- c ⇝p* c' ->
  Σ ;;; Γ |- tCase ci p c brs ⇝p* tCase ci p c' brs.
Proof. exact: (redp_hole Γ (Case_discr ci p brs)). Qed.

Lemma redp_proj_c Γ p c c' : Σ ;;; Γ |- c ⇝p* c' -> Σ ;;; Γ |- tProj p c ⇝p* tProj p c'.
Proof. exact: (redp_hole Γ (Proj p)). Qed.

Lemma redp_mkApps_f Γ f f' l : Σ ;;; Γ |- f ⇝p* f' -> Σ ;;; Γ |- mkApps f l ⇝p* mkApps f' l.
Proof.
elim: l f f' => [|a l IH] f f' H //=; apply: IH.
exact: (redp_hole Γ (App_l a)).
Qed.

Lemma redp_mkApps Γ f f' l l' : Σ ;;; Γ |- f ⇝p* f' ->
  Forall2 (fun t t' => ∥ Σ ;;; Γ |- t ⇝p* t' ∥) l l' -> ∥ Σ ;;; Γ |- mkApps f l ⇝p* mkApps f' l' ∥.
Proof.
move=> Hf Hl; elim: Hl f f' Hf => [|a a' l0 l0' [Ha] _ IH] f f' Hf /=; first by constructor.
apply: IH; apply: (redp_trans Γ _ (tApp f' a)).
- exact: (redp_hole Γ (App_l a)).
- exact: (redp_hole Γ (App_r f')).
Qed.

(** The same facts, squashed. *)
Lemma sq_redp Γ {a b} : ∥ red Σ Γ a b ∥ -> ∥ Σ ;;; Γ |- a ⇝p* b ∥.
Proof. by move=> [H]; constructor; apply: red_redp. Qed.

Lemma sq_red1p Γ {a b} : red1 Σ Γ a b -> ∥ Σ ;;; Γ |- a ⇝p* b ∥.
Proof. by move=> H; apply: sq_redp; constructor; apply: red1_red. Qed.

Lemma sq_redp_refl Γ t : ∥ Σ ;;; Γ |- t ⇝p* t ∥.
Proof. by constructor; apply: redp_refl. Qed.

Lemma redp_sq_trans Γ {a b c} :
  ∥ Σ ;;; Γ |- a ⇝p* b ∥ -> ∥ Σ ;;; Γ |- b ⇝p* c ∥ -> ∥ Σ ;;; Γ |- a ⇝p* c ∥.
Proof. by move=> [H1] [H2]; constructor; apply: redp_trans H1 H2. Qed.

Lemma redp_fill Γ se t u :
  stack_entry_context se = [] ->
  ∥ Σ ;;; Γ |- t ⇝p* u ∥ -> ∥ Σ ;;; Γ |- fill_hole t se ⇝p* fill_hole u se ∥.
Proof. by move=> Hse [H]; constructor; apply: redp_hole. Qed.

Lemma redp_case_c_sq Γ ci p c c' brs :
  ∥ Σ ;;; Γ |- c ⇝p* c' ∥ -> ∥ Σ ;;; Γ |- tCase ci p c brs ⇝p* tCase ci p c' brs ∥.
Proof. exact: (redp_fill Γ (Case_discr ci p brs)). Qed.

Lemma redp_proj_c_sq Γ p c c' :
  ∥ Σ ;;; Γ |- c ⇝p* c' ∥ -> ∥ Σ ;;; Γ |- tProj p c ⇝p* tProj p c' ∥.
Proof. exact: (redp_fill Γ (Proj p)). Qed.

Lemma redp_prod_l Γ na A A' B :
  ∥ Σ ;;; Γ |- A ⇝p* A' ∥ -> ∥ Σ ;;; Γ |- tProd na A B ⇝p* tProd na A' B ∥.
Proof. exact: (redp_fill Γ (Prod_l na B)). Qed.

Lemma redp_mkApps_sq Γ f f' l l' :
  ∥ Σ ;;; Γ |- f ⇝p* f' ∥ -> Forall2 (fun a a' => ∥ Σ ;;; Γ |- a ⇝p* a' ∥) l l' ->
  ∥ Σ ;;; Γ |- mkApps f l ⇝p* mkApps f' l' ∥.
Proof. by move=> [Hf]; apply: redp_mkApps. Qed.

Lemma Forall2_sq_redp_refl Γ l : Forall2 (fun a a' => ∥ Σ ;;; Γ |- a ⇝p* a' ∥) l l.
Proof. by elim: l => [|a l IH]; constructor => //; apply: sq_redp_refl. Qed.

Lemma redp_mkApps_f_sq Γ l {f f'} :
  ∥ Σ ;;; Γ |- f ⇝p* f' ∥ -> ∥ Σ ;;; Γ |- mkApps f l ⇝p* mkApps f' l ∥.
Proof. by move=> [H]; constructor; apply: redp_mkApps_f. Qed.

Lemma convSpecηp_refl Γ t : Σ ;;; Γ |- t =ηp t.
Proof. by apply: convηp_eta; exact: convSpecη_refl. Qed.

Lemma convSpecηp_ctx Γ π t u :
  Σ ;;; Γ ,,, stack_context π |- t =ηp u -> Σ ;;; Γ |- zipc t π =ηp zipc u π.
Proof. exact: convηp_ctx. Qed.

Lemma pbηp_refl pb Γ t : pbηp pb Σ Γ t t.
Proof. by apply: pbη_pbηp; exact: pbη_refl. Qed.

Lemma convSpecηp_pbηp pb Γ t u : Σ ;;; Γ |- t =ηp u -> pbηp pb Σ Γ t u.
Proof. by case: pb => //=; exact: cumulηp_conv. Qed.

Lemma pbηp_trans pb Γ t u v :
  is_closed_context Γ -> is_open_term Γ u ->
  pbηp pb Σ Γ t u -> pbηp pb Σ Γ u v -> pbηp pb Σ Γ t v.
Proof. by case: pb => /=; [exact: convηp_trans | exact: cumulηp_trans]. Qed.

(** The literals and the results of the rules are closed. *)
Lemma prim_res_term_closed P r : on_free_vars P (prim_res_term r).
Proof. by case: r => [i|[]|[]|[]|[]]. Qed.

(** One-step extended reduction is included in extended conversion
    (without side condition, as [ConvEta.red1_convSpecη]). *)
Lemma red1p_convSpecηp Γ t u : Σ ;;; Γ |- t ⇝p u -> Σ ;;; Γ |- t =ηp u.
Proof.
  induction 1.
  - by apply: convηp_eta; exact: red1_convSpecη.
  - exact: convηp_prim.
  - by apply: convηp_ctx.
Qed.

(** ** Scoping *)

(** Extended reduction keeps well-scopedness: [red1_on_free_vars] for
    [red1], closed results for [prim_step], and, for the context rule,
    the context of the hole of a well-scoped [zipc t π] is well scoped
    ([ConvEtaWeak.on_free_vars_zipc]). *)
Lemma red1p_open {wfΣ : wf Σ} Γ t u :
  Σ ;;; Γ |- t ⇝p u -> is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u.
Proof.
  elim=> {Γ t u} [Γ t u h|Γ t u h|Γ π t u _ ih] hΓ ht.
  - by apply: (red1_on_free_vars h ht); rw on_free_vars_ctx_on_ctx_free_vars.
  - move: ht; case: h => [kn op xs r _ _ _|t' u' h ht]; first exact: prim_res_term_closed.
    exact: (arr_step_on_free_vars _ _ _ h ht).
  - have [h1 h2 _] := on_free_vars_zipc _ _ _ ht.
    have hΓ' : is_closed_context (Γ ,,, stack_context π) by rw on_free_vars_ctx_app hΓ h2.
    have ht' : is_open_term (Γ ,,, stack_context π) t.
    { by rw length_app -(on_free_vars_ext _ _ _ (shiftnP_add _ _ _)). }
    have := ih hΓ' ht'; move: ht.
    rw !is_open_term_closedn !closedn_zip length_app => /andP[-> _] /=.
    by rw Nat.add_comm.
Qed.

Lemma redp_open {wfΣ : wf Σ} Γ t u :
  is_closed_context Γ -> is_open_term Γ t -> Σ ;;; Γ |- t ⇝p* u -> is_open_term Γ u.
Proof.
  move=> hΓ + h; elim: h => [x y h|x|x y z _ ih1 _ ih2] hx //.
  - exact: red1p_open h hΓ hx.
  - exact: ih2 (ih1 hx).
Qed.

(** Multi-step: the well-scopedness conditions of transitivity, and
    [wf Σ] (reducts stay well scoped). *)
Lemma redp_convSpecηp {wfΣ : wf Σ} Γ t u :
  is_closed_context Γ -> is_open_term Γ t ->
  Σ ;;; Γ |- t ⇝p* u -> Σ ;;; Γ |- t =ηp u.
Proof.
  move=> hΓ + h; elim: h => [x y h|x|x y z h1 ih1 _ ih2] hx.
  - exact: red1p_convSpecηp.
  - exact: convSpecηp_refl.
  - have hy : is_open_term Γ y by exact: redp_open hΓ hx h1.
    by apply: (convηp_trans _ _ _ y _ hΓ hy); [apply: ih1|apply: ih2].
Qed.

(** Closure of [pbηp] under extended reduction of both sides. *)
Lemma pbηp_redp_both {wfΣ : wf Σ} pb Γ t u t' u' :
  is_closed_context Γ -> is_open_term Γ t -> is_open_term Γ u ->
  Σ ;;; Γ |- t ⇝p* t' -> Σ ;;; Γ |- u ⇝p* u' ->
  pbηp pb Σ Γ t' u' -> pbηp pb Σ Γ t u.
Proof.
  move=> hΓ ht hu rt ru h.
  have ht' : is_open_term Γ t' by exact: redp_open hΓ ht rt.
  have hu' : is_open_term Γ u' by exact: redp_open hΓ hu ru.
  apply: (pbηp_trans _ _ _ t' _ hΓ ht').
  { by apply: convSpecηp_pbηp; exact: redp_convSpecηp. }
  apply: (pbηp_trans _ _ _ u' _ hΓ hu' h).
  by apply: convSpecηp_pbηp; apply: convηp_sym; exact: redp_convSpecηp.
Qed.

(** ** Congruences of [=ηp] (as [ConvEta.v]) *)

Lemma convSpecηp_fill Γ se t u :
  Σ ;;; Γ ,,, stack_entry_context se |- t =ηp u ->
  Σ ;;; Γ |- fill_hole t se =ηp fill_hole u se.
Proof. by move=> h; apply: (convηp_ctx _ _ [se]) => /=; rw app_nil_r. Qed.

Lemma convSpecηp_eta Γ na A t :
  Σ ;;; Γ |- tLambda na A (tApp (lift0 1 t) (tRel 0)) =ηp t.
Proof. by apply: convηp_eta; exact: convSpecη_eta. Qed.

Lemma convSpecηp_App_l Γ t t' u :
  Σ ;;; Γ |- t =ηp t' -> Σ ;;; Γ |- tApp t u =ηp tApp t' u.
Proof. exact: (convSpecηp_fill _ (App_l u)). Qed.

Lemma convSpecηp_App_r Γ t u u' :
  Σ ;;; Γ |- u =ηp u' -> Σ ;;; Γ |- tApp t u =ηp tApp t u'.
Proof. exact: (convSpecηp_fill _ (App_r t)). Qed.

Lemma convSpecηp_Lambda_ty Γ na A A' t :
  Σ ;;; Γ |- A =ηp A' -> Σ ;;; Γ |- tLambda na A t =ηp tLambda na A' t.
Proof. exact: (convSpecηp_fill _ (Lambda_ty na t)). Qed.

Lemma convSpecηp_Lambda_bd Γ na A t t' :
  Σ ;;; Γ ,, vass na A |- t =ηp t' -> Σ ;;; Γ |- tLambda na A t =ηp tLambda na A t'.
Proof. exact: (convSpecηp_fill _ (Lambda_bd na A)). Qed.

Lemma convSpecηp_Prod_l Γ na A A' B :
  Σ ;;; Γ |- A =ηp A' -> Σ ;;; Γ |- tProd na A B =ηp tProd na A' B.
Proof. exact: (convSpecηp_fill _ (Prod_l na B)). Qed.

Lemma convSpecηp_Prod_r Γ na A B B' :
  Σ ;;; Γ ,, vass na A |- B =ηp B' -> Σ ;;; Γ |- tProd na A B =ηp tProd na A B'.
Proof. exact: (convSpecηp_fill _ (Prod_r na A)). Qed.

Lemma convSpecηp_Proj Γ p c c' :
  Σ ;;; Γ |- c =ηp c' -> Σ ;;; Γ |- tProj p c =ηp tProj p c'.
Proof. exact: (convSpecηp_fill _ (Proj p)). Qed.

Lemma convSpecηp_App Γ t t' u u' :
  is_closed_context Γ ->
  is_open_term Γ (tApp t u) -> is_open_term Γ (tApp t' u') ->
  Σ ;;; Γ |- t =ηp t' -> Σ ;;; Γ |- u =ηp u' ->
  Σ ;;; Γ |- tApp t u =ηp tApp t' u'.
Proof.
  move=> hΓ /= /andP[_ hu] /andP[ht' _] h1 h2.
  apply: (convηp_trans _ _ _ (tApp t' u) _ hΓ).
  - by rw /= ht' hu.
  - exact: convSpecηp_App_l.
  - exact: convSpecηp_App_r.
Qed.

Lemma convSpecηp_Lambda Γ na na' A A' t t' :
  is_closed_context Γ ->
  is_open_term Γ (tLambda na A t) -> is_open_term Γ (tLambda na' A' t') ->
  Σ ;;; Γ |- A =ηp A' -> Σ ;;; Γ ,, vass na A |- t =ηp t' ->
  Σ ;;; Γ |- tLambda na A t =ηp tLambda na' A' t'.
Proof.
  move=> hΓ /= /andP[hA _] /andP[hA' ht'] h1 h2.
  apply: (convηp_trans _ _ _ (tLambda na A t') _ hΓ).
  { by rw /= hA ht'. }
  { exact: convSpecηp_Lambda_bd. }
  apply: (convηp_trans _ _ _ (tLambda na A' t') _ hΓ).
  { by rw /= hA' ht'. }
  { exact: convSpecηp_Lambda_ty. }
  exact: convηp_eta (convη_rel _ _ _ _ (relevance_Lambda _ _ _ _)).
Qed.

Lemma convSpecηp_Prod Γ na na' A A' B B' :
  is_closed_context Γ ->
  is_open_term Γ (tProd na A B) -> is_open_term Γ (tProd na' A' B') ->
  Σ ;;; Γ |- A =ηp A' -> Σ ;;; Γ ,, vass na A |- B =ηp B' ->
  Σ ;;; Γ |- tProd na A B =ηp tProd na' A' B'.
Proof.
  move=> hΓ /= /andP[hA _] /andP[hA' hB'] h1 h2.
  apply: (convηp_trans _ _ _ (tProd na A B') _ hΓ).
  { by rw /= hA hB'. }
  { exact: convSpecηp_Prod_r. }
  apply: (convηp_trans _ _ _ (tProd na A' B') _ hΓ).
  { by rw /= hA' hB'. }
  { exact: convSpecηp_Prod_l. }
  exact: convηp_eta (convη_rel _ _ _ _ (relevance_Prod _ _ _ _)).
Qed.

(** Changing the elements of a list one by one ([ConvEta.convSpecη_list]). *)
Lemma convSpecηp_list {A : Type} Γ (F : list A -> term) (R : A -> A -> Type)
    (Q : A -> bool) l l' :
  is_closed_context Γ ->
  (forall m, #|m| = #|l| -> forallb Q m -> is_open_term Γ (F m)) ->
  forallb Q l -> forallb Q l' ->
  All2 R l l' ->
  (forall l1 l1' x x' l2, All2 R l1 l1' -> R x x' -> l = l1 ++ x :: l2 ->
     Σ ;;; Γ |- F (l1' ++ x :: l2) =ηp F (l1' ++ x' :: l2)) ->
  Σ ;;; Γ |- F l =ηp F l'.
Proof.
  move=> hΓ + + + hl; elim: hl F => [|x x' l1 l1' hx hl ih] F hF hQ hQ' hstep.
  - exact: convSpecηp_refl.
  - move: hQ hQ' => /= /andP[_ hQ] /andP[hx' hQ'].
    apply: (convηp_trans _ _ _ (F (x' :: l1))).
    + exact: hΓ.
    + by apply: hF => //=; rw hx'.
    + exact: (hstep [] [] x x' l1).
    + apply: (ih (fun m => F (x' :: m))) => //.
      * by move=> m hm hm'; apply: hF => /=; [rw hm|rw hx'].
      * move=> l2 l2' y y' l3 h12 hy e.
        apply: (hstep (x :: l2) (x' :: l2') y y' l3) => //=.
        -- exact: All2_cons.
        -- by rw e.
Qed.

(** Fixpoints and cofixpoints ([ConvEta.convSpecη_mfix]). *)
Lemma convSpecηp_mfix Γ (mk : mfixpoint term -> term)
    (E : mfix_hole -> stack_entry) mfix mfix' :
  (forall mh t, fill_hole t (E mh) = mk (fill_mfix_hole mh t)) ->
  (forall mh, stack_entry_context (E mh) = mfix_hole_context mh) ->
  (forall P m, on_free_vars P (mk m) =
     forallb (test_def (on_free_vars P) (on_free_vars (shiftnP #|m| P))) m) ->
  is_closed_context Γ ->
  is_open_term Γ (mk mfix) -> is_open_term Γ (mk mfix') ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηp d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηp d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- mk mfix =ηp mk mfix'.
Proof.
  move=> hfill hctx hfv hΓ; rw !hfv => hl hr hall.
  rw -(All2_length hall) in hr.
  set Q := test_def _ _ in hl hr.
  have [mid [h1 h2]] : {mid & All2 (fun d y => [× y.(dname) = d.(dname),
      y.(dtype) = d.(dtype), y.(rarg) = d.(rarg) &
      Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηp y.(dbody)]) mfix mid ×
    All2 (fun y d' => [× d'.(dname) = y.(dname), d'.(rarg) = y.(rarg),
      d'.(dbody) = y.(dbody) & Σ ;;; Γ |- y.(dtype) =ηp d'.(dtype)]) mid mfix'}.
  { apply: (All2_split _ _ _ _ _ _ hall) => d d' [hn hr' ht hb].
    by exists (mkdef _ d.(dname) d.(dtype) d'.(dbody) d.(rarg)). }
  have hmid : forallb Q mid.
  { have ht : All (fun y => is_open_term Γ y.(dtype)) mid.
    { apply: (All2_All_right (All2_All_mix_left (forallb_All _ _ hl) h1)).
      by move=> d y [+ [_ e _ _]]; rw /Q /test_def e => /andP[]. }
    have hb : All (fun y => on_free_vars (shiftnP #|mfix| (shiftnP #|Γ| xpred0))
                              y.(dbody)) mid.
    { apply: (All2_All_left (All2_All_mix_right (forallb_All _ _ hr) h2)).
      by move=> y d' [[_ _ e _]]; rw /Q /test_def e => /andP[]. }
    apply: All_forallb; apply: (All_impl (All_mix ht hb)) => y [hy1 hy2].
    by rw /Q /test_def hy1 hy2. }
  have hscope m : #|m| = #|mfix| -> forallb Q m -> is_open_term Γ (mk m).
  { by rw hfv => ->. }
  have hmidlen : #|mid| = #|mfix| by rw (All2_length h1).
  apply: (convηp_trans _ _ _ (mk mid)) => //.
  - exact: hscope.
  - apply: (convSpecηp_list _ mk _ Q _ _ hΓ hscope hl hmid h1).
    move=> l1 l1' [na ty b ra] [na' ty' b' ra'] l2 h11 [/= -> -> -> hb] e.
    have := convSpecηp_fill Γ (E (l1', def_hole_body na ty ra, l2)) b b'.
    rw !hfill /=; apply.
    rw hctx /= (map_def_sig_All2 _ _ _ h11).
    + by move=> d d' [hn ht _ _]; rw /def_sig hn ht.
    + by move: hb; rw e fix_context_fix_context_alt map_app.
  - have hscope' m : #|m| = #|mid| -> forallb Q m -> is_open_term Γ (mk m).
    { by rw hmidlen; exact: hscope. }
    apply: (convSpecηp_list _ mk _ Q _ _ hΓ hscope' hmid hr h2).
    move=> l1 l1' [na ty b ra] [na' ty' b' ra'] l2 _ [/= -> -> -> ht] _.
    have := convSpecηp_fill Γ (E (l1', def_hole_type na b ra, l2)) ty ty'.
    by rw !hfill hctx /=; apply.
Qed.

Lemma convSpecηp_Fix Γ mfix mfix' idx :
  is_closed_context Γ ->
  is_open_term Γ (tFix mfix idx) -> is_open_term Γ (tFix mfix' idx) ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηp d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηp d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- tFix mfix idx =ηp tFix mfix' idx.
Proof.
  exact: (convSpecηp_mfix _ (fun m => tFix m idx) (fun mh => Fix mh idx)).
Qed.

Lemma convSpecηp_CoFix Γ mfix mfix' idx :
  is_closed_context Γ ->
  is_open_term Γ (tCoFix mfix idx) -> is_open_term Γ (tCoFix mfix' idx) ->
  All2 (fun d d' => [× d'.(dname) = d.(dname), d'.(rarg) = d.(rarg),
     Σ ;;; Γ |- d.(dtype) =ηp d'.(dtype) &
     Σ ;;; Γ ,,, fix_context mfix |- d.(dbody) =ηp d'.(dbody)]) mfix mfix' ->
  Σ ;;; Γ |- tCoFix mfix idx =ηp tCoFix mfix' idx.
Proof.
  exact: (convSpecηp_mfix _ (fun m => tCoFix m idx) (fun mh => CoFix mh idx)).
Qed.

(** Matches ([ConvEta.convSpecη_Case]). *)
Lemma convSpecηp_Case Γ ci p p' c c' brs brs' :
  is_closed_context Γ ->
  is_open_term Γ (tCase ci p c brs) -> is_open_term Γ (tCase ci p' c' brs') ->
  p'.(puinst) = p.(puinst) -> p'.(pcontext) = p.(pcontext) ->
  All2 (convSpecηp Σ Γ) p.(pparams) p'.(pparams) ->
  Σ ;;; Γ ,,, inst_case_predicate_context p |- p.(preturn) =ηp p'.(preturn) ->
  Σ ;;; Γ |- c =ηp c' ->
  All2 (fun br br' => br'.(bcontext) = br.(bcontext) ×
     Σ ;;; Γ ,,, inst_case_branch_context p br |- br.(bbody) =ηp br'.(bbody))
    brs brs' ->
  Σ ;;; Γ |- tCase ci p c brs =ηp tCase ci p' c' brs'.
Proof.
  case: p p' => [pars u ctx ret] [pars' u' ctx' ret'] /= hΓ hl hr eu ectx.
  subst u' ctx' => hpars hret hc hbrs.
  have hlen := All2_length hpars.
  move: hl hr => /= /and5P[hpl hrl hxl hcl hbl] /and5P[hpr hrr _ hcr hbr].
  rw -hlen in hbr.
  set Q := (fun br : branch term => _) in hbl hbr.
  set p1 := {| pparams := pars; puinst := u; pcontext := ctx; preturn := ret' |}.
  apply: (convηp_trans _ _ _ (tCase ci p1 c brs) _ hΓ).
  { by rw /= hpl hrr hxl hcl hbl. }
  { exact: (convSpecηp_fill _ (Case_pred ci (pred_hole_return pars u ctx) c brs)). }
  apply: (convηp_trans _ _ _ (tCase ci p1 c brs') _ hΓ).
  { by rw /= hpl hrr hxl hcl hbr. }
  { apply: (convSpecηp_list _ (fun m => tCase ci p1 c m) _ Q _ _ hΓ _ hbl hbr hbrs).
    - by move=> m _ hm; rw /= hpl hrr hxl hcl hm.
    - move=> l1 l1' [bctx b] [bctx' b'] l2 _ [/= -> hb] _.
      exact: (convSpecηp_fill _
                (Case_branch ci p1 c (l1', branch_hole_body bctx, l2))). }
  apply: (convηp_trans _ _ _ (tCase ci p1 c' brs') _ hΓ).
  { by rw /= hpl hrr hxl hcr hbr. }
  { exact: (convSpecηp_fill _ (Case_discr ci p1 brs')). }
  apply: (convSpecηp_list _ (fun m => tCase ci (mk_predicate m u ctx ret') c' brs')
            _ _ _ _ hΓ _ hpl hpr hpars).
  - by move=> m hm hm'; rw /= hm' hrr hm hxl hcr hbr.
  - move=> l1 l1' x x' l2 _ hx _.
    exact: (convSpecηp_fill _
              (Case_pred ci (pred_hole_params l1' l2 u ctx ret') c' brs')).
Qed.

(** Sorts and products, as [CumulEta.pbη_Sort], [pbη_Prod]. *)
Lemma pbηp_Sort pb Γ s s' : compare_sort Σ pb s s' -> pbηp pb Σ Γ (tSort s) (tSort s').
Proof. by move=> h; apply: pbη_pbηp; exact: pbη_Sort. Qed.

Lemma cumulSpecηp_Prod_r Γ na A B B' :
  Σ ;;; Γ ,, vass na A |- B ≤ηp B' -> Σ ;;; Γ |- tProd na A B ≤ηp tProd na A B'.
Proof.
  move=> h; move E : (Γ ,, vass na A) h => Δ h.
  elim: h E => {B B'} [B B' h|B B' h|B C B' hΔ hC _ ih1 _ ih2] E; subst Δ.
  - by apply: cumulηp_conv; exact: convSpecηp_Prod_r.
  - by apply: cumulηp_spec; apply: cumul_Prod => //; apply: cumul_Refl.
  - have [hΓ hA] := on_free_vars_ctx_snoc_impl hΔ.
    move: hA; rw /on_free_vars_decl /test_decl /= => hA.
    apply: (cumulηp_trans _ _ _ (tProd na A C) _ hΓ); [|exact: ih1|exact: ih2].
    by rw /= hA shiftnP_add.
Qed.

Lemma pbηp_Prod_r pb Γ na A B B' :
  pbηp pb Σ (Γ ,, vass na A) B B' -> pbηp pb Σ Γ (tProd na A B) (tProd na A B').
Proof. by case: pb => /=; [exact: convSpecηp_Prod_r | exact: cumulSpecηp_Prod_r]. Qed.

Lemma pbηp_Prod pb Γ na na' A A' B B' :
  is_closed_context Γ ->
  is_open_term Γ (tProd na A B) -> is_open_term Γ (tProd na' A' B') ->
  Σ ;;; Γ |- A =ηp A' -> pbηp pb Σ (Γ ,, vass na A) B B' ->
  pbηp pb Σ Γ (tProd na A B) (tProd na' A' B').
Proof.
  move=> hΓ /= /andP[hA hB] /andP[hA' hB'] h1 h2.
  apply: (pbηp_trans _ _ _ (tProd na A B') _ hΓ).
  { by rw /= hA hB'. }
  { exact: pbηp_Prod_r. }
  apply: convSpecηp_pbηp; apply: convSpecηp_Prod => //=.
  - by rw hA hB'.
  - by rw hA' hB'.
  - exact: convSpecηp_refl.
Qed.

(** ** Subject reduction for the head rule *)

(** The typing of a redex: the constant has the type of its operation
    ([ptw_op]), so its application to literals has the result type, and
    the result term has it too ([type_Prim] for an integer,
    [type_Construct] on [pt_bool] and [pt_cmp] for the booleans and
    comparisons, by [ptw_bool], [ptw_cmp]; a carry or a pair is the
    constructor of [pt_carry] or [pt_pair] applied to [int : Set] and to
    literals, by [ptw_carry], [ptw_pair]). *)
(** A constructor of a registered inductive has the inductive type: its
    type is [tRel] of the inductive in its block ([cstr_eq], no
    parameter, argument nor index), substituted by [inds]. *)
Lemma registered_ind_typing {wfΣ : wf Σ} Γ ind names c :
  wf_local Σ Γ -> registered_ind Σ ind names -> c < #|names| ->
  Σ ;;; Γ |- tConstruct ind c [] : tInd ind [].
Proof.
  move=> hwf hreg hc.
  (* [registered_ind] is a proposition: the declarations are found by
     [lookup_inductive], the facts about them come from [hreg]. *)
  case e: (lookup_inductive_gen (lookup_env Σ) ind) => [[mib oib]|]; last first.
  { exfalso; case: hreg => mib [oib [hdi _]].
    by rw (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hdi)) in e. }
  have hdi : declared_inductive Σ ind mib oib :=
    declared_inductive_from_gen (lookup_inductive_declared_gen e).
  have [hpars [hun [hidx [hnames hctors]]]] :
    ind_params mib = [] /\ ind_universes mib = Monomorphic_ctx /\ ind_indices oib = [] /\
    map cstr_name (ind_ctors oib) = names /\
    Forall (fun c => cstr_args c = [] /\ cstr_indices c = []) (ind_ctors oib).
  { case: hreg => mib' [oib' [hdi' [_ h]]].
    move: e; rw (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hdi')) => - [<- <-]; exact: h. }
  have [cd hcd] : {cd | nth_error (ind_ctors oib) c = Some cd}.
  { case e': (nth_error (ind_ctors oib) c) => [cd|]; first by exists cd.
    exfalso; move/nth_error_None: e'; move: hc; rw -hnames length_map; lia. }
  have hdc : declared_constructor Σ (ind, c) mib oib cd by split.
  have := type_Construct Σ Γ ind c [] mib oib cd hwf hdc.
  rw hun => /(_ erefl).
  have [hargs hinds] : cstr_args cd = [] /\ cstr_indices cd = [].
  { by move/Forall_forall: hctors; apply; exact: nth_error_In hcd. }
  have hlt : inductive_ind ind < #|ind_bodies mib|.
  { by apply/nth_error_Some; rw (proj2 hdi). }
  case: (on_declared_constructor hdc) => [[_ _] [s [_ honc]]].
  rw /type_of_constructor (cstr_eq honc) hpars hargs /cstr_concl /cstr_concl_head hargs hinds hpars /=.
  rw Nat.add_0_r Nat.sub_0_r nth_error_inds; first by lia.
  rw lift0_id Nat.add_0_r.
  have eta (i : inductive) :
    {| inductive_mind := inductive_mind i; inductive_ind := inductive_ind i |} = i by case: i.
  rw (_ : #|ind_bodies mib| - S (#|ind_bodies mib| - S (inductive_ind ind)) = inductive_ind ind);
    first lia.
  by rw eta.
Qed.

(** A constructor of the registered [carry], applied to a parameter [A] in
    [Set] and to a field of type [A], has the type [carry A]: the type of
    the constructor is [forall (A : Type u), A -> carry A] ([cstr_eq]),
    and [Set ≤ Type u]. *)
Lemma registered_carry_typing {wfΣ : wf Σ} Γ ind c A a :
  wf_local Σ Γ -> registered_carry Σ ind -> c < 2 ->
  Σ ;;; Γ |- A : tSort Sort.type0 -> Σ ;;; Γ |- a : A ->
  Σ ;;; Γ |- mkApps (tConstruct ind c []) [A; a] : mkApps (tInd ind []) [A].
Proof.
  move=> hwf hreg hc hA ha.
  case e: (lookup_inductive_gen (lookup_env Σ) ind) => [[mib oib]|]; last first.
  { exfalso; case: hreg => mib [oib [na [u [hdi _]]]].
    by rw (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hdi)) in e. }
  have hdi : declared_inductive Σ ind mib oib :=
    declared_inductive_from_gen (lookup_inductive_declared_gen e).
  (* the goal is in [Type]: the names and the universe of [hreg] are read
     back from the declaration *)
  pose dfl := vass (mkBindAnn nAnon Relevant) (tSort Sort.type0).
  pose dp := nth 0 (ind_params mib) dfl.
  pose u := match decl_type dp with tSort (sType u) => u | _ => Universe.zero end.
  have [hpars [hun [hnames hctors]]] :
    ind_params mib = [vass (decl_name dp) (tSort (sType u))] /\
    ind_universes mib = Monomorphic_ctx /\
    map cstr_name (ind_ctors oib) = ["C0"; "C1"]%bs /\
    Forall (fun c => (exists na', cstr_args c = [vass na' (tRel 0)]) /\ cstr_indices c = [])
      (ind_ctors oib).
  { case: hreg => mib' [oib' [na [u' [hdi' [_ [hp h]]]]]].
    move: e hp h; rw (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hdi')).
    case=> -> -> hp [hu [_ h]]; split; first by rw /u /dp hp.
    by split. }
  have [cd hcd] : {cd | nth_error (ind_ctors oib) c = Some cd}.
  { case e': (nth_error (ind_ctors oib) c) => [cd|]; first by exists cd.
    exfalso; move/nth_error_None: e'; move: hc; rw -(length_map cstr_name) hnames /=; lia. }
  have hdc : declared_constructor Σ (ind, c) mib oib cd by split.
  have := type_Construct Σ Γ ind c [] mib oib cd hwf hdc.
  rw hun => /(_ erefl).
  have [hargs hinds] :
    cstr_args cd = [vass (decl_name (nth 0 (cstr_args cd) dfl)) (tRel 0)] /\ cstr_indices cd = [].
  { have [[na' h1] h2] : (exists na', cstr_args cd = [vass na' (tRel 0)]) /\ cstr_indices cd = [].
    { by move/Forall_forall: hctors; apply; exact: nth_error_In hcd. }
    by rw h1. }
  have hlt : inductive_ind ind < #|ind_bodies mib|.
  { by apply/nth_error_Some; rw (proj2 hdi). }
  case: (on_declared_constructor hdc) => [[_ _] [s [_ honc]]].
  rw /type_of_constructor (cstr_eq honc) hpars hargs /cstr_concl /cstr_concl_head hargs hinds hpars /=.
  rw (_ : #|ind_bodies mib| - S (inductive_ind ind) + 1 + 1 =
          S (S (#|ind_bodies mib| - S (inductive_ind ind)))) /=; first lia.
  rw Nat.sub_0_r nth_error_inds; first by lia.
  rw (_ : #|ind_bodies mib| - S (#|ind_bodies mib| - S (inductive_ind ind)) = inductive_ind ind);
    first lia.
  have eta (i : inductive) :
    {| inductive_mind := inductive_mind i; inductive_ind := inductive_ind i |} = i by case: i.
  rw eta /= => hC.
  (* the parameter: [A : Set ≤ Type u] *)
  have [hAs _] := isType_tProd (validity hC).
  have [sA hsA] : ∑ s', Σ ;;; Γ |- tSort (sType u@[[]]) : tSort s'.
  { case: (isTypeRel_isType _ _ _ _ hAs) => _ [s' [h _]]. by exists s'. }
  have hle : compare_sort Σ Cumul Sort.type0 (sType u@[[]]).
  { rw /= /leq_sort /leq_sort_ /= /leq_universe; case: check_univs => // v _.
    rw Universe.val_make; cbn; lia. }
  have hA' : Σ ;;; Γ |- A : tSort (sType u@[[]]).
  { exact: (type_Cumul _ _ _ _ _ _ hA hsA (cumul_Sort _ _ _ _ _ hle)). }
  have h1 := type_App' (wfΣ := wfΣ) hC hA'.
  move: h1; rw /subst1 /= => h1.
  have := type_App' (wfΣ := wfΣ) h1.
  rw lift0_id => /(_ a ha). by rw /subst1 /= simpl_subst_k // lift0_id.
Qed.

(** The constructor of the registered [pair], applied to parameters [A],
    [B] in [Set] and to fields of these types, has the type [prod A B]:
    the type of the constructor is [forall (A : Type uA) (B : Type uB), A
    -> B -> prod A B]. *)
Lemma registered_pair_typing {wfΣ : wf Σ} Γ ind A B a b :
  wf_local Σ Γ -> registered_pair Σ ind ->
  Σ ;;; Γ |- A : tSort Sort.type0 -> Σ ;;; Γ |- B : tSort Sort.type0 ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ |- b : B ->
  Σ ;;; Γ |- mkApps (tConstruct ind 0 []) [A; B; a; b] : mkApps (tInd ind []) [A; B].
Proof.
  move=> hwf hreg hA hB ha hb.
  case e: (lookup_inductive_gen (lookup_env Σ) ind) => [[mib oib]|]; last first.
  { exfalso; case: hreg => mib [oib [naA [naB [uA [uB [hdi _]]]]]].
    by rw (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hdi)) in e. }
  have hdi : declared_inductive Σ ind mib oib :=
    declared_inductive_from_gen (lookup_inductive_declared_gen e).
  pose dfl := vass (mkBindAnn nAnon Relevant) (tSort Sort.type0).
  pose dA := nth 1 (ind_params mib) dfl.
  pose dB := nth 0 (ind_params mib) dfl.
  pose uA := match decl_type dA with tSort (sType u) => u | _ => Universe.zero end.
  pose uB := match decl_type dB with tSort (sType u) => u | _ => Universe.zero end.
  have [hpars [hun [hnames hctors]]] :
    ind_params mib =
      [vass (decl_name dB) (tSort (sType uB)); vass (decl_name dA) (tSort (sType uA))] /\
    ind_universes mib = Monomorphic_ctx /\
    map cstr_name (ind_ctors oib) = ["pair"]%bs /\
    Forall (fun c => (exists na nb, cstr_args c = [vass nb (tRel 1); vass na (tRel 1)]) /\
                     cstr_indices c = []) (ind_ctors oib).
  { case: hreg => mib' [oib' [naA [naB [uA' [uB' [hdi' [_ [hp h]]]]]]]].
    move: e hp h; rw (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) hdi')).
    case=> -> -> hp [hu [_ h]]; split; first by rw /uA /uB /dA /dB hp.
    by split. }
  have [cd hcd] : {cd | nth_error (ind_ctors oib) 0 = Some cd}.
  { case e': (nth_error (ind_ctors oib) 0) => [cd|]; first by exists cd.
    exfalso; move/nth_error_None: e'; rw -(length_map cstr_name) hnames /=; lia. }
  have hdc : declared_constructor Σ (ind, 0) mib oib cd by split.
  have := type_Construct Σ Γ ind 0 [] mib oib cd hwf hdc.
  rw hun => /(_ erefl).
  have [hargs hinds] :
    cstr_args cd = [vass (decl_name (nth 0 (cstr_args cd) dfl)) (tRel 1);
                    vass (decl_name (nth 1 (cstr_args cd) dfl)) (tRel 1)] /\
    cstr_indices cd = [].
  { have [[na' [nb' h1]] h2] :
      (exists na nb, cstr_args cd = [vass nb (tRel 1); vass na (tRel 1)]) /\ cstr_indices cd = [].
    { by move/Forall_forall: hctors; apply; exact: nth_error_In hcd. }
    by rw h1. }
  have hlt : inductive_ind ind < #|ind_bodies mib|.
  { by apply/nth_error_Some; rw (proj2 hdi). }
  case: (on_declared_constructor hdc) => [[_ _] [s [_ honc]]].
  rw /type_of_constructor (cstr_eq honc) hpars hargs /cstr_concl /cstr_concl_head hargs hinds hpars /=.
  rw (_ : #|ind_bodies mib| - S (inductive_ind ind) + 2 + 2 =
          S (S (S (S (#|ind_bodies mib| - S (inductive_ind ind)))))) /=; first lia.
  rw Nat.sub_0_r nth_error_inds; first by lia.
  rw (_ : #|ind_bodies mib| - S (#|ind_bodies mib| - S (inductive_ind ind)) = inductive_ind ind);
    first lia.
  have eta (i : inductive) :
    {| inductive_mind := inductive_mind i; inductive_ind := inductive_ind i |} = i by case: i.
  rw eta /= => hC.
  (* the parameters: [A : Set ≤ Type uA], [B : Set ≤ Type uB] *)
  have hle (u : Universe.t) : compare_sort Σ Cumul Sort.type0 (sType u).
  { rw /= /leq_sort /leq_sort_ /= /leq_universe; case: check_univs => // v _.
    rw Universe.val_make; cbn; lia. }
  have [hAs _] := isType_tProd (validity hC).
  have [sA hsA] : ∑ s', Σ ;;; Γ |- tSort (sType uA@[[]]) : tSort s'.
  { case: (isTypeRel_isType _ _ _ _ hAs) => _ [s' [h _]]. by exists s'. }
  have hA' : Σ ;;; Γ |- A : tSort (sType uA@[[]]).
  { exact: (type_Cumul _ _ _ _ _ _ hA hsA (cumul_Sort _ _ _ _ _ (hle _))). }
  have h1 := type_App' (wfΣ := wfΣ) hC hA'.
  move: h1; rw /subst1 /= => h1.
  have [hBs _] := isType_tProd (validity h1).
  have [sB hsB] : ∑ s', Σ ;;; Γ |- tSort (sType uB@[[]]) : tSort s'.
  { case: (isTypeRel_isType _ _ _ _ hBs) => _ [s' [h _]]. by exists s'. }
  have hB' : Σ ;;; Γ |- B : tSort (sType uB@[[]]).
  { exact: (type_Cumul _ _ _ _ _ _ hB hsB (cumul_Sort _ _ _ _ _ (hle _))). }
  have h2 := type_App' (wfΣ := wfΣ) h1 hB'.
  move: h2; rw /subst1 /= simpl_subst_k // simpl_subst_rec /=; try lia. move=> h2.
  have h3 := type_App' (wfΣ := wfΣ) h2 ha.
  move: h3; rw /subst1 /= simpl_subst_k // !simpl_subst_rec /=; try lia. move=> h3.
  have := type_App' (wfΣ := wfΣ) h3 hb.
  by rw /subst1 /= !simpl_subst_k.
Qed.

(** The results of the operations have the type of their kind. *)
Lemma prim_res_typing {wfΣ : wf Σ} (HT : prim_table_wf Σ) Γ kint r k :
  wf_local Σ Γ -> primitive_constant Σ primInt = Some kint -> pt_has_kind k ->
  prim_res_has_kind r k ->
  Σ ;;; Γ |- prim_res_term r : prim_kind_type kint k.
Proof.
  move=> hwf hk hhas.
  have hop := pt_has_kind_op _ hhas.
  (* the integers: [int : Set] ([primitive_invariants]) and the literals *)
  case e: (lookup_env Σ kint) => [[cb|?]|].
  2,3: exfalso; have [cb' [hd' _]] := ptw_int _ HT _ hop hk;
    by move: (declared_constant_to_gen (wfΣ := wfΣ) hd'); rw /declared_constant_gen e.
  have hd : declared_constant Σ kint cb by exact: declared_constant_from_gen e.
  have hinv : primitive_invariants primInt cb.
  { have [cb' [hd' hinv]] := ptw_int _ HT _ hop hk.
    by rw (declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd) (declared_constant_to_gen (wfΣ := wfΣ) hd')). }
  have hint i : Σ ;;; Γ |- tInt i : tConst kint [].
  { exact: (type_Prim Σ Γ (primInt; primIntModel i) kint cb hwf hk hd hinv (prim_int_hyps _ _ _ i)). }
  have hkint : Σ ;;; Γ |- tConst kint [] : tSort Sort.type0.
  { case: hinv => hty _ hun.
    have := type_Const Σ Γ kint [] cb hwf hd; rw hun hty => h.
    have h' := h ltac:(by []).
    by rw PCUICUnivSubst.closedu_subst_instance in h'. }
  have ept : pt_int = kint by rw (ptw_int_name _ HT _ hop hk).
  case: r k hhas => [i|[]|[]|[c|c]|[i j]] [] //= hhas _.
  - apply: (registered_ind_typing Γ _ ["true"; "false"]%bs _ hwf (ptw_bool _ HT hhas)) => /=; lia.
  - apply: (registered_ind_typing Γ _ ["true"; "false"]%bs _ hwf (ptw_bool _ HT hhas)) => /=; lia.
  - apply: (registered_ind_typing Γ _ ["Eq"; "Lt"; "Gt"]%bs _ hwf (ptw_cmp _ HT hhas)) => /=; lia.
  - apply: (registered_ind_typing Γ _ ["Eq"; "Lt"; "Gt"]%bs _ hwf (ptw_cmp _ HT hhas)) => /=; lia.
  - apply: (registered_ind_typing Γ _ ["Eq"; "Lt"; "Gt"]%bs _ hwf (ptw_cmp _ HT hhas)) => /=; lia.
  (* [C0 i], [C1 i] : [carry int], [pair i j] : [prod int int] *)
  - rw ept; exact: (registered_carry_typing (wfΣ := wfΣ) Γ _ 0 _ _ hwf (ptw_carry _ HT hhas)
                       ltac:(lia) hkint (hint c)).
  - rw ept; exact: (registered_carry_typing (wfΣ := wfΣ) Γ _ 1 _ _ hwf (ptw_carry _ HT hhas)
                       ltac:(lia) hkint (hint c)).
  - rw ept; exact: (registered_pair_typing (wfΣ := wfΣ) Γ _ _ _ _ _ hwf (ptw_pair _ HT hhas)
                       hkint hkint (hint i) (hint j)).
Qed.

(** Inversion of a spine on a type with two non-dependent products. *)
Lemma typing_spine_prod2 {wfΣ : wf Σ} Γ na1 na2 I1 I2 R a b A :
  closed R ->
  typing_spine Σ Γ (tProd na1 I1 (tProd na2 I2 R)) [a; b] A -> Σ ;;; Γ ⊢ R ≤ A.
Proof.
  move=> hR hsp.
  have := @typing_spine_inv _ Σ wfΣ Γ [vass na2 I2; vass na1 I1] R [a; b] [] A erefl hsp.
  case=> s [_]; rw subst_closedn //.
  by move=> h; depelim h.
Qed.

(** The same with one and three products. *)
Lemma typing_spine_prod1 {wfΣ : wf Σ} Γ na1 I1 R a A :
  closed R -> typing_spine Σ Γ (tProd na1 I1 R) [a] A -> Σ ;;; Γ ⊢ R ≤ A.
Proof.
  move=> hR hsp.
  have := @typing_spine_inv _ Σ wfΣ Γ [vass na1 I1] R [a] [] A erefl hsp.
  case=> s [_]; rw subst_closedn //.
  by move=> h; depelim h.
Qed.

Lemma typing_spine_prod3 {wfΣ : wf Σ} Γ na1 na2 na3 I1 I2 I3 R a b c A :
  closed R ->
  typing_spine Σ Γ (tProd na1 I1 (tProd na2 I2 (tProd na3 I3 R))) [a; b; c] A ->
  Σ ;;; Γ ⊢ R ≤ A.
Proof.
  move=> hR hsp.
  have := @typing_spine_inv _ Σ wfΣ Γ [vass na3 I3; vass na2 I2; vass na1 I1] R [a; b; c] []
            A erefl hsp.
  case=> s [_]; rw subst_closedn //.
  by move=> h; depelim h.
Qed.

Lemma typing_spine_prod_inv {wfΣ : wf Σ} Γ na A B a args T :
  typing_spine Σ Γ (tProd na A B) (a :: args) T ->
  (Σ ;;; Γ |- a : A) × typing_spine Σ Γ (B {0 := a}) args T.
Proof.
  move=> sp; depelim sp.
  have [_ hAA' hBB'] := ws_cumul_pb_Prod_Prod_inv w.
  have [hA _] := isType_tProd i.
  have hA0A : Σ ;;; Γ ⊢ A0 = A by symmetry.
  have ha := @type_ws_cumul_pb _ _ Conv _ _ _ _ t (isTypeRel_isType _ _ _ _ hA) hA0A.
  split => //.
  apply: (typing_spine_strengthen sp _ (isType_apply i ha)).
  exact: substitution_ws_cumul_pb_vass t hBB'.
Qed.

(** A declared constant given by a proposition. *)
Lemma declared_constant_sig {wfΣ : wf Σ} k (P : constant_body -> Prop) :
  (exists cb, declared_constant Σ k cb /\ P cb) -> ∑ cb, declared_constant Σ k cb × P cb.
Proof.
  move=> hex; case e: (lookup_env Σ k) => [[cb|?]|].
  - exists cb; have hd := declared_constant_from_gen e; split => //.
    case: hex => cb' [hd' hP].
    by rw (declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
      (declared_constant_to_gen (wfΣ := wfΣ) hd')).
  - exfalso; case: hex => cb' [hd' _].
    by move: (declared_constant_to_gen (wfΣ := wfΣ) hd'); rw /declared_constant_gen e.
  - exfalso; case: hex => cb' [hd' _].
    by move: (declared_constant_to_gen (wfΣ := wfΣ) hd'); rw /declared_constant_gen e.
Qed.

(** The type [array], a constant without body, is injective in its
    type parameter. *)
Lemma arr_type_cumul_inv {wfΣ : wf Σ} Γ karr cb (u1 u2 : Universe.t) X Y :
  declared_constant Σ karr cb -> cst_body cb = None ->
  Σ ;;; Γ ⊢ arr_type_term karr u1 X ≤ arr_type_term karr u2 Y -> Σ ;;; Γ ⊢ X = Y.
Proof.
  move=> hd hb h.
  have [u' [args' [hr hall _]]] := ws_cumul_pb_Axiom_l_inv (args := [X]) hd hb h.
  have [args2 [e hall2]] := invert_red_axiom_app (args := [Y]) hd hb hr.
  move/mkApps_eq_inj: e => /(_ erefl erefl) [_ ?]; subst args2.
  depelim hall; depelim hall2.
  etransitivity; first exact: w.
  symmetry; exact: red_ws_cumul_pb c.
Qed.

(** Type preservation by the rules on arrays: the type parameter of the
    operation and the one of a literal argument are convertible
    (injectivity of [array], a polymorphic constant without body). *)
Lemma arr_step_typing {wfΣ : wf Σ} (HT : prim_table_wf Σ) Γ t u A :
  arr_step t u -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A.
Proof.
  case=> kn op v A0 args r hop hev ht.
  have [T0 [hc hsp]] := inversion_mkApps ht.
  case: (inversion_Const Σ wfΣ hc) => cb [hwf [hd [hcons hcum]]].
  case ek: (primitive_constant Σ primInt) => [kint|]; last first.
  { exfalso; have [kint [cb' [hk _]]] := ptw_arr_op _ HT _ _ hop; by rw ek in hk. }
  (* the type of the operation, up to the names of its binders *)
  have [hb eT] : cst_body cb = None /\
    cst_type cb = arr_op_type_n (prod_name 0 (cst_type cb)) (prod_name 1 (cst_type cb))
      (prod_name 2 (cst_type cb)) (prod_name 3 (cst_type cb)) kint pt_array arr_univ op.
  { have [kint' [cb' [hk [hd' [hb [hu [hty]]]]]]] := ptw_arr_op _ HT _ _ hop.
    rw ek in hk; case: hk => ?; subst kint'.
    have ecb := declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd)
      (declared_constant_to_gen (wfΣ := wfΣ) hd'); subst cb'.
    by split => //; exact: arr_op_type_upto. }
  have hhas : pt_has_arr_op by exists kn, op.
  have [hpa hpa'] := ptw_array _ HT hhas.
  have [cba [hda hia]] := declared_constant_sig pt_array _ hpa'.
  have [_ hci] := ptw_arr_int _ HT kint hhas ek.
  have [cbi [hdi hii]] := declared_constant_sig kint _ hci.
  have hcT := type_Const Σ Γ kn [v] cb hwf hd hcons.
  have hsp' := typing_spine_strengthen hsp _ (validity hcT) hcum.
  have hisA := typing_spine_WAT_concl hsp.
  move: hsp'; rw eT arr_op_type_n_inst.
  set n0 := prod_name 0 _; set n1 := prod_name 1 _; set n2 := prod_name 2 _; set n3 := prod_name 3 _.
  move=> hsp'; move: (hsp' wfΣ wfΣ) => {hsp'}.
  rw /arr_op_type_n => /typing_spine_prod_inv [hA0 +].
  have hwv : wf_universe Σ v := PCUICWfUniverses.typing_wf_sort wfΣ hA0.
  have hisA0 : isType Σ Γ A0 by exact: has_sort_isType hA0.
  (* an array literal of type [array@{v} A0] has elements of type [A0] *)
  have hlit : forall a l d, term_arr a = Some (l, d) ->
    Σ ;;; Γ |- a : arr_type_term pt_array v A0 ->
    (Σ ;;; Γ |- d : A0) × All (fun x => Σ ;;; Γ |- x : A0) l.
  { move=> a l d; case: a => // -[tag m]; case: m => //= ar; case: ifP => // _ [<- <-] ha.
    have [pty [cdecl [_ hpt hdp hinv hhyps hcum']]] := inversion_Prim Σ wfΣ ha.
    change (primitive_constant Σ primArray = Some pty) in hpt.
    rw hpa in hpt; case: hpt => ?; subst pty.
    change (primitive_invariants primArray cdecl) in hinv; case: hinv => _ hbp _.
    depelim hhyps.
    move: hcum'; simp prim_type => /= hcum'.
    have hconv := arr_type_cumul_inv Γ pt_array cdecl _ _ _ _ hdp hbp hcum'.
    have hcv : forall x, Σ ;;; Γ |- x : array_type ar -> Σ ;;; Γ |- x : A0.
    { by move=> x hx; exact: (@type_ws_cumul_pb _ _ Conv _ _ _ _ hx hisA0 (hconv wfΣ)). }
    split; first exact: hcv.
    exact: All_impl hvalue hcv. }
  have hmk : forall l d, Σ ;;; Γ |- d : A0 -> All (fun x => Σ ;;; Γ |- x : A0) l ->
    Σ ;;; Γ |- arr_lit v A0 d l : arr_type_term pt_array v A0.
  { move=> l d hd0 hl.
    have := type_Prim Σ Γ (primArray; primArrayModel {| array_universe := v; array_type := A0;
      array_default := d; array_value := l |}) pt_array cba hwf hpa hda hia.
    simp prim_type => /=; apply; constructor => //. }
  have hint : forall i, Σ ;;; Γ |- tInt i : tConst kint [].
  { move=> i; have := type_Prim Σ Γ (primInt; primIntModel i) kint cbi hwf ek hdi hii.
    simp prim_type => /=; apply; constructor. }
  have hfin : forall x R, Σ ;;; Γ |- x : R -> typing_spine Σ Γ R [] A -> Σ ;;; Γ |- x : A.
  { move=> x R hx hs; depelim hs; exact: type_ws_cumul_pb hx hisA w. }
  have hti : forall a i, term_int a = Some i -> a = tInt i.
  { by case=> // -[tag m]; case: m => //= i0 i [<-]. }
  case: op hop hev {eT} => hop; case: args {ht hsp} => [|a [|b [|c [|? ?]]]] //= hev.
  all: rw /subst1 /= ?lift0_id.
  - case E: (term_int a) hev => [n|] // [<-]; rw (hti _ _ E) => /typing_spine_prod_inv [_].
    rw /subst1 /= simpl_subst_k // (simpl_subst_rec A0 [tInt n] 1 1 0) //=; try lia.
    move/typing_spine_prod_inv => [hb0]; rw /subst1 /= simpl_subst_k // => hs.
    apply: (hfin _ _ _ hs); apply: (hmk _ _ hb0); rw /arr_make.
    elim: (trunc_size n) => [|k ih] /=; [exact: All_nil|exact: All_cons hb0 ih].
  - case Ea: (term_arr a) hev => [[l d]|] //; case Eb: (term_int b) => [i|] // [<-] /=.
    move/typing_spine_prod_inv => [ha0]; rw /subst1 /= (simpl_subst_rec A0 [a] 1 1 0) //=; try lia.
    move/typing_spine_prod_inv => [_]; rw /subst1 /= simpl_subst_k // => hs.
    have [hd0 hl] := hlit _ _ _ Ea ha0.
    apply: (hfin _ _ _ hs); rw /arr_get; elim: hl (int_nat i) => [|x l0 hx _ ih] [|k] //=.
  - case Ea: (term_arr a) hev => [[l d]|] // [<-] /=.
    move/typing_spine_prod_inv => [ha0]; rw /subst1 /= simpl_subst_k // => hs.
    have [hd0 hl] := hlit _ _ _ Ea ha0; exact (hfin _ _ hd0 hs).
  - case Ea: (term_arr a) hev => [[l d]|] //; case Eb: (term_int b) => [i|] // [<-] /=.
    move/typing_spine_prod_inv => [ha0]; rw /subst1 /= (simpl_subst_rec A0 [a] 1 1 0) //; try lia.
    rw (simpl_subst_rec A0 [a] 2 2 0) //; try lia.
    move/typing_spine_prod_inv => [_]; rw /subst1 /= simpl_subst_k //.
    rw (simpl_subst_rec A0 [b] 1 1 0) //=; try lia.
    move/typing_spine_prod_inv => [hc0]; rw /subst1 /= simpl_subst_k // => hs.
    have [hd0 hl] := hlit _ _ _ Ea ha0.
    apply: (hfin _ _ _ hs); apply: (hmk _ _ hd0); rw /arr_set.
    elim: hl (int_nat i) => [|x l0 hx hl0 ih] [|k] /=;
      [exact: All_nil|exact: All_nil|exact: All_cons hc0 hl0|exact: All_cons hx (ih k)].
  - case Ea: (term_arr a) hev => [[l d]|] // [<-] /=.
    move/typing_spine_prod_inv => [ha0]; rw /subst1 /= simpl_subst_k // => hs.
    have [hd0 hl] := hlit _ _ _ Ea ha0; exact (hfin _ _ (hmk _ _ hd0 hl) hs).
  - case Ea: (term_arr a) hev => [[l d]|] // [<-] /=.
    move/typing_spine_prod_inv => [ha0] hs; exact (hfin _ _ (hint _) hs).
Qed.

Lemma prim_step_typing {wfΣ : wf Σ} (HT : prim_table_wf Σ) Γ t u A :
  prim_step t u -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A.
Proof.
  case=> [kn op xs r hop hev|t' u' h] ht; last exact: (@arr_step_typing wfΣ HT _ _ _ _ h ht).
  have hkind := prim_op_eval_kind _ _ _ hev.
  have [A0 [hc hsp]] := inversion_mkApps ht.
  case: (inversion_Const Σ wfΣ hc) => cb [hwf [hd [hcons hcum]]].
  (* the integer type: [primitive_constant] computes it *)
  case ek: (primitive_constant Σ primInt) => [kint|]; last first.
  { exfalso; have [kint [cb' [hk _]]] := ptw_op _ HT _ _ hop; by rw ek in hk. }
  have hty : cst_type cb = prim_op_type kint op.
  { have [kint' [cb' [hk [hd' [_ [_ hty]]]]]] := ptw_op _ HT _ _ hop.
    rw ek in hk; case: hk => ?; subst kint'.
    by rw (declared_constant_inj _ _ (declared_constant_to_gen (wfΣ := wfΣ) hd) (declared_constant_to_gen (wfΣ := wfΣ) hd')). }
  have hcT := type_Const Σ Γ kn [] cb hwf hd hcons.
  have hsp' : typing_spine Σ Γ (cst_type cb)@[[]] (map (fun i => tInt i) xs) A.
  { exact: (typing_spine_strengthen hsp _ (validity hcT) hcum). }
  (* the spine of [prim_op_type]: [prim_arity op] products on the result *)
  have hR : Σ ;;; Γ ⊢ prim_kind_type kint (prim_res_kind_of op) ≤ A.
  { move: hsp'; rw hty /prim_op_type -(prim_op_eval_arity _ _ _ hev) /= /tImpl.
    case: xs hev {ht hsp} => [|x [|y [|z [|? ?]]]] // _;
      case: (prim_res_kind_of op) => /= hsp'.
    all: rw PCUICUnivSubst.closedu_subst_instance // in hsp'.
    1-5: exact: typing_spine_prod1 hsp'.
    1-5: exact: typing_spine_prod2 hsp'.
    1-5: exact: typing_spine_prod3 hsp'. }
  apply: (type_ws_cumul_pb (pb := Cumul) _ _ (validity ht) hR).
  apply: prim_res_typing => //. by exists kn, op.
Qed.

(** MetaRocq's typing is not preserved by [⇝p] under a context: with
    [eqb] in the table, axioms [P : bool -> Set] and
    [g : forall b : bool, P b -> bool], [Γ = [x : P (eqb 1 1)]] and
    [t = g (eqb 1 1) x : bool], the step on the first [eqb 1 1] gives
    [g true x], which needs [P (eqb 1 1) ≤ P true]. Only the head rule
    preserves it ([prim_step_typing]). Subject reduction holds for the
    typing extended with the rules (RewTyping.v, RewMeta.v:
    [RewMeta.redp_typing_x]). *)

End Facts.
