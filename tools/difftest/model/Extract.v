(** Extraction of the compiler model (theories/Compile/), of the
    optimisation passes (theories/Lambda/Optimize.v) and of the executable
    conversion test (theories/Lambda/ConvFun.v) for the differential tests
    against Rocq's bytecode compiler and Rocq's [Vconv] (tools/difftest/).

    Primitive integers ([PrimInt63.int]) are extracted as OCaml's [int]
    holding the 63-bit value ([Uint63.t] of the 64-bit kernel; the plugin
    converts with [Uint63.of_int]/[to_int] without arithmetic). Only the
    type and literals are needed by the translation and the compiler; the
    operations ([PrimInt63.add], ...) are mapped to Rocq's own [Uint63]
    functions, which are the kernel's reduction of the primitives
    ([CPrimitivesRed]), for the evaluation of the conversion model.

    Only [ExtrOcamlBasic] is used (bool, list, prod, option, sumbool as
    OCaml's own types): [nat] and [Z] stay unary/binary inductives, so the
    extracted code computes exactly what the Rocq definitions compute. *)

From Stdlib Require Import ssreflect Extraction ExtrOcamlBasic List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst.
From Corelib Require Import PrimInt63.
From VMC.Spec Require Import PrimOps ArrOps PrimRed.
From VMC.Lambda Require Import Syntax Optimize Ctable Conv ConvFun.
From VMC.Compile Require Import Bytecodes Bytegen Emit.
Import ListNotations.

(** ** Builders for the conversion test

    The plugin quotes a Rocq term to a PCUIC term and builds the PCUIC
    global environment of its inductive types. The translation
    ([vm_lambda_of_term]) and the conversion test ([rtbl]) read only the
    number of parameters ([ind_npars]) and the arities of the constructors
    ([cstr_arity]) of an inductive type, and only the names and the
    let-bodies of the contexts of a match ([pcontext], [bcontext]); the
    other fields are filled with placeholders here, so the plugin need not
    build the extracted records. *)

Definition dummy_type : term := tSort sProp.

Definition vm_ctor (arity : nat) : constructor_body :=
  {| cstr_name := ""; cstr_args := []; cstr_indices := []; cstr_type := dummy_type;
     cstr_arity := arity |}.

Definition vm_oib (arities : list nat) : one_inductive_body :=
  {| ind_name := ""; ind_indices := []; ind_sort := sProp; ind_type := dummy_type;
     ind_kelim := IntoAny; ind_ctors := map vm_ctor arities; ind_projs := [];
     ind_relevance := Relevant |}.

Definition vm_mib (npars : nat) (bodies : list (list nat)) : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := npars; ind_params := [];
     ind_bodies := map vm_oib bodies; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.

(** A constant with [nu] universe variables (none: monomorphic; the
    constraints are not read) and the body [b] ([None]: an axiom or an
    opaque constant); the translation reads only the body and the
    universes. *)
Definition vm_univs (nu : nat) : universes_decl :=
  if Nat.eqb nu O then Monomorphic_ctx
  else Polymorphic_ctx (repeat nAnon nu, UnivConstraintSet.empty).

Definition vm_cb (nu : nat) (b : option term) : constant_body :=
  {| cst_type := dummy_type; cst_body := b; cst_universes := vm_univs nu;
     cst_relevance := Relevant |}.

(** [pcuic_env [(kn, npars, [arities of the constructors of each body])]
    [(kn, nu, body)]]: the constants are given newest first (a body names
    only older constants), after the inductive types. *)
Definition pcuic_env (decls : list (kername * nat * list (list nat)))
    (consts : list (kername * nat * option term)) : global_env_ext :=
  ({| universes := ContextSet.empty;
      declarations :=
        map (fun '(kn, nu, b) => (kn, ConstantDecl (vm_cb nu b))) consts ++
        map (fun '(kn, npars, bodies) => (kn, InductiveDecl (vm_mib npars bodies))) decls;
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).

(** The table of primitive operations ([PrimRed.prim_table]): the plugin
    fills it from Rocq's environment (the constants whose body is
    [Primitive op], the inductive types registered as [kernel.ind_bool],
    [kernel.ind_cmp], [kernel.ind_carry] and [kernel.ind_pair], and the
    types registered as [num.int63.type] and [array.array.type], in the
    retroknowledge). A constant listed in [ops] is not an operation on
    arrays, whatever [aops] says ([pt_op_arr_op]). *)
Definition vm_find {A} (l : list (kername * A)) (kn : kername) : option A :=
  option_map snd (find (fun '(kn', _) => eq_kername kn kn') l).

Definition vm_arr_find (ops : list (kername * prim_op)) (aops : list (kername * arr_op))
    (kn : kername) : option arr_op :=
  match vm_find ops kn with Some _ => None | None => vm_find aops kn end.

Lemma vm_arr_find_op ops aops kn : vm_find ops kn <> None -> vm_arr_find ops aops kn = None.
Proof. rw /vm_arr_find; case: (vm_find ops kn) => // _ H; by case: H. Qed.

Definition vm_prim_table (ops : list (kername * prim_op)) (aops : list (kername * arr_op))
    (b c : inductive) (ki : kername) (ca pa : inductive) (ka : kername) : prim_table :=
  {| pt_op := vm_find ops;
     pt_bool := b; pt_cmp := c; pt_int := ki; pt_carry := ca; pt_pair := pa;
     pt_arr_op := vm_arr_find ops aops; pt_array := ka;
     pt_op_arr_op := vm_arr_find_op ops aops |}.

(** The code the VM runs for [t], with the compiled bodies of the
    constants of [Σ] ([Ctable.ccode]) and the table [PT]. *)
Definition vm_code_of_term (PT : prim_table) (Σ : global_env) (t : term) : option lambda :=
  @vm_lambda_of_term PT Σ (@ccode PT Σ) t.

(** The compiled body of the constant [kn] of [Σ] ([Ctable.ccode]). *)
Definition vm_ccode (PT : prim_table) (Σ : global_env) (kn : kername) : option body_code :=
  @ccode PT Σ kn.

Definition vm_assum (na : aname) : context_decl := vass na dummy_type.

(** [vm_case ind npar u params pctx ret c brs]: the match on [c] at the
    instance [u]; [pctx] and the names of each branch are given innermost
    first (PCUIC contexts), all assumptions. *)
Definition vm_case (ind : inductive) (npar : nat) (u : Instance.t) (params : list term)
    (pctx : list aname) (ret c : term) (brs : list (list aname * term)) : term :=
  tCase {| ci_ind := ind; ci_npar := npar; ci_relevance := Relevant |}
    {| pparams := params; puinst := u; pcontext := map vm_assum pctx; preturn := ret |}
    c (map (fun '(nas, b) => {| bcontext := map vm_assum nas; bbody := b |}) brs).

(** The tested function: [conv_closed_fun] with the default checker
    flags, for the conversion problem [pb] ([Conv] or [Cumul], as
    [Vconv.vm_conv_gen]'s [cv_pb]); [sort_cmpb pb] compares two sorts for
    the problem [pb]. *)
Definition vm_conv_closed (PT : prim_table) (Σ : global_env_ext) (sort_cmpb : conv_pb -> sort -> sort -> bool)
    (pb : conv_pb) (fuel : nat) (l1 l2 : lambda) : option bool :=
  @conv_closed_fun default_checker_flags Σ (@ccode PT Σ) sort_cmpb pb fuel l1 l2.

Extraction Language OCaml.

(** Primitive integers: the type and the operations of the kernel's
    [Uint63] (rocq/kernel/uint63_63.ml), what the kernel reduces the
    primitives with. *)
Extract Constant PrimInt63.int => "Uint63.t".
Extraction Inline PrimInt63.int.
Extract Constant PrimInt63.add => "Uint63.add".
Extract Constant PrimInt63.sub => "Uint63.sub".
Extract Constant PrimInt63.mul => "Uint63.mul".
Extract Constant PrimInt63.div => "Uint63.div".
Extract Constant PrimInt63.mod => "Uint63.rem".
Extract Constant PrimInt63.divs => "Uint63.divs".
Extract Constant PrimInt63.mods => "Uint63.rems".
Extract Constant PrimInt63.lxor => "Uint63.l_xor".
Extract Constant PrimInt63.lor => "Uint63.l_or".
Extract Constant PrimInt63.land => "Uint63.l_and".
Extract Constant PrimInt63.lsl => "Uint63.l_sl".
Extract Constant PrimInt63.lsr => "Uint63.l_sr".
Extract Constant PrimInt63.asr => "Uint63.a_sr".
Extract Constant PrimInt63.eqb => "Uint63.equal".
Extract Constant PrimInt63.ltb => "Uint63.lt".
Extract Constant PrimInt63.leb => "Uint63.le".
Extract Constant PrimInt63.ltsb => "Uint63.lts".
Extract Constant PrimInt63.lesb => "Uint63.les".
Extract Constant PrimInt63.compare => "(fun x y -> let c = Uint63.compare x y in if c = 0 then Eq else if c < 0 then Lt else Gt)".
Extract Constant PrimInt63.compares => "(fun x y -> let c = Uint63.compares x y in if c = 0 then Eq else if c < 0 then Lt else Gt)".
(* the carries are those of [Uint63] (uint63.mli:93), the pairs OCaml's
   ([ExtrOcamlBasic]) *)
Extract Inductive CarryType.carry => "Uint63.carry" ["Uint63.C0" "Uint63.C1"].
Extract Constant PrimInt63.addc => "Uint63.addc".
Extract Constant PrimInt63.addcarryc => "Uint63.addcarryc".
Extract Constant PrimInt63.subc => "Uint63.subc".
Extract Constant PrimInt63.subcarryc => "Uint63.subcarryc".
Extract Constant PrimInt63.mulc => "Uint63.mulc".
Extract Constant PrimInt63.diveucl => "Uint63.diveucl".
Extract Constant PrimInt63.diveucl_21 => "Uint63.div21".
Extract Constant PrimInt63.addmuldiv => "Uint63.addmuldiv".
Extract Constant PrimInt63.head0 => "Uint63.head0".
Extract Constant PrimInt63.tail0 => "Uint63.tail0".

(** [ArrOps.max_length_nat], the unary [nat] 4194303: its definition
    ([Z.to_nat]) recurses too deep for OCaml's stack when the module is
    loaded; it is built here by a loop. This mapping is trusted. *)
Extract Constant ArrOps.max_length_nat =>
  "(let rec go acc k = if k = 0 then acc else go (S acc) (k - 1) in go O 4194303)".

Extraction "vmc_model.ml" Bytegen.compile Bytegen.compile_link_at Emit.to_memory Emit.compile_program
  Optimize.optimize
  pcuic_env vm_case vm_prim_table vm_code_of_term vm_ccode vm_conv_closed eval_fun rtbl body_mask.
