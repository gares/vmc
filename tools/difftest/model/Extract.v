(** Extraction of the compiler model (theories/Compile/), of the
    optimisation passes (theories/Lambda/Optimize.v) and of the executable
    conversion test (theories/Lambda/ConvFun.v) for the differential tests
    against Rocq's bytecode compiler and Rocq's [Vconv] (tools/difftest/).

    Only [ExtrOcamlBasic] is used (bool, list, prod, option, sumbool as
    OCaml's own types): [nat] and [Z] stay unary/binary inductives, so the
    extracted code computes exactly what the Rocq definitions compute. *)

From Stdlib Require Import Extraction ExtrOcamlBasic List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst.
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

(** A monomorphic constant with the body [b] ([None]: an axiom or an
    opaque constant); the translation reads only the body and the
    universes. *)
Definition vm_cb (b : option term) : constant_body :=
  {| cst_type := dummy_type; cst_body := b; cst_universes := Monomorphic_ctx;
     cst_relevance := Relevant |}.

(** [pcuic_env [(kn, npars, [arities of the constructors of each body])]
    [(kn, body)]]: the constants are given newest first (a body names
    only older constants), after the inductive types. *)
Definition pcuic_env (decls : list (kername * nat * list (list nat)))
    (consts : list (kername * option term)) : global_env_ext :=
  ({| universes := ContextSet.empty;
      declarations :=
        map (fun '(kn, b) => (kn, ConstantDecl (vm_cb b))) consts ++
        map (fun '(kn, npars, bodies) => (kn, InductiveDecl (vm_mib npars bodies))) decls;
      retroknowledge := Retroknowledge.empty |}, Monomorphic_ctx).

(** The code the VM runs for [t], with the compiled bodies of the
    constants of [Σ] ([Ctable.ccode]). *)
Definition vm_code_of_term (Σ : global_env) (t : term) : option lambda :=
  vm_lambda_of_term Σ (ccode Σ) t.

Definition vm_assum (na : aname) : context_decl := vass na dummy_type.

(** [vm_case ind npar params pctx ret c brs]: the match on [c]; [pctx] and
    the names of each branch are given innermost first (PCUIC contexts),
    all assumptions. *)
Definition vm_case (ind : inductive) (npar : nat) (params : list term) (pctx : list aname)
    (ret c : term) (brs : list (list aname * term)) : term :=
  tCase {| ci_ind := ind; ci_npar := npar; ci_relevance := Relevant |}
    {| pparams := params; puinst := []; pcontext := map vm_assum pctx; preturn := ret |}
    c (map (fun '(nas, b) => {| bcontext := map vm_assum nas; bbody := b |}) brs).

(** The tested function: [conv_closed_fun] with the default checker
    flags, for the conversion problem [pb] ([Conv] or [Cumul], as
    [Vconv.vm_conv_gen]'s [cv_pb]); [sort_cmpb pb] compares two sorts for
    the problem [pb]. *)
Definition vm_conv_closed (Σ : global_env_ext) (sort_cmpb : conv_pb -> sort -> sort -> bool)
    (pb : conv_pb) (fuel : nat) (l1 l2 : lambda) : option bool :=
  @conv_closed_fun default_checker_flags Σ (ccode Σ) sort_cmpb pb fuel l1 l2.

Extraction Language OCaml.

Extraction "vmc_model.ml" Bytegen.compile Emit.to_memory Emit.compile_program
  Optimize.optimize
  pcuic_env vm_case vm_code_of_term vm_conv_closed eval_fun rtbl.
