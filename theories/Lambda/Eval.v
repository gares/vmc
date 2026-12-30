(** * L1: weak call-by-value evaluation with accumulators

    Environment-based big-step semantics of the lambda IR, following the
    symbolic weak reduction of Grégoire and Leroy, "A compiled
    implementation of strong reduction" (ICFP 2002), section 3: a free
    variable is represented by an accumulator; applying an accumulator, or
    matching on one, accumulates the application or the match.

    Values follow the VM's (rocq/kernel/vmvalues.ml, rocq_values.h):
    - [Vclos ρ n body]: a closure of arity [n] (> 0) with environment [ρ];
      a partially applied closure is again a closure, whose environment
      starts with the arguments received so far (the VM's [Restart]
      closures);
    - [Vint i]: an immediate of the VM ([Val_long]): a constant
      constructor of tag [tag] is [Vint (tag_int tag)], a primitive integer
      (64-bit VM) is [Vint i] itself. As in the VM the value does not say
      which one it is; typing excludes confusing them (an integer has the
      primitive type [int], a constructor an inductive type);
    - [Vblock tag args]: a non-constant constructor, a block of tag [tag]
      (from 1) whose fields are [args]; or a product, the VM's block
      [0_[dom | codom]] (vmvalues.ml:205), i.e. [Vblock 0 [vd; vc]] with
      [vd] the value of the domain and [vc] the closure of the codomain;
    - [Vaccu a args]: an accumulator, the VM's block
      [Closure_tag[accumulate | 2 | a | arg1 | ... | argn]]: an atom and
      ONE flat array of arguments. Applying an accumulator appends the new
      arguments to the old ones ([ACCUMULATE], rocq_interp.c, copies the
      old fields and pushes the new arguments after them).
    Atoms:
    - [Arel n]: a free variable ([Aid (RelKey n)], tag [ATOM_ID_TAG]);
    - [Aswitch acc ci ρ pt brs]: a match stuck on the accumulator [acc]
      ([ATOM_SWITCH_TAG] block [[acc | vswitch]] built by
      [MAKESWITCHBLOCK]); [ci], [pt], [brs] and [ρ] stand for the [vswitch]
      record: its annotation, its code (the return-type code [sw_type_code]
      and the branches [sw_code]) and its environment ([sw_env] together
      with the saved stack [sw_stk]). Matching on an accumulator gives a
      new accumulator with this atom and no argument. As in the VM, the
      return-type code is stored, not run: only readback and conversion
      run it ([Vmvalues.type_of_switch]);
    - [Asort s] and [Aind ind]: a sort and an inductive type, the atoms
      [Asort] and [Aind] of vmvalues.ml. As in the VM (the global constants
      [Const_sort], [Const_ind] of [Vmvalues.obj_of_str_const]), a sort or
      an inductive type evaluates to an accumulator with this atom and no
      argument.
    - [Afix acc ρ defs i args]: a fixpoint stuck on its recursive argument
      [acc], an accumulator (the [ATOM_FIX_TAG] block [[acc | fix_app]]
      built by GRABREC, rocq_interp.c:791-801, where [fix_app] is the
      closure of the function [i] of the block applied to the arguments
      [args] before the recursive one: [Zfix] in vmvalues.ml). Applying it
      appends to the accumulator, as for every atom.
    - [Aproj n acc]: the projection of index [n] stuck on the accumulator
      [acc], the [ATOM_PROJ_TAG] block [[Val_int(n) | acc]] built by PROJ
      (rocq_interp.c:1183-1196; [Zproj n] in vmvalues.ml). As in the VM it
      records only the index of the field, not the record type.
    - [Aconst kn]: the global constant [kn] when it has no compiled body
      (an axiom, an opaque or an uncompiled constant): the accumulator
      [Vmvalues.val_of_constant kn] the linker puts in the global data,
      whose atom is [Aid (ConstKey kn)] (tag [ATOM_ID_TAG]).
    The other atoms of the VM ([Aid] for section variables) come with the
    constructs that create them. The VM's cofixpoint atoms
    ([ATOM_COFIX_TAG], [ATOM_COFIXEVALUATED_TAG]) are not atoms here: an
    accumulator with such an atom is the value [Vcofix], see below.

    Global constants: evaluation is parameterised by the table [G] of
    the compiled bodies of the constants ([ctable], Syntax.v; the
    [const_body_code] of the kernel's environment). [Lconst kn] evaluates
    to what the linker puts in the global data slot of [kn]
    ([Vmsymtable.slot_for_getglobal]): for a defined constant
    ([BCdefined]) the value of its code, run in the empty environment
    ([eval_to_patch]: constant bodies are closed); for the others
    ([BCconstant]) the accumulator of the atom [Aconst kn]. The VM
    computes the value once, at link time, and caches it in the slot;
    evaluation is deterministic, so evaluating the body at each
    occurrence gives the same value. [Lconst] never names an alias
    ([BCalias]): genlambda resolves aliases ([get_alias]), so there is no
    rule for them (the linker's [BCalias] case is never reached from
    genlambda's code).

    A primitive projection [Lproj p c] (PROJ [proj_arg p],
    rocq_interp.c:1151-1205) reads the field [proj_arg p] of the block
    [c] evaluates to (the VM reads it from any value that is not an
    accumulator: the tag is not checked); on an accumulator it gives the
    accumulator of the atom [Aproj (proj_arg p) acc], with no argument.
    On a cofixpoint, the cofixpoint is first forced (see below), as for a
    match.

    Mutual cofixpoints ([Lcofix init defs]) evaluate to
    [Vcofix ρ defs init []]: the cofixpoint [init] of the block [defs],
    closed by [ρ]; [Vcofix ρ defs i args] is the cofixpoint [i] applied to
    [args]. It mirrors the VM's accumulator
    [[accumulate | 2 | [Cfx_t | fcofix_i] | args]] built by CLOSURECOFIX
    (rocq_interp.c:916-972, vmbytegen.ml:66-98), where [fcofix_i] is the
    closure of the body [i], whose environment holds the accumulators of
    the block and the free variables. Applying it accumulates the arguments
    ([apply_cofix]; ACCUMULATE). A cofixpoint is unfolded only where the VM
    forces it: by a match ([Lcase]; MAKESWITCHBLOCK, rocq_interp.c:1280-1312)
    or a primitive projection ([Lproj]; PROJ, rocq_interp.c:1151-1182) whose
    argument evaluates to it. Forcing ([force]) evaluates the body of the
    cofixpoint [i], [b] under the abstraction [ids] ([decompose_Llam]), in
    the environment [cofix_env ρ defs] of the block (its [#|defs|]
    cofixpoints, the last one first, PCUIC's [cofix_subst], followed by [ρ])
    extended with the arguments; the match or the projection then goes on
    with the result, which is forced again if it is a cofixpoint (the VM
    returns to the SWITCH of the match, or to the PROJ instruction).
    Deviations from the VM:
    - no memoisation: the VM overwrites the atom of the forced accumulator
      with the result ([Cfxe_t | fcofix_i | result], the code [cont_cofix]
      of vmbytegen.ml), and a second forcing of the same accumulator reads
      it; the model evaluates the body at each forcing (evaluation is
      deterministic, [eval_det]);
    - the body is forced only when the cofixpoint has exactly the [#|ids|]
      arguments its body abstracts ([force_cofix]): the VM enters the code
      of the body, [GRAB #|ids|] after the accumulator itself, with any
      number of arguments (with fewer it returns a closure to the match;
      with more it applies the result to the rest but memoises the
      unapplied result). The bodies are eta-expanded by genlambda (and by
      Translate.v), so a well-typed cofixpoint that is matched or projected
      has that number of arguments; the model is stuck on the others;
    - a cofixpoint accumulates at most the [#|ids|] arguments of its body
      ([apply_cofix]): ACCUMULATE has no such bound, but typing excludes
      the other applications (the type of a translated cofixpoint has
      exactly [#|ids|] products, Translate.v), and the model is stuck on
      them.

    Mutual fixpoints ([Lfix init defs]) evaluate to [Vfix ρ defs init []]:
    the function [init] of the block [defs], closed by [ρ]; [Vfix ρ defs i
    args] is the function [i] applied to [args], fewer than its recursive
    argument needs. It mirrors the VM's mutual closure (CLOSUREREC,
    rocq_interp.c:846-875: one block holding the code of every function,
    pointed to at the function [i]) and its partial applications (the
    closure GRABREC builds when too few arguments are given,
    rocq_interp.c:770-783; [VCfix_partial] in vmvalues.ml). Applying the
    function [i] to arguments [all = args ++ vs], with recursive argument
    [r = lf_rarg d] (GRABREC r, rocq_interp.c:766-826):
    - with at most [r] arguments, the result is [Vfix ρ defs i all]
      (partial application);
    - when the argument [r] is an accumulator, the result is the
      accumulator of the atom [Afix] stuck on it, applied to the arguments
      after it;
    - when the argument [r] is a constructor ([is_ctor_value]: an integer
      or a block of non-zero tag), the body of the function [i], [b] under
      the abstraction [ids] ([decompose_Llam]: [ids] is empty when the body
      is not an abstraction, e.g. a let-in), is entered with [all] as a
      closure of arity [#|ids|] is (GRABREC then falls through to GRAB
      [#|ids| - 1], [GRAB -1] for [ids = []]): [b] is evaluated in the
      environment [fix_env ρ defs] of the block (the [#|defs|] functions
      of the block, the last one first, PCUIC's [fix_subst]; the VM
      reaches them by OFFSETCLOSURE, followed by [ρ]) extended with the
      arguments ([apply_fix_exact]); with too few arguments the result is
      the closure GRAB builds ([apply_fix_grab]); with too many, the
      result of the body is applied to the remaining ones
      ([apply_fix_over]). A body with no leading abstraction (a let-in
      before the first lambda, in the source or after [simplify]) is
      always over-applied: [ids = []], the body is evaluated in
      [fix_env ρ defs] and its value applied to all the arguments (GRAB
      [-1] adds one to [rocq_extra_args], then RETURN 0 applies the
      result). A recursive argument after a let-in ([lf_rarg d >= #|ids|])
      is likewise always over-applied.
    Deviation: the VM unfolds the fixpoint on any recursive argument that
    is not an accumulator (GRABREC tests [Is_accu]); a closure or a
    product there is ill-typed, and the model is stuck, as for a match on
    a closure.

    Deviations from the VM, both unavoidable at this level: closures hold
    lambda code instead of bytecode, and a match on a closure, on a product
    (a block of tag 0, which the VM's [SWITCH] sends to the accumulator
    case) or on a constructor with no branch is stuck, where the VM jumps
    somewhere; none of them happens on well-typed terms.

    A local definition [Llet na d b] evaluates [d] and then [b] with the
    value of [d] as [Lrel 0] (the VM pushes it on the stack); a pre-built
    constant [Lval c] evaluates to the integer or block [c] stands for (the
    VM loads it from the global data).

    Immediates are the VM's: a constant constructor and a primitive
    integer (64-bit VM) are both [Vint i], as both are immediates
    [Val_long] in the VM ([Machine/Values.v]). A constant constructor
    [Lint tag] evaluates to [Vint (tag_int tag)]; a literal [Luint i]
    evaluates to [Vint i] (the VM loads the immediate from the global
    data, [Const_uint]). A match on an immediate dispatches on its
    unsigned reading as a tag ([int_tag]). A primitive operation
    [Lprim kn op args] evaluates its arguments, then, as the
    [CHECK<OP>INT63] instruction (rocq_interp.c:1423-1750, [CheckPrimArgs]
    224-236):
    - when every argument is an immediate, it computes the result with
      [PrimOps.prim_op_eval] ([eval_prim]): an integer is [Vint], a
      boolean or a comparison is the constant constructor of the index of
      [true], [false] (0, 1) or [Eq], [Lt], [Gt] (0, 1, 2) in the
      registered inductive type ([value_of_prim_res]; [rocq_true] ...
      [rocq_Gt] of rocq_values.h:34-41), a carry or a pair the block of
      [C0], [C1] or [pair] holding the integers (tags 1, 2, 1:
      [rocq_tag_C0], [rocq_tag_C1], [rocq_tag_pair]);
    - otherwise ([is_imm]) it falls back on the application of the
      global value of [kn] to the arguments ([eval_prim_accu]): [kn] is a
      [Primitive] constant, without compiled body ([BCconstant],
      [Vmbytegen.compile_constant_body]), whose global value is the
      accumulator of [Aconst kn] ([Vmsymtable.slot_for_getglobal]), so the
      result is that accumulator applied to the arguments.
    An immediate that stands for a constructor never reaches an integer
    operation, nor an integer a match: typing excludes it.

    Primitive arrays. An array literal [Lparray args def] evaluates to
    [Varr vs vd], the logical value of the handle the VM builds or copies
    (an OCaml [Parray.t]). An operation [Lcamlprim kn u op (p :: args)]
    evaluates its real arguments; when none of the tested ones
    ([arr_ntested op], the [Is_accu] tests of [CHECKCAMLCALL*]) is
    closure-tagged ([is_closure_val]), the OCaml function computes the
    result ([ArrOps.arr_eval], [eval_camlprim]); otherwise the fallback
    code applies the global value of [kn] at the instance, an accumulator,
    to the type parameter and the arguments ([eval_camlprim_accu]): the
    parameter is evaluated only there, as in the VM. An argument that is
    neither an array nor an integer where one is expected is stuck
    (typing excludes it).
    Environments list the most recent binding first: variable [Lrel n] is
    the [n]-th element. Applying a closure to [v1 ... vk] evaluates its body
    in [rev [v1; ...; vk] ++ ρ]: the last argument is [Lrel 0].

    Universe instances. [Vuinst u] is the VM's instance block
    ([UVars.Instance.t], with an empty array of qualities), which only
    [SUBSTINSTANCE] and the conversion test inspect. The body of a
    universe-polymorphic constant ([BCdefined_poly nu mask b]) is compiled
    to a closure of arity one more than the abstraction of [b] whose first
    parameter is the instance ([Vmbytegen.compile], [Bound] mode): its
    value is that of [mkLlam [anonR] b] in the empty environment, and in
    the body the instance is the last element of the environment, below
    the parameters, as on the VM's stack ([pos_instance] at the top
    level, [Kacc (sz - arity - 1)]). Closures, fixpoints, cofixpoints and
    matches capture their whole environment, hence the instance, as the
    VM captures it as the free variable [FUniv]. The current instance is
    thus [cur_inst ρ], the last element of [ρ] when it is an instance; it
    is [None] in the code compiled in [Global] mode (the terms compiled
    for conversion and the monomorphic bodies, evaluated in environments
    of accumulators and in the empty environment). With it:
    - [Lsort s] is the sort atom with no argument when [s] has no
      universe variable or the mode is [Global] ([is_closed_sort]), else
      the atom applied to the current instance ([vmbytegen.ml:601-613]),
      the substitution being done by the readback;
    - [Lind ind u] with [u] non-empty is the atom [Aind ind] applied to
      the instance [inst_eval (cur_inst ρ) u] ([compile_instance]);
    - [Lconst kn u] with [u] non-empty applies the global value of [kn]
      to that instance ([compile_constant]): the closure above for a
      polymorphic constant, whose body is evaluated anew at each
      application (no cache, as in the VM), or the accumulator of
      [Aconst kn] ([BCconstant]), whose argument 0 is the instance.
    [inst_eval ι u] is the instance [compile_instance] computes, in one
    function for its three cases ([subst_instance_instance], the two
    shortcuts being cases of it, [inst_eval_toplevel] and
    [inst_eval_closed]). Deviations: a variable of [u] out of the range
    of the current instance, on which [SUBSTINSTANCE] raises an OCaml
    exception, is stuck; so is a polymorphic constant applied to an
    instance whose length is not the size of its universe context, and
    a monomorphic one applied to a non-empty instance (both ill-typed:
    [consistent_instance_ext]); the VM would run the body. *)

From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From Stdlib Require Import ZArith.
From Corelib Require Import PrimInt63.
From Stdlib Require Uint63.
From VMC.Spec Require Import PrimOps ArrOps.
From VMC.Lambda Require Import Syntax.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** The immediate of the constant constructor of tag [tag] ([Val_int]),
    and the tag a match reads from an immediate (unsigned). *)
Definition tag_int (tag : nat) : int := Uint63.of_Z (Z.of_nat tag).
Definition int_tag (i : int) : nat := Z.to_nat (Uint63.to_Z i).

(** The tags of the constructors are below [2 ^ 63]: the round trip. *)
Lemma int_tag_tag_int tag : (Z.of_nat tag < Uint63.wB)%Z -> int_tag (tag_int tag) = tag.
Proof.
move=> h; rw /int_tag /tag_int Uint63.of_Z_spec Z.mod_small ?Nat2Z.id //.
split; [exact: Nat2Z.is_nonneg|exact: h].
Qed.

Lemma tag_int_inj t1 t2 : (Z.of_nat t1 < Uint63.wB)%Z -> (Z.of_nat t2 < Uint63.wB)%Z ->
  tag_int t1 = tag_int t2 -> t1 = t2.
Proof. by move=> h1 h2 e; rw -(int_tag_tag_int _ h1) -(int_tag_tag_int _ h2) e. Qed.

Inductive value : Type :=
| Vclos (ρ : list value) (arity : nat) (body : lambda)
| Vint (i : int)
| Vblock (tag : nat) (args : list value)
| Vaccu (a : atom) (args : list value)
| Vfix (ρ : list value) (defs : list lfixdef) (i : nat) (args : list value)
| Vcofix (ρ : list value) (defs : list (lambda * lambda)) (i : nat) (args : list value)
| Vuinst (u : list Level.t)
(** a primitive array: its elements and its default *)
| Varr (es : list value) (d : value)
with atom : Type :=
| Arel (n : nat)
| Aswitch (acc : value) (ci : case_info) (ρ : list value) (pt : lambda) (brs : lam_branches)
| Asort (s : sort)
| Aind (ind : inductive)
| Afix (acc : value) (ρ : list value) (defs : list lfixdef) (i : nat) (args : list value)
| Aproj (n : nat) (acc : value)
| Aconst (kn : kername).

Abbreviation env := (list value).

(** The current universe instance: the last element of the environment
    when it is an instance (see the header). *)
Fixpoint cur_inst (ρ : env) : option (list Level.t) :=
  match ρ with
  | [] => None
  | [Vuinst u] => Some u
  | _ :: ρ => cur_inst ρ
  end.

(** [Vmbytegen.is_closed_sort] (no sort qualities): in [Global] mode
    ([None]) every sort is closed. *)
Definition is_closed_sort (ι : option (list Level.t)) (s : sort) : bool :=
  match ι with
  | None => true
  | Some _ => closedu_sort 0 s
  end.

Lemma closedu_is_closed_sort ι s : closedu_sort 0 s -> is_closed_sort ι s.
Proof. by case: ι. Qed.

(** [UVars.subst_instance_level], partial: a variable out of the range of
    the instance has no value (the VM raises [Invalid_argument]). *)
Definition subst_level (ι : list Level.t) (l : Level.t) : option Level.t :=
  match l with
  | Level.lvar n => nth_error ι n
  | _ => Some l
  end.

(** The instance that [Vmbytegen.compile_instance] computes for [u] in
    the current instance [ι]: [u] itself in [Global] mode, else
    [UVars.subst_instance_instance ι u]. *)
Definition inst_eval (ι : option (list Level.t)) (u : list Level.t) : option (list Level.t) :=
  match ι with
  | None => Some u
  | Some ι => map_option_out (map (subst_level ι) u)
  end.

(** The functions of a block of mutual fixpoints: [fix_vals ρ defs n] is
    [[Vfix ρ defs (n-1) []; ...; Vfix ρ defs 0 []]], PCUIC's [fix_subst]
    (the last function is the variable 0 of the bodies). *)
Fixpoint fix_vals (ρ : env) (defs : list lfixdef) (n : nat) : env :=
  match n with
  | 0 => []
  | S n => Vfix ρ defs n [] :: fix_vals ρ defs n
  end.

(** The environment of the bodies of a block of mutual fixpoints. *)
Definition fix_env (ρ : env) (defs : list lfixdef) : env :=
  fix_vals ρ defs #|defs| ++ ρ.

(** The cofixpoints of a block of mutual cofixpoints: [cofix_vals ρ defs n]
    is [[Vcofix ρ defs (n-1) []; ...; Vcofix ρ defs 0 []]], PCUIC's
    [cofix_subst]. *)
Fixpoint cofix_vals (ρ : env) (defs : list (lambda * lambda)) (n : nat) : env :=
  match n with
  | 0 => []
  | S n => Vcofix ρ defs n [] :: cofix_vals ρ defs n
  end.

(** The environment of the bodies of a block of mutual cofixpoints. *)
Definition cofix_env (ρ : env) (defs : list (lambda * lambda)) : env :=
  cofix_vals ρ defs #|defs| ++ ρ.

Lemma map_Vint_inj xs ys : map Vint xs = map Vint ys -> xs = ys.
Proof. by elim: xs ys => [|x xs IH] [|y ys] //= [-> /IH ->]. Qed.

Lemma length_fix_vals ρ defs n : #|fix_vals ρ defs n| = n.
Proof. by elim: n => //= n ->. Qed.

Lemma length_fix_env ρ defs : #|fix_env ρ defs| = #|defs| + #|ρ|.
Proof. by rw /fix_env length_app length_fix_vals. Qed.

Lemma forallb_fix_vals (p : value -> bool) ρ defs n :
  (forall j, p (Vfix ρ defs j [])) -> forallb p (fix_vals ρ defs n).
Proof. by move=> H; elim: n => //= n ->; rw H. Qed.

Lemma fix_vals_nth ρ defs n j :
  j < n -> nth_error (fix_vals ρ defs n) j = Some (Vfix ρ defs (n - 1 - j) []).
Proof.
elim: n j => [|n IH] j Hj; first lia.
case: j Hj => [|j] Hj /=; first by do 2 f_equal; lia.
by rw IH; [lia|do 2 f_equal; lia].
Qed.

Lemma fix_env_nth_rec ρ defs j :
  j < #|defs| -> nth_error (fix_env ρ defs) j = Some (Vfix ρ defs (#|defs| - 1 - j) []).
Proof.
move=> Hj; rw /fix_env nth_error_app1 ?length_fix_vals //.
exact: fix_vals_nth.
Qed.

Lemma fix_env_nth_fv ρ defs j :
  nth_error (fix_env ρ defs) (#|defs| + j) = nth_error ρ j.
Proof.
rw /fix_env nth_error_app2 length_fix_vals; first lia.
by rw (_ : #|defs| + j - #|defs| = j); first lia.
Qed.

Lemma length_cofix_vals ρ defs n : #|cofix_vals ρ defs n| = n.
Proof. by elim: n => //= n ->. Qed.

Lemma length_cofix_env ρ defs : #|cofix_env ρ defs| = #|defs| + #|ρ|.
Proof. by rw /cofix_env length_app length_cofix_vals. Qed.

Lemma forallb_cofix_vals (p : value -> bool) ρ defs n :
  (forall j, p (Vcofix ρ defs j [])) -> forallb p (cofix_vals ρ defs n).
Proof. by move=> H; elim: n => //= n ->; rw H. Qed.

Lemma cofix_vals_nth ρ defs n j :
  j < n -> nth_error (cofix_vals ρ defs n) j = Some (Vcofix ρ defs (n - 1 - j) []).
Proof.
elim: n j => [|n IH] [|j] Hj /=; try lia.
- by congr (Some (Vcofix _ _ _ _)); lia.
- by rw IH; [lia|congr (Some (Vcofix _ _ _ _)); lia].
Qed.

(** A cofixpoint accumulator: the values a match or a projection forces. *)
Definition is_cofix (v : value) : bool :=
  match v with
  | Vcofix _ _ _ _ => true
  | _ => false
  end.

(** A value on which a fixpoint unfolds: a constant constructor or a
    block of non-zero tag (a constructor with arguments, not a
    product). *)
Definition is_ctor_value (v : value) : bool :=
  match v with
  | Vint _ => true
  | Vblock tag _ => 0 <? tag
  | _ => false
  end.

(** The value of a structured constant: the integer or the block it stands
    for. *)
Fixpoint value_of_sconst (c : sconst) : value :=
  match c with
  | SCint tag => Vint (tag_int tag)
  | SCblock tag args => Vblock tag (map value_of_sconst args)
  | SCuint i => Vint i
  end.

(** An immediate of the VM ([Is_uint63], i.e. [Is_long],
    rocq_uint63_native.h:11). *)
Definition is_imm (v : value) : bool :=
  match v with
  | Vint _ => true
  | _ => false
  end.

(** A value the VM's [Is_accu] test of the OCaml calls answers true on: a
    block of [Closure_tag] (rocq_interp.c:220-222), which closures,
    fixpoints, cofixpoints and accumulators are. *)
Definition is_closure_val (v : value) : bool :=
  match v with
  | Vclos _ _ _ | Vaccu _ _ | Vfix _ _ _ _ | Vcofix _ _ _ _ => true
  | _ => false
  end.

(** The number of arguments an OCaml call tests ([CHECKCAMLCALL1],
    [CHECKCAMLCALL2_1] test the first, [CHECKCAMLCALL2] and
    [CHECKCAMLCALL3_1] the first two, rocq_interp.c:1990-2079). *)
Definition arr_ntested (op : arr_op) : nat :=
  match op with Arrayget | Arrayset => 2 | _ => 1 end.

(** The views of [ArrOps.arr_eval] on values. *)
Definition val_int (v : value) : option int :=
  match v with Vint i => Some i | _ => None end.

Definition val_arr (v : value) : option (list value * value) :=
  match v with Varr es d => Some (es, d) | _ => None end.

Definition value_of_arr_res (r : arr_res value) : value :=
  match r with
  | ARval v => v
  | ARint i => Vint i
  | ARarr es d => Varr es d
  end.

(** The integers of a list of values that are all immediates. *)
Fixpoint uints_of (vs : list value) : option (list int) :=
  match vs with
  | [] => Some []
  | Vint i :: vs =>
    match uints_of vs with
    | Some xs => Some (i :: xs)
    | None => None
    end
  | _ :: _ => None
  end.

Lemma uints_of_spec vs xs : uints_of vs = Some xs -> vs = map Vint xs.
Proof.
  elim: vs xs => [|[] // i vs IH] xs /=; first by case=> <-.
  by case E: (uints_of vs) => [ys|] // [<-] /=; rw (IH _ E).
Qed.

(** The value of the result of a primitive operation: [Vint], or the
    constant constructor of the registered [bool] ([true], [false]) or
    [comparison] ([Eq], [Lt], [Gt]), by its index (rocq_values.h:34-41),
    or the block that the handler allocates for a [carry] or a pair: a
    one-field block of tag [rocq_tag_C0 = 1] or [rocq_tag_C1 = 2]
    ([AllocCarry], rocq_interp.c:240), a two-field block of tag
    [rocq_tag_pair = 1] ([AllocPair], rocq_interp.c:241), the tags of the
    non-constant constructors [C0], [C1], [pair] (rocq_values.h:34-36). *)
Definition value_of_prim_res (r : prim_res) : value :=
  match r with
  | PRint i => Vint i
  | PRbool true => Vint (tag_int 0)
  | PRbool false => Vint (tag_int 1)
  | PRcmp Eq => Vint (tag_int 0)
  | PRcmp Lt => Vint (tag_int 1)
  | PRcmp Gt => Vint (tag_int 2)
  | PRcarry (C0 i) => Vblock 1 [Vint i]
  | PRcarry (C1 i) => Vblock 2 [Vint i]
  | PRpair (i, j) => Vblock 1 [Vint i; Vint j]
  end.

Section Eval.
Context (G : ctable).

Inductive eval : env -> lambda -> value -> Prop :=
| eval_rel ρ n v :
    nth_error ρ n = Some v ->
    eval ρ (Lrel n) v
| eval_lam ρ ids b :
    eval ρ (Llam ids b) (Vclos ρ #|ids| b)
| eval_app ρ f args vf vs v :
    eval_args ρ args vs ->
    eval ρ f vf ->
    apply vf vs v ->
    eval ρ (Lapp f args) v
| eval_int ρ tag :
    eval ρ (Lint tag) (Vint (tag_int tag))
| eval_makeblock ρ tag args vs :
    eval_args ρ args vs ->
    eval ρ (Lmakeblock tag args) (Vblock tag vs)
| eval_case_int ρ ci pt sc brs i b v :
    eval ρ sc (Vint i) ->
    nth_error (constant_branches brs) (int_tag i) = Some b ->
    eval ρ b v ->
    eval ρ (Lcase ci pt sc brs) v
| eval_case_block ρ ci pt sc brs tag vs ids b v :
    eval ρ sc (Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    eval (List.rev vs ++ ρ) b v ->
    eval ρ (Lcase ci pt sc brs) v
| eval_case_accu ρ ci pt sc brs a args :
    eval ρ sc (Vaccu a args) ->
    eval ρ (Lcase ci pt sc brs) (Vaccu (Aswitch (Vaccu a args) ci ρ pt brs) [])
| eval_sort ρ s :
    is_closed_sort (cur_inst ρ) s ->
    eval ρ (Lsort s) (Vaccu (Asort s) [])
| eval_sort_inst ρ s ι :
    cur_inst ρ = Some ι -> closedu_sort 0 s = false ->
    eval ρ (Lsort s) (Vaccu (Asort s) [Vuinst ι])
| eval_inductive ρ ind :
    eval ρ (Lind ind []) (Vaccu (Aind ind) [])
| eval_inductive_inst ρ ind u u' :
    u <> [] -> inst_eval (cur_inst ρ) u = Some u' ->
    eval ρ (Lind ind u) (Vaccu (Aind ind) [Vuinst u'])
| eval_prod ρ dom codom vd vc :
    eval ρ dom vd -> eval ρ codom vc ->
    eval ρ (Lprod dom codom) (Vblock 0 [vd; vc])
| eval_let ρ na d b vd v :
    eval ρ d vd -> eval (vd :: ρ) b v ->
    eval ρ (Llet na d b) v
| eval_val ρ c :
    eval ρ (Lval c) (value_of_sconst c)
| eval_fix ρ init defs :
    eval ρ (Lfix init defs) (Vfix ρ defs init [])
| eval_proj ρ p c tag vs v :
    eval ρ c (Vblock tag vs) -> nth_error vs (proj_arg p) = Some v ->
    eval ρ (Lproj p c) v
| eval_proj_accu ρ p c a args :
    eval ρ c (Vaccu a args) ->
    eval ρ (Lproj p c) (Vaccu (Aproj (proj_arg p) (Vaccu a args)) [])
| eval_cofix ρ init defs :
    eval ρ (Lcofix init defs) (Vcofix ρ defs init [])
| eval_case_cofix_int ρ ci pt sc brs ρc defs i args n b v :
    eval ρ sc (Vcofix ρc defs i args) ->
    force (Vcofix ρc defs i args) (Vint n) ->
    nth_error (constant_branches brs) (int_tag n) = Some b ->
    eval ρ b v ->
    eval ρ (Lcase ci pt sc brs) v
| eval_case_cofix_block ρ ci pt sc brs ρc defs i args tag vs ids b v :
    eval ρ sc (Vcofix ρc defs i args) ->
    force (Vcofix ρc defs i args) (Vblock tag vs) -> 0 < tag ->
    nth_error (nonconstant_branches brs) (tag - 1) = Some (ids, b) ->
    eval (List.rev vs ++ ρ) b v ->
    eval ρ (Lcase ci pt sc brs) v
| eval_case_cofix_accu ρ ci pt sc brs ρc defs i args a aargs :
    eval ρ sc (Vcofix ρc defs i args) ->
    force (Vcofix ρc defs i args) (Vaccu a aargs) ->
    eval ρ (Lcase ci pt sc brs) (Vaccu (Aswitch (Vaccu a aargs) ci ρ pt brs) [])
| eval_proj_cofix ρ p c ρc defs i args tag vs v :
    eval ρ c (Vcofix ρc defs i args) ->
    force (Vcofix ρc defs i args) (Vblock tag vs) ->
    nth_error vs (proj_arg p) = Some v ->
    eval ρ (Lproj p c) v
| eval_proj_cofix_accu ρ p c ρc defs i args a aargs :
    eval ρ c (Vcofix ρc defs i args) ->
    force (Vcofix ρc defs i args) (Vaccu a aargs) ->
    eval ρ (Lproj p c) (Vaccu (Aproj (proj_arg p) (Vaccu a aargs)) [])
| eval_const ρ kn mask b v :
    G kn = Some (BCdefined mask b) -> eval [] b v ->
    eval ρ (Lconst kn []) v
| eval_const_accu ρ kn :
    G kn = Some BCconstant ->
    eval ρ (Lconst kn []) (Vaccu (Aconst kn) [])
(** a polymorphic constant: its closure applied to the instance *)
| eval_const_inst ρ kn u mask b vf u' v :
    u <> [] -> G kn = Some (BCdefined_poly #|u| mask b) ->
    eval [] (mkLlam [anonR] b) vf ->
    inst_eval (cur_inst ρ) u = Some u' ->
    apply vf [Vuinst u'] v ->
    eval ρ (Lconst kn u) v
| eval_const_accu_inst ρ kn u u' :
    u <> [] -> G kn = Some BCconstant ->
    inst_eval (cur_inst ρ) u = Some u' ->
    eval ρ (Lconst kn u) (Vaccu (Aconst kn) [Vuinst u'])
| eval_uint ρ i :
    eval ρ (Luint i) (Vint i)
(** [CHECK<OP>INT63] on immediates *)
| eval_prim ρ kn op args xs r :
    eval_args ρ args (map Vint xs) ->
    prim_op_eval op xs = Some r ->
    eval ρ (Lprim kn op args) (value_of_prim_res r)
(** [CheckPrimArgs]'s fallback: the global value of [kn] (an accumulator)
    applied to the arguments *)
| eval_prim_accu ρ kn op args vs :
    eval_args ρ args vs ->
    ~~ forallb is_imm vs ->
    G kn = Some BCconstant ->
    eval ρ (Lprim kn op args) (Vaccu (Aconst kn) vs)
(** an array literal *)
| eval_parray ρ args def vs vd :
    eval_args ρ args vs -> eval ρ def vd ->
    eval ρ (Lparray args def) (Varr vs vd)
(** [CHECKCAMLCALL*] when no tested argument is a closure: the OCaml
    function computes the result; the type parameter is not evaluated *)
| eval_camlprim ρ kn u op p args vs r :
    eval_args ρ args vs ->
    ~~ existsb is_closure_val (firstn (arr_ntested op) vs) ->
    arr_eval val_int val_arr op vs = Some r ->
    eval ρ (Lcamlprim kn u op (p :: args)) (value_of_arr_res r)
(** the fallback: the global value of [kn] at the instance (an
    accumulator) applied to the parameter and the arguments *)
| eval_camlprim_accu ρ kn u u' op p args vp vs :
    eval ρ p vp -> eval_args ρ args vs ->
    existsb is_closure_val (firstn (arr_ntested op) vs) ->
    u <> [] -> G kn = Some BCconstant ->
    inst_eval (cur_inst ρ) u = Some u' ->
    eval ρ (Lcamlprim kn u op (p :: args)) (Vaccu (Aconst kn) (Vuinst u' :: vp :: vs))

with eval_args : env -> list lambda -> list value -> Prop :=
| eval_args_nil ρ : eval_args ρ [] []
| eval_args_cons ρ l ls v vs :
    eval ρ l v -> eval_args ρ ls vs -> eval_args ρ (l :: ls) (v :: vs)

(** [apply f vs v]: applying the value [f] to the non-empty list of
    arguments [vs] gives [v]. *)
with apply : value -> list value -> value -> Prop :=
| apply_exact ρ n b vs v :
    vs <> [] -> #|vs| = n ->
    eval (List.rev vs ++ ρ) b v ->
    apply (Vclos ρ n b) vs v
| apply_partial ρ n b vs :
    vs <> [] -> #|vs| < n ->
    apply (Vclos ρ n b) vs (Vclos (List.rev vs ++ ρ) (n - #|vs|) b)
| apply_over ρ n b vs1 vs2 v1 v :
    vs1 <> [] -> #|vs1| = n -> vs2 <> [] ->
    eval (List.rev vs1 ++ ρ) b v1 ->
    apply v1 vs2 v ->
    apply (Vclos ρ n b) (vs1 ++ vs2) v
| apply_accu a args vs :
    vs <> [] ->
    apply (Vaccu a args) vs (Vaccu a (args ++ vs))
| apply_fix_partial ρ defs i args vs d :
    vs <> [] -> nth_error defs i = Some d ->
    #|args ++ vs| <= lf_rarg d ->
    apply (Vfix ρ defs i args) vs (Vfix ρ defs i (args ++ vs))
| apply_fix_accu ρ defs i args vs d a aargs :
    vs <> [] -> nth_error defs i = Some d ->
    nth_error (args ++ vs) (lf_rarg d) = Some (Vaccu a aargs) ->
    apply (Vfix ρ defs i args) vs
      (Vaccu (Afix (Vaccu a aargs) ρ defs i (firstn (lf_rarg d) (args ++ vs)))
             (skipn (S (lf_rarg d)) (args ++ vs)))
| apply_fix_exact ρ defs i args vs d ids b vr v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
    #|args ++ vs| = #|ids| ->
    eval (List.rev (args ++ vs) ++ fix_env ρ defs) b v ->
    apply (Vfix ρ defs i args) vs v
| apply_fix_grab ρ defs i args vs d ids b vr :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
    #|args ++ vs| < #|ids| ->
    apply (Vfix ρ defs i args) vs
      (Vclos (List.rev (args ++ vs) ++ fix_env ρ defs) (#|ids| - #|args ++ vs|) b)
| apply_fix_over ρ defs i args vs vs1 vs2 d ids b vr v1 v :
    vs <> [] -> nth_error defs i = Some d -> decompose_Llam (lf_body d) = (ids, b) ->
    nth_error (args ++ vs) (lf_rarg d) = Some vr -> is_ctor_value vr ->
    args ++ vs = vs1 ++ vs2 -> #|vs1| = #|ids| -> vs2 <> [] ->
    eval (List.rev vs1 ++ fix_env ρ defs) b v1 ->
    apply v1 vs2 v ->
    apply (Vfix ρ defs i args) vs v
| apply_cofix ρ defs i args vs ty bd ids b :
    vs <> [] ->
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args ++ vs| <= #|ids| ->
    apply (Vcofix ρ defs i args) vs (Vcofix ρ defs i (args ++ vs))

(** [force v w]: forcing the value [v] gives [w], which is not a
    cofixpoint: a cofixpoint is unfolded, and the result forced again. *)
with force : value -> value -> Prop :=
| force_done v :
    is_cofix v = false ->
    force v v
| force_cofix ρ defs i args ty bd ids b v w :
    nth_error defs i = Some (ty, bd) -> decompose_Llam bd = (ids, b) ->
    #|args| = #|ids| ->
    eval (List.rev args ++ cofix_env ρ defs) b v ->
    force v w ->
    force (Vcofix ρ defs i args) w.

Scheme eval_mut := Induction for eval Sort Prop
  with eval_args_mut := Induction for eval_args Sort Prop
  with apply_mut := Induction for apply Sort Prop
  with force_mut := Induction for force Sort Prop.

Combined Scheme eval_apply_mut from eval_mut, eval_args_mut, apply_mut, force_mut.

End Eval.

Arguments eval_rel {G}. Arguments eval_lam {G}. Arguments eval_app {G}.
Arguments eval_int {G}. Arguments eval_makeblock {G}. Arguments eval_case_int {G}.
Arguments eval_case_block {G}. Arguments eval_case_accu {G}. Arguments eval_sort {G}.
Arguments eval_sort_inst {G}. Arguments eval_inductive_inst {G}. Arguments eval_const_inst {G}.
Arguments eval_const_accu_inst {G}.
Arguments eval_inductive {G}. Arguments eval_prod {G}. Arguments eval_let {G}.
Arguments eval_val {G}. Arguments eval_fix {G}. Arguments eval_proj {G}.
Arguments eval_proj_accu {G}. Arguments eval_const {G}. Arguments eval_const_accu {G}.
Arguments eval_args_nil {G}. Arguments eval_args_cons {G}.
Arguments apply_exact {G}. Arguments apply_partial {G}. Arguments apply_over {G}.
Arguments apply_accu {G}. Arguments apply_fix_partial {G}. Arguments apply_fix_accu {G}.
Arguments apply_fix_exact {G}. Arguments apply_fix_grab {G}. Arguments apply_fix_over {G}.
Arguments eval_cofix {G}. Arguments eval_case_cofix_int {G}.
Arguments eval_case_cofix_block {G}. Arguments eval_case_cofix_accu {G}.
Arguments eval_proj_cofix {G}. Arguments eval_proj_cofix_accu {G}.
Arguments eval_uint {G}. Arguments eval_prim {G}. Arguments eval_prim_accu {G}.
Arguments eval_parray {G}. Arguments eval_camlprim {G}. Arguments eval_camlprim_accu {G}.
Arguments apply_cofix {G}. Arguments force_done {G}. Arguments force_cofix {G}.
Arguments eval_mut {G}. Arguments eval_args_mut {G}. Arguments apply_mut {G}.
Arguments force_mut {G}. Arguments eval_apply_mut {G}.

(** Forcing gives a value that is not a cofixpoint. *)
Lemma force_not_cofix G v w : force G v w -> is_cofix w = false.
Proof. by elim. Qed.

(** ** The instance of [compile_instance] *)

(** The identity instance of a universe context of size [n]
    ([is_toplevel_inst], [is_univ_copy]): [[Var 0; ...; Var (n-1)]]. *)
Definition level_vars (n : nat) : list Level.t := map Level.lvar (seq 0 n).

Lemma inst_eval_closed ι u : closedu_level_instance 0 u -> inst_eval ι u = Some u.
Proof.
case: ι => // ι; elim: u => //= l u IH /andP [Hl /IH].
by case: l Hl => //= [|s] _; case: map_option_out => // ? [->].
Qed.

Lemma inst_eval_toplevel ι : inst_eval (Some ι) (level_vars #|ι|) = Some ι.
Proof.
rw /= /level_vars map_map.
suff H : forall l n, List.skipn n ι = l ->
    map_option_out (map (fun i => subst_level ι (Level.lvar i)) (seq n #|l|)) = Some l.
  exact: (H ι 0 (List.skipn_0 _)).
elim=> [|x l IH] n Hs //=.
have Hx : nth_error ι n = Some x by rw -(Nat.add_0_r n) -(List.nth_error_skipn) Hs.
have Hs' : List.skipn (S n) ι = l by rw (_ : S n = 1 + n) // -List.skipn_skipn Hs.
by rw Hx (IH _ Hs').
Qed.

Lemma inst_eval_length ι u u' : inst_eval ι u = Some u' -> #|u'| = #|u|.
Proof.
case: ι => [ι|[<-]] //=; elim: u u' => [|l u IH] u' /=; first by case=> <-.
by case: subst_level => // l'; case E: map_option_out => [u''|] // [<-] /=; rw (IH _ E).
Qed.

Lemma universe_plus_0 x : Universe.plus 0 x = x.
Proof.
apply/Universe.equal_exprsets => e; rw spec_plus.
by split => [[x' [H ->]]|H]; [case: x' H|exists e; case: e H].
Qed.

(** The instance computed is PCUIC's substitution of the current instance
    into [u] ([subst_instance], on the universes of the levels). *)
Lemma inst_eval_subst ι u u' : inst_eval (Some ι) u = Some u' ->
  Instance.of_level_instance u' =
  subst_instance (Instance.of_level_instance ι) (Instance.of_level_instance u).
Proof.
elim: u u' => [|l u IH] u' /=; first by case=> <-.
case E: subst_level => [l'|] //; case E2: map_option_out => [u''|] // [<-].
rw /= (IH _ E2); congr cons.
rw /subst_instance_universe /Universe.of_level Universe.concat_map_singleton.
rw /subst_instance_level_expr /= universe_plus_0.
case: l E => [|s|n] /= E; [by case: E => <-|by case: E => <-|].
by rw /Instance.of_level_instance nth_error_map E.
Qed.

Lemma cur_inst_cons2 v w ρ : cur_inst (v :: w :: ρ) = cur_inst (w :: ρ).
Proof. by case: v. Qed.

Lemma cur_inst_snoc ρ u : cur_inst (ρ ++ [Vuinst u]) = Some u.
Proof. elim: ρ => //= v ρ IH; rw IH; case: ρ IH => //=; by case: v. Qed.

Lemma cur_inst_app ρ1 ρ2 : ρ2 <> [] -> cur_inst (ρ1 ++ ρ2) = cur_inst ρ2.
Proof.
move=> Hne; elim: ρ1 => //= v ρ1 ->.
by case: ρ1 => [|w ρ1] /=; case: ρ2 Hne => // x ρ2 _; case: v.
Qed.

(** The values built in an instance: their environment ends with it. *)
Definition has_inst (v : value) : bool :=
  match v with
  | Vclos ρ _ _ | Vfix ρ _ _ _ | Vcofix ρ _ _ _ | Vblock 0 [_; Vclos ρ _ _] => isSome (cur_inst ρ)
  | _ => false
  end.

Definition atom_has_inst (a : atom) : bool :=
  match a with
  | Aswitch _ _ ρ _ _ | Afix _ ρ _ _ _ => isSome (cur_inst ρ)
  | _ => false
  end.
