(** * The bytecode compiler: a port of [Vmbytegen.compile_lam]

    A port of rocq/kernel/vmbytegen.ml on the lambda IR
    ([Lrel], [Llam], [Lapp], [Lint], [Lmakeblock], [Lcase], [Lsort],
    [Lind], [Lprod], [Llet], [Lval], [Lfix], [Lproj], [Lconst], [Luint],
    [Lprim], [Lparray], [Lcamlprim],
    theories/Lambda/Syntax.v). Each
    definition names the OCaml function it
    mirrors; the code follows the OCaml one statement by statement.

    ** Side effects

    The OCaml compiler is imperative: the free variables of the function
    being compiled ([cenv.in_env], a [ref]), its maximal stack size
    ([cenv.max_stack_size], a [ref]), the code of the closures
    ([glob_env.fun_code]) and the label counter ([Label.counter]) are
    mutable. The port threads them in a state monad ([cstate]). The order of
    the effects matters (it numbers the free variables) and is that of the
    OCaml code, where the continuation is always computed before the code
    that precedes it; where OCaml evaluates several effectful arguments of
    one call, the port follows OCaml's right-to-left evaluation order
    ([compile_fv]).

    ** Deviations from the OCaml code (all on purpose)

    - de Bruijn indices of [Lrel] are 0-based in the IR, 1-based in
      genlambda: [Lrel n] is compiled as OCaml's [Lrel (_, n+1)].
    - The return-type code of [Lcase] is compiled as in OCaml, in the
      environment [ret_env = { cenv with max_stack_size = ref 0 }]: its own
      maximal stack size, but the free variables ([in_env]) of the
      enclosing function, which the port gets by saving and resetting only
      [cs_max] around its compilation.
    - Universe instances are lists of levels (no sort qualities), so
      OCaml's [Bound (qlen, ulen)] is [Bound ulen]. OCaml's [is_closed_inst]
      and [is_closed_sort] assert that the variables are in the instance;
      the port returns [false] on any variable.
    - The universe mode of the code being compiled ([glob_env.uinstance]
      in OCaml, given to [Vmbytegen.compile]) is the field [ge_univ] of the
      global environment: [compile] compiles a program with the mode of the
      environment, which is [Global] for the program and its closed
      constants ([Link.link_env]); [compile_poly] is the [Bound] case of
      [Vmbytegen.compile], used for the bodies of polymorphic constants.
    - OCaml's [FUniv] is the constructor [FVuniv] of [fv_elem], and its
      position [fv_unv] is found by [find_at] as for the other free
      variables.
    - The number of constant constructors and of constructors with
      arguments are those of the branch lists of [Lcase]; OCaml reads them
      from the inductive declaration ([mind_nb_constant], [mind_nb_args]),
      which genlambda uses to build the branch arrays, so they agree. The
      relocation table [rtbl] of the switch annotation, which genlambda
      stores in the [Lcase] node and the IR does not have, is given by the
      [ge_rtbl] field of the global environment.
    - In the case of more than [last_non_constant_constructor_tag] (245)
      constructors with arguments, OCaml fills the array [lbl_eblocks] of
      the nested switch after building the [Kswitch] that refers to it (the
      array is mutable). The port allocates those labels before the loop
      over the branches: label numbers differ, the emitted code does not
      (every such branch starts with [Kacc 0], so [label_code] always
      creates a fresh label there).
    - [Lconst kn []] is compiled as
      [Kgetglobal kn]: OCaml's [compile_constant] with no argument is
      [comp_app] with zero arguments, i.e. [compile_get_global], which
      with an empty instance only repeats [set_max_stack_size sz] and
      emits [Kgetglobal kn]. An application [Lapp (Lconst kn []) args] is
      compiled by the generic [Lapp] case: OCaml's [compile_constant]
      ([vmbytegen.ml:637]) is [comp_app] with [compile_get_global] as the
      code of the head, which is what [compile_lam] gives on [Lconst kn]
      (the same [set_max_stack_size] calls, the same code), so both paths
      agree.
    - The mask of [Vmbytegen.compile] (unused arguments) is not computed.
    - The function codes are returned as a list of code segments instead of
      [Ksequence] instructions (see Emit.v).
    - [Lfix]: as in Rocq 9.3.0/9.3.1 ([add_grabrec] included, with its
      case of an arity-0 body, a body with a let-in before its first
      lambda, which emits [Kgrab (-1)]: the operand of [Kgrab] is an
      integer, as in OCaml; Rocq 9.4's genlambda eta-expands the bodies,
      PR #22661, and never emits it). The free-variable
      table [rfv] shared by the types and the bodies of the block is the
      state's [cs_fv] during their compilation; each type and each body
      gets its own maximal stack size, as the fresh [ref]s of
      [comp_env_fix_type] and [comp_env_fix].
    - [Lcofix]: as vmbytegen.ml:672-702. The body of a cofixpoint is
      compiled as a function of its parameters and, first, of the
      accumulator being forced ([add_grab (arity + 1)], at depth
      [arity + 1]), with the continuation [cont_cofix], which updates
      that accumulator with the result.
    - [Lparray]: OCaml compiles the term [unsafe_mkPArray args def] (or
      [unsafe_mkPArray_val]) that it builds; the port inlines the code of
      its three [Lmakeblock]s of tag 0 (the [set_max_stack_size] calls
      included), with [Kmkparray] for the [Kmakeblock (1, 0)] of the
      handle of a non-constant literal (Bytecodes.v) and the blob of a
      constant literal as [Const_blob].
    - [Lcamlprim kn u op args]: as the [Lprim] case of an operation with a
      [caml_prim] (vmbytegen.ml:822-841), with [nparams = 1] and [arity =
      1 + arr_nargs op]. The parameter is the head of [args], compiled
      by [compile_lam] directly ([comp_args] on one argument), and the
      real arguments its tail: OCaml asserts that [args] has [arity]
      elements (the IR's invariant), and [ret cont] stands for the
      assertion failure on an empty [args].
    - [label_code] and [make_branch] have no case for a continuation
      starting with [Kbranch]: no continuation given to them starts with
      it, since the only [Kbranch] is the last instruction of the fallback
      code of an OCaml call. *)

From Stdlib Require Import List ZArith Arith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From VMC.Spec Require Import ArrOps.
From VMC.Lambda Require Import Syntax.
From VMC.Compile Require Import Bytecodes.
From VMC.Machine Require Values Capacity.
From Stdlib Require Import ssreflect ssrfun ssrbool.
Import ListNotations.

(** [Obj.last_non_constant_constructor_tag] *)
Definition last_non_constant_constructor_tag : nat := 245.

(** [Vmbytegen.Config] *)
Definition stack_safety_margin : nat := 15.

(** ** Environments *)

(** [Vmbytegen.fv_or_univ], without named variables. [FVrel i] is the
    free de Bruijn variable [i] (1-based) of a function body, relative to
    the function; [FVuniv] is the universe instance ([FUniv]). *)
Inductive fv_elem := FVrel (i : nat) | FVuniv.

Definition eqb_fv_elem (a b : fv_elem) : bool :=
  match a, b with
  | FVrel i, FVrel j => i =? j
  | FVuniv, FVuniv => true
  | _, _ => false
  end.

(** [Vmbytegen.uinstance]: [Bound nu] is the mode of the body of a
    constant with [nu] universe variables. *)
Inductive uinstance := Global | Bound (nu : nat).

(** [Vmbytegen.vm_env]: [fv_rev] lists the free variables newest first; a
    variable's position (its index in the closure environment) is the
    number of variables added before it. [fv_fwd], the reverse map, is
    computed from [fv_rev] by [find_at]. *)
Record vm_env := mk_vm_env {
  size : nat;
  fv_rev : list fv_elem }.

Definition empty_fv : vm_env := mk_vm_env 0 [].

(** [Vmbytegen.push_fv] *)
Definition push_fv (d : fv_elem) (e : vm_env) : vm_env :=
  mk_vm_env (S (size e)) (d :: fv_rev e).

(** [Vmbytegen.find_at]: [FvMap.find fv env.fv_fwd]. *)
Fixpoint find_rev (fv : fv_elem) (l : list fv_elem) : option nat :=
  match l with
  | [] => None
  | d :: l => if eqb_fv_elem fv d then Some #|l| else find_rev fv l
  end.

Definition find_at (fv : fv_elem) (e : vm_env) : option nat := find_rev fv (fv_rev e).

(** [Vmbytegen.comp_env], without the mutable fields [in_env] and
    [max_stack_size], which live in the compiler state. [toplevel_univs]
    holds in the body of a polymorphic constant, whose instance is its
    first argument on the stack. [in_stack] is OCaml's [Range.t] as a
    list: the [i]-th element is the stack position of de Bruijn variable
    [i+1]. [pos_rec] gives the instructions that access the functions of
    a block of mutual fixpoints in their bodies. *)
Record comp_env := mk_comp_env {
  arity : nat;
  nb_stack : nat;
  in_stack : list nat;
  pos_rec : list instruction;
  offset : nat;
  toplevel_univs : bool }.

(** ** The compiler state *)

(** The mutable state of the OCaml compiler: [in_env] and [max_stack_size]
    of the current function, [fun_code] of [glob_env] (newest first, as
    [push_fun] conses) and the label counter (the next label). *)
Record cstate := mk_cstate {
  cs_fv : vm_env;
  cs_max : nat;
  cs_funs : list bytecodes;
  cs_lbl : label }.

Definition M (A : Type) : Type := cstate -> A * cstate.

Definition ret {A} (a : A) : M A := fun s => (a, s).
Definition bind {A B} (m : M A) (f : A -> M B) : M B :=
  fun s => let '(a, s) := m s in f a s.

Local Notation "x <- m ;; k" := (bind m (fun x => k))
  (at level 61, m at next level, right associativity).
Local Notation "' p <- m ;; k" := (bind m (fun x => let p := x in k))
  (at level 61, p pattern, m at next level, right associativity).
Local Notation "m ;;; k" := (bind m (fun _ => k))
  (at level 61, right associativity).

Definition get_fv : M vm_env := fun s => (cs_fv s, s).
Definition set_fv (e : vm_env) : M unit :=
  fun s => (tt, mk_cstate e (cs_max s) (cs_funs s) (cs_lbl s)).
Definition get_max : M nat := fun s => (cs_max s, s).
Definition set_max (n : nat) : M unit :=
  fun s => (tt, mk_cstate (cs_fv s) n (cs_funs s) (cs_lbl s)).

(** [Label.create] *)
Definition new_label : M label :=
  fun s => (cs_lbl s, mk_cstate (cs_fv s) (cs_max s) (cs_funs s) (S (cs_lbl s))).

(** [Vmbytegen.push_fun] *)
Definition push_fun (c : bytecodes) : M unit :=
  fun s => (tt, mk_cstate (cs_fv s) (cs_max s) (c :: cs_funs s) (cs_lbl s)).

(** [Vmbytegen.set_max_stack_size] *)
Definition set_max_stack_size (stack_size : nat) : M unit :=
  m <- get_max ;; if m <? stack_size then set_max stack_size else ret tt.

(** [Vmbytegen.ensure_stack_capacity], given the maximal stack size of the
    function. *)
Definition ensure_stack_capacity (max_stack : nat) (code : bytecodes) : bytecodes :=
  let used_safe := max_stack + stack_safety_margin in
  if Capacity.stack_threshold <? used_safe then Kensurestackcapacity used_safe :: code
  else code.

(** Runs [m] with a fresh [in_env] and [max_stack_size] (the new [ref]s of
    [comp_env_fun]) and returns its result with the final free variables
    and maximal stack size of the new function; restores the caller's. *)
Definition in_new_function {A} (m : M A) : M (A * vm_env * nat) :=
  fv0 <- get_fv ;; max0 <- get_max ;;
  set_fv empty_fv ;;; set_max 0 ;;;
  a <- m ;;
  fv1 <- get_fv ;; max1 <- get_max ;;
  set_fv fv0 ;;; set_max max0 ;;;
  ret (a, fv1, max1).

(** ** Creation of [comp_env]s *)

(** [Vmbytegen.add_param] *)
Fixpoint add_param (n sz : nat) (l : list nat) : list nat :=
  match n with
  | 0 => l
  | S n' => add_param n' sz ((n + sz) :: l)
  end.

(** [Vmbytegen.empty_comp_env] *)
Definition empty_comp_env : comp_env := mk_comp_env 0 0 [] [] 0 false.

(** [Vmbytegen.comp_env_fun] *)
Definition comp_env_fun (ar : nat) : comp_env :=
  mk_comp_env ar ar (add_param ar 0 []) [] 0 false.

(** [Vmbytegen.comp_env_fun ~univs:true] *)
Definition comp_env_fun_univs (ar : nat) : comp_env :=
  mk_comp_env ar ar (add_param ar 0 []) [] 0 true.

(** [Vmbytegen.comp_env_fix_type] *)
Definition comp_env_fix_type : comp_env := mk_comp_env 0 0 [] [] 0 false.

(** [Vmbytegen.comp_env_fix]: in the body of a function of the block, the
    function [ndef - 1 - i] of the block is reached by [Koffsetclosure i]
    from the last one. *)
Definition comp_env_fix (ndef ar : nat) : comp_env :=
  mk_comp_env ar ar (add_param ar 0 []) (map Koffsetclosure (seq 0 ndef)) 0 false.

(** [Vmbytegen.comp_env_cofix_type]: the environment of a cofixpoint
    closure starts with the [ndef] accumulators of the block. *)
Definition comp_env_cofix_type (ndef : nat) : comp_env := mk_comp_env 0 0 [] [] ndef false.

(** [Vmbytegen.comp_env_cofix]: in the body of a cofixpoint of the block,
    the variable [i] of the block (the cofixpoint [ndef - 1 - i]) is the
    field [ndef - 1 - i] of the environment
    ([pos_rec = Array.init ndef (fun i -> Kenvacc (ndef - 1 - i))]); the
    free variables follow ([offset = ndef]). *)
Definition comp_env_cofix (ndef ar : nat) : comp_env :=
  mk_comp_env ar ar (add_param ar 0 [])
    (map (fun i => Kenvacc (ndef - 1 - i)) (seq 0 ndef)) ndef false.

(** [Vmvalues.cofix_evaluated_tag] *)
Definition cofix_evaluated_tag : nat := 7.

(** [Vmbytegen.cont_cofix]: the continuation of the body of a cofixpoint.
    [accu] is the result, the stack is the forced accumulator [ai]
    followed by the arguments; the atom [[Cfx_t | fcofix]] of [ai] is
    replaced by [[Cfxe_t | fcofix | result]]. *)
Definition cont_cofix (ar : nat) : bytecodes :=
  [ Kpush;
    Kpush;        (* stk = res::res::ai::args::ra::... *)
    Kacc 2;
    Kfield 2;
    Kfield 0;
    Kmakeblock 2 cofix_evaluated_tag;
    Kpush;        (* stk = [Cfxe_t|fcofix|res]::res::ai::args::ra::... *)
    Kacc 2;
    Ksetfield 2;  (* ai = [At|accumulate|envofs|[Cfxe_t|fcofix|res]|args];
                     stk = res::ai::args::ra::... *)
    Kacc 0;       (* accu = res *)
    Kreturn (ar + 2) ].

(** [Vmbytegen.push_local]: a new variable on the stack at position
    [sz + 1]. *)
Definition push_local (sz : nat) (r : comp_env) : comp_env :=
  mk_comp_env (arity r) (S (nb_stack r)) (S sz :: in_stack r) (pos_rec r) (offset r)
    (toplevel_univs r).

(** [Vmbytegen.push_param] *)
Definition push_param (n sz : nat) (r : comp_env) : comp_env :=
  mk_comp_env (arity r) (nb_stack r + n) (add_param n sz (in_stack r)) (pos_rec r) (offset r)
    (toplevel_univs r).

(** ** Compilation of variables *)

(** [Vmbytegen.pos_rel] *)
Definition pos_rel (i : nat) (r : comp_env) (sz : nat) : M instruction :=
  if i <=? nb_stack r then ret (Kacc (sz - nth (i - 1) (in_stack r) 0))
  else if i - nb_stack r <=? #|pos_rec r| then ret (nth (i - nb_stack r - 1) (pos_rec r) Kstop)
  else
    let db := FVrel (i - nb_stack r - #|pos_rec r|) in
    env <- get_fv ;;
    match find_at db env with
    | Some p => ret (Kenvacc (offset r + p))
    | None =>
        let pos := size env in
        set_fv (push_fv db env) ;;;
        ret (Kenvacc (offset r + pos))
    end.

(** [Vmbytegen.pos_instance]: in the body of a polymorphic constant, the
    instance is below its [arity r] arguments; elsewhere it is a free
    variable of the function. *)
Definition pos_instance (r : comp_env) (sz : nat) : M instruction :=
  if toplevel_univs r then ret (Kacc (sz - arity r - 1))
  else
    env <- get_fv ;;
    match find_at FVuniv env with
    | Some p => ret (Kenvacc (offset r + p))
    | None =>
        let pos := size env in
        set_fv (push_fv FVuniv env) ;;;
        ret (Kenvacc (offset r + pos))
    end.

(** ** Examination of the continuation *)

(** [Vmbytegen.discard_dead_code] *)
Fixpoint discard_dead_code (cont : bytecodes) : bytecodes :=
  match cont with
  | [] => []
  | (Klabel _ | Krestart) :: _ => cont
  | _ :: cont => discard_dead_code cont
  end.

(** [Vmbytegen.label_code], without its case of a continuation that
    starts with [Kbranch] (see the header). *)
Definition label_code (cont : bytecodes) : M (label * bytecodes) :=
  match cont with
  | Klabel lbl :: _ => ret (lbl, cont)
  | _ => lbl <- new_label ;; ret (lbl, Klabel lbl :: cont)
  end.

(** The branch instruction computed by [make_branch]: [Kreturn n] or
    [Kbranch lbl] ([branch_instr]). *)
Inductive branch_kind :=
| Return (n : nat)        (* Kreturn n *)
| Branch (lbl : label).   (* Kbranch lbl *)

Definition branch_instr (b : branch_kind) : instruction :=
  match b with Return n => Kreturn n | Branch lbl => Kbranch lbl end.

(** [Vmbytegen.make_branch_2] *)
Fixpoint make_branch_2 (lbl : option label) (n : nat) (cont c : bytecodes)
    : M (branch_kind * bytecodes) :=
  match c with
  | Kreturn m :: _ => ret (Return (n + m), cont)
  | Klabel _ :: c => make_branch_2 lbl n cont c
  | Kpop m :: c => make_branch_2 lbl (n + m) cont c
  | _ =>
      match lbl with
      | Some lbl => ret (Branch lbl, cont)
      | None => lbl <- new_label ;; ret (Branch lbl, Klabel lbl :: cont)
      end
  end.

(** [Vmbytegen.make_branch], without its case of a continuation that
    starts with [Kbranch] (see the header). *)
Definition make_branch (cont : bytecodes) : M (branch_kind * bytecodes) :=
  match cont with
  | Kreturn n :: _ => ret (Return n, cont)
  | Klabel lbl :: _ => make_branch_2 (Some lbl) 0 cont cont
  | _ => make_branch_2 None 0 cont cont
  end.

(** [Vmbytegen.is_tailcall] *)
Fixpoint is_tailcall (cont : bytecodes) : option nat :=
  match cont with
  | Kreturn k :: _ => Some k
  | Klabel _ :: c => is_tailcall c
  | _ => None
  end.

(** [Vmbytegen.add_pop] *)
Fixpoint add_pop (n : nat) (cont : bytecodes) : bytecodes :=
  match cont with
  | Kpop m :: cont => add_pop (n + m) cont
  | Kreturn m :: cont => Kreturn (n + m) :: cont
  | _ => if n =? 0 then cont else Kpop n :: cont
  end.

(** [Vmbytegen.add_grab] *)
Definition add_grab (ar : nat) (lbl : label) (cont : bytecodes) : bytecodes :=
  if ar =? 1 then Klabel lbl :: cont
  else Krestart :: Klabel lbl :: Kgrab (Z.of_nat ar - 1) :: cont.

(** [Vmbytegen.add_grabrec] (Rocq 9.3.0/9.3.1). With [arity = 0] (a body
    with no leading lambda) it emits [Kgrab (-1)] ("arity 0 is possible",
    vmbytegen.ml:437-442). *)
Definition add_grabrec (rec_arg ar : nat) (lbl : label) (cont : bytecodes) : bytecodes :=
  if (ar =? 1) && (rec_arg <? ar) then Klabel lbl :: Kgrabrec 0 :: Krestart :: cont
  else Krestart :: Klabel lbl :: Kgrabrec rec_arg :: Krestart :: Kgrab (Z.of_nat ar - 1) :: cont.

(** ** Constructors *)

(** [Vmbytegen.nest_block] *)
Definition nest_block (tag ar : nat) (cont : bytecodes) : bytecodes :=
  Kconst (Const_b0 (tag - last_non_constant_constructor_tag))
  :: Kmakeblock (ar + 1) last_non_constant_constructor_tag :: cont.

(** [Vmbytegen.code_makeblock] *)
Definition code_makeblock (stack_size ar tag : nat) (cont : bytecodes) : M bytecodes :=
  if tag <? last_non_constant_constructor_tag then ret (Kmakeblock ar tag :: cont)
  else
    set_max_stack_size (stack_size + 1) ;;;
    ret (Kpush :: nest_block tag ar cont).

(** [Vmbytegen.compile_structured_constant] *)
Definition compile_structured_constant (sc : structured_constant) (sz : nat)
    (cont : bytecodes) : M bytecodes :=
  set_max_stack_size sz ;;; ret (Kconst sc :: cont).

(** [Vmlambda.as_value 0 args]: the elements of a constant array
    literal, when all are values ([Vmlambda.is_value]: [Lint], [Luint],
    [Lval]). *)
Fixpoint as_value (args : list lambda) : option (list sconst) :=
  match args with
  | [] => Some []
  | a :: args =>
      match (match a with
             | Lint t => Some (SCint t)
             | Luint i => Some (SCuint i)
             | Lval c => Some c
             | _ => None
             end), as_value args with
      | Some c, Some cs => Some (c :: cs)
      | _, _ => None
      end
  end.

(** ** Applications and free variables *)

(** [Vmbytegen.comp_args]: [args.(0)] is compiled first (it is the last
    one evaluated), at depth [sz + nargs - 1], then [args.(i)] at depth
    [sz + nargs - 1 - i], each followed by [Kpush]. *)
Definition comp_args {A} (comp_expr : A -> nat -> bytecodes -> M bytecodes)
    (args : list A) (sz : nat) (cont : bytecodes) : M bytecodes :=
  let nargs_m_1 := #|args| - 1 in
  let fix loop (i : nat) (args : list A) (c : bytecodes) : M bytecodes :=
    match args with
    | [] => ret c
    | a :: args =>
        c <- comp_expr a (sz + nargs_m_1 - i) (if i =? 0 then c else Kpush :: c) ;;
        loop (S i) args c
    end in
  loop 0 args cont.

(** [Vmbytegen.comp_app] *)
Definition comp_app {A B}
    (comp_fun : A -> nat -> bytecodes -> M bytecodes)
    (comp_arg : B -> nat -> bytecodes -> M bytecodes)
    (f : A) (args : list B) (sz : nat) (cont : bytecodes) : M bytecodes :=
  let nargs := #|args| in
  if nargs =? 0 then comp_fun f sz cont
  else
  match is_tailcall cont with
  | Some k =>
      c <- comp_fun f (sz + nargs) (Kappterm nargs (k + nargs) :: discard_dead_code cont) ;;
      comp_args comp_arg args sz (Kpush :: c)
  | None =>
      if nargs <=? 4 then
        c <- comp_fun f (sz + nargs) (Kshort_apply nargs :: cont) ;;
        comp_args comp_arg args sz (Kpush :: c)
      else
        '(lbl, cont1) <- label_code cont ;;
        c <- comp_fun f (sz + 3 + nargs) (Kapply nargs :: cont1) ;;
        c <- comp_args comp_arg args (sz + 3) (Kpush :: c) ;;
        ret (Kpush_retaddr lbl :: c)
  end.

(** [Vmbytegen.compile_fv_elem] *)
Definition compile_fv_elem (cenv : comp_env) (fv : fv_elem) (sz : nat)
    (cont : bytecodes) : M bytecodes :=
  match fv with
  | FVrel i => k <- pos_rel i cenv sz ;; ret (k :: cont)
  | FVuniv => k <- pos_instance cenv sz ;; ret (k :: cont)
  end.

(** [Vmbytegen.compile_fv]. In [compile_fv_elem cenv fvn sz (Kpush ::
    compile_fv cenv tl (sz + 1) cont)] OCaml evaluates the argument, i.e.
    the rest of the list, first. *)
Fixpoint compile_fv (cenv : comp_env) (l : list fv_elem) (sz : nat)
    (cont : bytecodes) : M bytecodes :=
  match l with
  | [] => ret cont
  | [fvn] => set_max_stack_size (sz + 1) ;;; compile_fv_elem cenv fvn sz cont
  | fvn :: tl =>
      c <- compile_fv cenv tl (sz + 1) cont ;;
      compile_fv_elem cenv fvn sz (Kpush :: c)
  end.

(** ** Global environment *)

(** What [compile_lam] reads from [glob_env.env]: the relocation table of
    an inductive type (in OCaml it comes with the [Lcase] node, from
    [mind_reloc_tbl]). And the names of the OCaml values carried by the
    atoms of sorts and inductive types, which the linker
    ([Vmsymtable.slot_for_str_cst], [Vmvalues.obj_of_str_const]) puts in
    the global data: the VM never inspects them, the abstract machine
    represents them as foreign values [Vforeign k] (Values.v), and these
    fields give their names [k] (used by [Emit.globals]).

    Global constants: [ge_const_key kn] names the OCaml value
    [ConstKey kn] carried by the [ATOM_ID_TAG] atom of the accumulator
    [Vmvalues.val_of_constant kn] of a constant without compiled body;
    [ge_const_val kn] is the value the linker puts in the global data slot
    of [kn] ([Vmsymtable.slot_for_getglobal]): the linking model. What it
    must be (the value of the compiled body, or that accumulator) is a
    hypothesis of the simulation ([const_slots], Sim.v).

    [ge_link] lists the constants whose compiled bodies ([BCdefined],
    [BCdefined_poly]) the linker loads, with the universe mode of their
    body and their code: [slot_for_getglobal] runs the code of
    such a body ([eval_to_patch]), so a value of the global data (e.g. a
    closure) may point into it. The code image of a program
    ([Emit.compile_program]) is the program's code followed by the code
    of these bodies ([image_segments]).

    [ge_makeaccu] is the number of fragments [MAKEACCU n] that the image
    has after this code, for the levels [n] from 0 ([Emit.static_code]).
    In OCaml it is the length of [relaccu_tbl] (vmvalues.ml:541-556), the
    table that [relaccu_code] grows when the conversion test compares
    fixpoints at a larger level. Nothing in a program bounds these levels,
    so the model leaves the number free: any comparison is finite, and
    some number is large enough for it.

    [ge_level_key l] names the OCaml data of the level [l] (its hash and,
    for a global level, its name) in the global data of a closed instance
    ([Emit.level_val]). [ge_univ] is the universe mode of the code being
    compiled ([glob_env.uinstance]). *)
Record glob_env := mk_glob_env {
  ge_rtbl : inductive -> reloc_table;
  ge_sort_key : sort -> nat;
  ge_ind_key : inductive -> nat;
  ge_const_key : kername -> nat;
  ge_const_val : kername -> Values.value;
  ge_link : list (kername * uinstance * lambda);
  ge_makeaccu : nat;
  ge_level_key : Level.t -> nat;
  ge_univ : uinstance }.

Definition set_univ (env : glob_env) (u : uinstance) : glob_env :=
  mk_glob_env (ge_rtbl env) (ge_sort_key env) (ge_ind_key env) (ge_const_key env)
    (ge_const_val env) (ge_link env) (ge_makeaccu env) (ge_level_key env) u.

(** ** Universes *)

Definition var_index (l : Level.t) : option nat :=
  match l with Level.lvar n => Some n | _ => None end.

Fixpoint is_level_vars (i : nat) (u : list Level.t) : bool :=
  match u with
  | [] => true
  | l :: u => (var_index l == Some i) && is_level_vars (S i) u
  end.

(** [Vmbytegen.is_toplevel_inst]: [u] is the instance [Var 0, ..., Var
    (nu - 1)] of the constant. *)
Definition is_toplevel_inst (md : uinstance) (u : list Level.t) : bool :=
  match md with
  | Global => false
  | Bound nu => (#|u| =? nu) && is_level_vars 0 u
  end.

(** [Vmbytegen.is_closed_inst] *)
Definition is_closed_inst (md : uinstance) (u : list Level.t) : bool :=
  match md with
  | Global => true
  | Bound _ => forallb (fun l => if var_index l is Some _ then false else true) u
  end.

(** [Vmbytegen.is_closed_sort] *)
Definition closed_sort (md : uinstance) (s : sort) : bool :=
  match md with
  | Global => true
  | Bound _ => closedu_sort 0 s
  end.

(** ** Matches *)

(** The labels of the branches of a switch: [lbl_consts] in order, and
    the block entries [lbl_blocks] as an association list from index to
    label, filled as OCaml fills its arrays. *)
Fixpoint set_nth {A} (l : list A) (n : nat) (a : A) : list A :=
  match l, n with
  | [], _ => []
  | _ :: l, 0 => a :: l
  | b :: l, S n => b :: set_nth l n a
  end.

(** The head of an application compiled by [compile_constant]: a constant
    with a non-empty instance. *)
Definition const_head (f : lambda) : option (kername * list Level.t) :=
  match f with
  | Lconst kn ((_ :: _) as u) => Some (kn, u)
  | _ => None
  end.

Section CompileLam.
Context (env : glob_env).

(** [Vmbytegen.compile_instance] *)
Definition compile_instance (cenv : comp_env) (u : list Level.t) (sz : nat)
    (cont : bytecodes) : M bytecodes :=
  set_max_stack_size sz ;;;
  if is_toplevel_inst (ge_univ env) u then
    k <- pos_instance cenv sz ;; ret (k :: cont)
  else if is_closed_inst (ge_univ env) u then
    compile_structured_constant (Const_univ_instance u) sz cont
  else
    k <- pos_instance cenv sz ;; ret (k :: Ksubstinstance u :: cont).

(** [Vmbytegen.compile_constant] with a non-empty instance [u]: the
    constant is applied to the instance, then to the arguments, each given
    by the function that compiles it ([ArgInstance], [ArgLambda]). *)
Definition compile_constant (cenv : comp_env) (kn : kername) (u : list Level.t)
    (args : list (nat -> bytecodes -> M bytecodes)) (sz : nat) (cont : bytecodes)
    : M bytecodes :=
  set_max_stack_size sz ;;;
  comp_app (fun (_ : unit) _ cont => ret (Kgetglobal kn :: cont)) (fun a sz cont => a sz cont)
    tt (compile_instance cenv u :: args) sz cont.

(** [Vmbytegen.compile_get_global] *)
Definition compile_get_global (cenv : comp_env) (kn : kername) (u : list Level.t) (sz : nat)
    (cont : bytecodes) : M bytecodes :=
  match u with
  | [] => set_max_stack_size sz ;;; ret (Kgetglobal kn :: cont)
  | _ => compile_constant cenv kn u [] sz cont
  end.

(** The code of the instance of an open sort ([compile_instance] of the
    [Lsort] case of [compile_lam]). *)
Definition compile_sort_instance (cenv : comp_env) (_ : unit) (sz : nat)
    (cont : bytecodes) : M bytecodes :=
  set_max_stack_size sz ;;; k <- pos_instance cenv sz ;; ret (k :: cont).

(** [Vmbytegen.compile_lam] (vmbytegen.ml:564-845), cases of the IR. *)
Fixpoint compile_lam (cenv : comp_env) (lam : lambda) (sz : nat)
    (cont : bytecodes) {struct lam} : M bytecodes :=
  set_max_stack_size sz ;;;
  match lam with
  | Lrel n =>
      k <- pos_rel (S n) cenv sz ;; ret (k :: cont)

  | Lint i => compile_structured_constant (Const_b0 i) sz cont

  | Lind ind [] => compile_structured_constant (Const_ind ind) sz cont

  | Lind ind u =>
      comp_app (fun c sz cont => compile_structured_constant c sz cont) (compile_instance cenv)
        (Const_ind ind) [u] sz cont

  | Lsort s =>
      if closed_sort (ge_univ env) s then
        compile_structured_constant (Const_sort s) sz cont
      else
        comp_app (fun c sz cont => compile_structured_constant c sz cont)
          (compile_sort_instance cenv) (Const_sort s) [tt] sz cont

  | Lval v => compile_structured_constant (Const_val v) sz cont

  | Luint i => compile_structured_constant (Const_uint i) sz cont

  | Lprim kn op args =>
      (* the operations of [PrimOps.prim_op] are not [caml_prim]s *)
      comp_args (fun a sz cont => compile_lam cenv a sz cont) args sz (Kprim op kn :: cont)

  | Lparray args def =>
      match as_value args with
      | None =>
          (* [unsafe_mkPArray args def]: [Lmakeblock 0 [Lmakeblock 0
             [Lmakeblock 0 args; def]]], the handle, the kind block
             [Array (ar, def)] and the element block, compiled inline *)
          let ar := #|args| in
          set_max_stack_size sz ;;;
          set_max_stack_size (S sz) ;;;
          let c := Kmakeblock ar 0 :: Kmakeblock 2 0 :: Kmkparray :: cont in
          c <- (if ar =? 0 then ret c
                else comp_args (fun a sz cont => compile_lam cenv a sz cont) args (S sz) c) ;;
          compile_lam cenv def sz (Kpush :: c)
      | Some vs =>
          (* [unsafe_mkPArray_val v def], followed by a copy whose label is
             the instruction itself ("dummy label, the array will never be
             an accumulator") *)
          lbl <- new_label ;;
          let cont := Klabel lbl :: Kcamlprim Arraycopy lbl :: cont in
          set_max_stack_size sz ;;;
          set_max_stack_size (S sz) ;;;
          c <- compile_structured_constant (Const_blob vs) (S sz)
                 (Kmakeblock 2 0 :: Kmakeblock 1 0 :: cont) ;;
          compile_lam cenv def sz (Kpush :: c)
      end

  | Lcamlprim kn u op args =>
      (* [nparams = 1]: the type parameter is compiled in the fallback
         code only *)
      let nargs := arr_nargs op in
      let arity := S nargs in
      '(jump, cont) <- make_branch cont ;;
      lbl_default <- new_label ;;
      cg <- compile_get_global cenv kn u (sz + arity) [Kshort_apply arity; branch_instr jump] ;;
      match args with
      | [] => ret cont (* OCaml: [assert (arity = Array.length args)] *)
      | p :: args =>
          cp <- compile_lam cenv p (sz + nargs) (Kpush :: cg) ;;
          push_fun (Klabel lbl_default :: Kpush :: cp) ;;;
          comp_args (fun a sz cont => compile_lam cenv a sz cont) args sz
            (Kcamlprim op lbl_default :: cont)
      end

  | Lconst kn [] =>
      (* [compile_constant] with no argument, i.e. [compile_get_global]
         with an empty instance (see the header) *)
      ret (Kgetglobal kn :: cont)

  | Lconst kn u => compile_constant cenv kn u [] sz cont

  | Llet _ def body =>
      (* OCaml evaluates the argument, the code of the body, first *)
      cbody <- compile_lam (push_local sz cenv) body (S sz) (add_pop 1 cont) ;;
      compile_lam cenv def sz (Kpush :: cbody)

  | Lprod dom codom =>
      cont1 <- compile_lam cenv dom (S sz) (Kmakeblock 2 0 :: cont) ;;
      compile_lam cenv codom sz (Kpush :: cont1)

  | Lproj p arg =>
      compile_lam cenv arg sz (Kproj (proj_arg p) :: cont)

  | Llam ids body =>
      let ar := #|ids| in
      let r_fun := comp_env_fun ar in
      lbl_fun <- new_label ;;
      '(cont_fun, fv, max_fun) <-
        in_new_function (compile_lam r_fun body ar [Kreturn ar]) ;;
      let cont_fun := ensure_stack_capacity max_fun cont_fun in
      push_fun (add_grab ar lbl_fun cont_fun) ;;;
      compile_fv cenv (fv_rev fv) sz (Kclosure lbl_fun (size fv) :: cont)

  | Lapp f args =>
      match const_head f with
      | Some (kn, u) =>
          compile_constant cenv kn u (map (fun a sz cont => compile_lam cenv a sz cont) args) sz cont
      | None =>
          comp_app (compile_lam cenv) (fun a sz cont => compile_lam cenv a sz cont)
            f args sz cont
      end

  | Lmakeblock tag args =>
      let ar := #|args| in
      cont <- code_makeblock (sz + ar - 1) ar tag cont ;;
      if ar =? 0 then ret cont
      else comp_args (fun a sz cont => compile_lam cenv a sz cont) args sz cont

  | Lcase ci t a branches =>
      let rtbl := ge_rtbl env (ci_ind ci) in
      let nconst := #|constant_branches branches| in
      let nallblock := S #|nonconstant_branches branches| in (* +1 : accumulate *)
      let nblock := Nat.min nallblock (S last_non_constant_constructor_tag) in
      let neblock := nallblock - last_non_constant_constructor_tag in
      '(branch1, cont) <- make_branch cont ;;
      (* Compilation of the return type, with its own maximal stack size
         ([ret_env], see the header) *)
      max0 <- get_max ;; set_max 0 ;;;
      fcode <- compile_lam cenv t sz [Kpop sz; Kstop] ;;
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
      lbl_eblocks <- (fix alloc n := match n with
                        | 0 => ret []
                        | S n => l <- new_label ;; ls <- alloc n ;; ret (l :: ls)
                        end) neblock ;;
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
        (fix loop (bs : list lambda) : M (list label * bytecodes) :=
           match bs with
           | [] => ret ([], c)
           | b :: bs =>
               '(lbls, c) <- loop bs ;;
               aux <- compile_lam cenv b sz_b (branch :: c) ;;
               '(lbl_b, code_b) <- label_code aux ;;
               ret (lbl_b :: lbls, code_b)
           end) (constant_branches branches) ;;
      (* Compilation of the branches with arguments, from the last one *)
      '(lbl_blocks, c) <-
        (fix loop (i : nat) (bs : list (list aname * lambda))
             : M (list label * bytecodes) :=
           match bs with
           | [] => ret (lbl_blocks, c)
           | (ids, body) :: bs =>
               '(lbl_blocks, c) <- loop (S i) bs ;;
               let tag := S i in
               let ar := #|ids| in
               code_b <- compile_lam (push_param ar sz_b cenv) body (sz_b + ar)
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
           end) 0 (nonconstant_branches branches) ;;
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
      compile_lam cenv a sz code_sw

  | Lfix init defs =>
      let ndef := #|defs| in
      (* the shared table of free variables [rfv] *)
      fv0 <- get_fv ;; max0 <- get_max ;;
      set_fv empty_fv ;;;
      (* Compiling types *)
      lbl_types <-
        (fix loop (ds : list lfixdef) : M (list label) :=
           match ds with
           | [] => ret []
           | (mk_lfixdef _ ty _) :: ds =>
               set_max 0 ;;;
               fcode <- compile_lam comp_env_fix_type ty 0 [Kstop] ;;
               mx <- get_max ;;
               let fcode := ensure_stack_capacity mx fcode in
               '(lbl, fcode) <- label_code fcode ;;
               push_fun fcode ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end) defs ;;
      (* Compiling bodies *)
      lbl_bodies <-
        (fix loop (ds : list lfixdef) : M (list label) :=
           match ds with
           | [] => ret []
           | (mk_lfixdef r _ bd) :: ds =>
               (* [let params, body = decompose_Llam bd]: the match keeps
                  the recursive call on a subterm *)
               let ar := #|fst (decompose_Llam bd)| in
               set_max 0 ;;;
               cont1 <- (match bd with
                         | Llam _ body => compile_lam (comp_env_fix ndef ar) body ar [Kreturn ar]
                         | _ => compile_lam (comp_env_fix ndef ar) bd ar [Kreturn ar]
                         end) ;;
               mx <- get_max ;;
               let cont1 := ensure_stack_capacity mx cont1 in
               lbl <- new_label ;;
               push_fun (add_grabrec r ar lbl cont1) ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end) defs ;;
      fv <- get_fv ;; set_fv fv0 ;;; set_max max0 ;;;
      compile_fv cenv (fv_rev fv) sz
        (Kclosurerec (size fv) init lbl_types lbl_bodies :: cont)

  | Lcofix init defs =>
      let ndef := #|defs| in
      (* the shared table of free variables [rfv] *)
      fv0 <- get_fv ;; max0 <- get_max ;;
      set_fv empty_fv ;;;
      (* Compiling types *)
      lbl_types <-
        (fix loop (ds : list (lambda * lambda)) : M (list label) :=
           match ds with
           | [] => ret []
           | (ty, _) :: ds =>
               set_max 0 ;;;
               fcode <- compile_lam (comp_env_cofix_type ndef) ty 0 [Kstop] ;;
               mx <- get_max ;;
               let fcode := ensure_stack_capacity mx fcode in
               '(lbl, fcode) <- label_code fcode ;;
               push_fun fcode ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end) defs ;;
      (* Compiling bodies *)
      lbl_bodies <-
        (fix loop (ds : list (lambda * lambda)) : M (list label) :=
           match ds with
           | [] => ret []
           | (_, bd) :: ds =>
               let ar := #|fst (decompose_Llam bd)| in
               set_max 0 ;;;
               lbl <- new_label ;;
               (* 4 stack slots are needed to update the cofix when forced *)
               set_max_stack_size (ar + 4) ;;;
               cont1 <- (match bd with
                         | Llam _ body =>
                             compile_lam (comp_env_cofix ndef ar) body (ar + 1) (cont_cofix ar)
                         | _ => compile_lam (comp_env_cofix ndef ar) bd (ar + 1) (cont_cofix ar)
                         end) ;;
               mx <- get_max ;;
               let cont1 := ensure_stack_capacity mx cont1 in
               push_fun (add_grab (ar + 1) lbl cont1) ;;;
               lbls <- loop ds ;;
               ret (lbl :: lbls)
           end) defs ;;
      fv <- get_fv ;; set_fv fv0 ;;; set_max max0 ;;;
      set_max_stack_size (sz + size fv + ndef + 2) ;;;
      compile_fv cenv (fv_rev fv) sz
        (Kclosurecofix (size fv) init lbl_types lbl_bodies :: cont)
  end.

End CompileLam.

(** ** Compilation of a term: [Vmbytegen.compile], [uclosed] case
    (vmbytegen.ml:932-943), in the mode [ge_univ env].

    Returns the free variables of the term (the toplevel environment
    [rocq_env] must hold their values, in this order, from field 2), the
    main code and the function codes, in the order [init_code @ fun_code]
    of OCaml (the most recently pushed function first). *)
Record compiled := mk_compiled {
  cp_fv : list fv_elem;
  cp_segments : list bytecodes }.

Definition init_cstate : cstate := mk_cstate empty_fv 0 [] 0.

Definition compile (env : glob_env) (lam : lambda) : compiled :=
  let '(cont, st) := compile_lam env empty_comp_env lam 0 [Kstop] init_cstate in
  let cont := ensure_stack_capacity (cs_max st) cont in
  mk_compiled (List.rev (fv_rev (cs_fv st))) (cont :: cs_funs st).

(** ** The code image: the program and the bodies of the linked constants

    Rocq's linker ([Vmsymtable.slot_for_getglobal], vmsymtable.ml:273-297)
    fills the global data slot of a defined constant with the value of its
    compiled body: [eval_to_patch] patches the body's code (compiled by
    [Vmbytegen.compile] when the constant was declared,
    [compile_constant_body]) and runs it in a code segment of its own. The
    model has one code memory: the segments of the bodies of [ge_link env]
    follow those of the program ([image_segments]), each body compiled as
    [compile] compiles a term. Deviation (labels only): the label counter
    of a body starts where the previous compilation stopped
    ([compile_at]), so that the labels of the image are distinct; OCaml
    numbers the labels of each compilation from 0, and labels are not in
    the emitted words. *)
Definition compile_at (env : glob_env) (lbl : label) (lam : lambda) : list bytecodes * label :=
  let '(cont, st) := compile_lam env empty_comp_env lam 0 [Kstop] (mk_cstate empty_fv 0 [] lbl) in
  (ensure_stack_capacity (cs_max st) cont :: cs_funs st, cs_lbl st).

(** [Vmbytegen.compile], case of a non-empty instance (vmbytegen.ml:944-956):
    the code of a closure taking the instance, then the parameters of the
    body. *)
Definition compile_poly_lam (env : glob_env) (lam : lambda) : M bytecodes :=
  let '(ids, body) := decompose_Llam lam in
  let ar := #|ids| in
  lbl_fun <- new_label ;;
  '(cont_fun, fv, max_fun) <-
    in_new_function (compile_lam env (comp_env_fun_univs ar) body (S ar) [Kreturn (S ar)]) ;;
  push_fun (add_grab (S ar) lbl_fun (ensure_stack_capacity max_fun cont_fun)) ;;;
  compile_fv empty_comp_env (fv_rev fv) 0 [Kclosure lbl_fun (size fv); Kstop].

Definition compile_poly_at (env : glob_env) (lbl : label) (lam : lambda) : list bytecodes * label :=
  let '(cont, st) := compile_poly_lam env lam (mk_cstate empty_fv 0 [] lbl) in
  (ensure_stack_capacity (cs_max st) cont :: cs_funs st, cs_lbl st).

(** The code of the body of a constant, in the mode [md] of its
    universes ([Vmbytegen.compile_constant_body]): the mode of [env] for a
    monomorphic constant. *)
Definition compile_link_at (env : glob_env) (lbl : label) (md : uinstance) (lam : lambda)
    : list bytecodes * label :=
  match md with
  | Global => compile_at env lbl lam
  | Bound 0 => compile_at (set_univ env md) lbl lam
  | Bound _ => compile_poly_at (set_univ env md) lbl lam
  end.

Fixpoint link_segments (env : glob_env) (lbl : label) (bs : list (kername * uinstance * lambda))
    : list bytecodes :=
  match bs with
  | [] => []
  | (_, md, b) :: bs =>
      let '(segs, lbl') := compile_link_at env lbl md b in segs ++ link_segments env lbl' bs
  end.

(** The label counter after the compilation of the program. *)
Definition next_label (env : glob_env) (lam : lambda) : label :=
  cs_lbl (compile_lam env empty_comp_env lam 0 [Kstop] init_cstate).2.

Definition image_segments (env : glob_env) (lam : lambda) : list bytecodes :=
  cp_segments (compile env lam) ++ link_segments env (next_label env lam) (ge_link env).
