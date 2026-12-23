(** * The linker: the values of the constants in the global data

    The simulation (Sim.v) assumes that the global data slot of each
    constant holds the value of its compiled body ([const_slotsW]). This
    file defines a loader that fills these slots, and proves the
    hypothesis for the global environment it builds, from one boolean
    check that [vm_compute] evaluates ([link_check]).

    The loader mirrors [Vmsymtable.slot_for_getglobal]
    (rocq/kernel/vmsymtable.ml:273-297): the code of the body of a defined
    constant is run in an empty environment ([eval_to_patch]) and the slot
    gets the value the run returns; a constant without body gets the
    accumulator [val_of_constant]. The code of the bodies is in the code
    image of the program ([Bytegen.image_segments]), so a body is run from
    the start of its code there ([link_starts]). Deviation: OCaml links a
    constant when some code first needs it; here all the constants of the
    table are linked, the oldest first, so that the constants a body
    refers to have their values when it runs.

    Nothing is proved about the loader itself ([load_vals]): [link_check]
    runs each body again, with all the slots filled, and compares the
    result with the slot ([link_runs]). [link_slots] derives
    [const_slotsW] from these runs, by induction on the list of constants:
    the simulation of the run of a body assumes the slots of the constants
    before it only ([before]).

    The simulation also needs that each body evaluates in L1 ([eval_ok]),
    using the constants before it. [link_check] computes this evaluation
    ([EvalFun.eval_ok_fun]).

    ** What is not supported

    - A body whose run leaves cells in the store, i.e. builds a cofixpoint:
      [body_val] gives no value, and the check fails. [const_slotsW] is
      proved in the empty world, where no value is a cofixpoint.
    - A body that uses a constant linked after it, or an alias
      ([BCalias]): the evaluation is stuck, and the check fails. Genlambda
      resolves aliases, and a constant uses older ones only.

    The values hold positions in the code image, where the code of the
    program [lam] comes first: the values computed for [lam] are the ones
    of another program only if both have code of the same size. *)

From Stdlib Require Import List ZArith Arith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Environment.
From MetaRocq.PCUIC Require Import PCUICAst.
From VMC.Machine Require Import Opcodes Values Machine.
From VMC.Machine Require CodeBound Dyn.
From Stdlib Require Uint63.
From VMC.Spec Require Import PrimRed.
From VMC.Lambda Require Import Syntax Ctable.
From VMC.Lambda Require Eval.
From VMC.Compile Require Import Bytecodes Bytegen Emit FastEmit SimEmit SimCompile SimLabels Sim SimProgram.
From VMC.Compile Require Import StaticSyn Static EvalFun.
From Stdlib Require Import ssreflect ssrfun ssrbool.
From VMC.Util Require Import Lists.
Import ListNotations.

Open Scope nat_scope.

Module L := VMC.Lambda.Eval.

(** ** Equality of machine values *)

Definition eqb_codeptr (p q : codeptr) : bool :=
  match p, q with
  | Cpos a, Cpos b => (a =? b)%Z
  | Caccumulate, Caccumulate => true
  | _, _ => false
  end.

Definition eqb_list {A} (f : A -> A -> bool) : list A -> list A -> bool :=
  fix eqb_list l1 l2 :=
    match l1, l2 with
    | [], [] => true
    | x :: l1, y :: l2 => f x y && eqb_list l1 l2
    | _, _ => false
    end.

Fixpoint eqb_val (v w : value) : bool :=
  match v, w with
  | Vint a, Vint b => PrimInt63.eqb a b
  | Vblock t fs, Vblock t' fs' => (t =? t')%Z && eqb_list eqb_val fs fs'
  | Vclos p i fs, Vclos p' i' fs' => eqb_codeptr p p' && (i =? i')%Z && eqb_list eqb_val fs fs'
  | Vcode p, Vcode p' | Vretaddr p, Vretaddr p' => eqb_codeptr p p'
  | Vforeign k, Vforeign k' => k =? k'
  | Vinfix cps fs i, Vinfix cps' fs' i' =>
      eqb_list eqb_codeptr cps cps' && eqb_list eqb_val fs fs' && (i =? i')
  | Vcodes cps, Vcodes cps' => eqb_list eqb_codeptr cps cps'
  | Vref l, Vref l' => l =? l'
  | Vextra n, Vextra n' => n =? n'
  | _, _ => false
  end.

Lemma eqb_codeptr_eq p q : eqb_codeptr p q -> p = q.
Proof. by case: p q => [a|] [b|] //= /Z.eqb_eq ->. Qed.

Lemma eqb_codeptrs_eq l1 l2 : eqb_list eqb_codeptr l1 l2 -> l1 = l2.
Proof. by elim: l1 l2 => [|x l1 IH] [|y l2] //= /andP [/eqb_codeptr_eq -> /IH ->]. Qed.

Fixpoint eqb_val_eq (v w : value) {struct v} : eqb_val v w -> v = w.
Proof.
have Hl : forall fs fs', Forall (fun x => forall y, eqb_val x y -> x = y) fs ->
    eqb_list eqb_val fs fs' -> fs = fs'.
{ move=> fs fs' H; elim: H fs' => [|x l Hx _ IH] [|y fs'] //= /andP [/Hx -> /IH ->] //. }
destruct v as [a|t fs|p i fs|p|p|k|cps fs i|cps|l|n];
  destruct w as [a'|t' fs'|p' i' fs'|p'|p'|k'|cps' fs' i'|cps'|l'|n'];
  move=> //= H.
- by rw (Uint63.eqb_correct _ _ H).
- move/andP: H => [/Z.eqb_eq -> H]; congr Vblock; apply: Hl H.
  by clear -eqb_val_eq; induction fs; constructor; auto.
- move/andP: H => [/andP [/eqb_codeptr_eq -> /Z.eqb_eq ->] H]; congr Vclos; apply: Hl H.
  by clear -eqb_val_eq; induction fs; constructor; auto.
- by rw (eqb_codeptr_eq _ _ H).
- by rw (eqb_codeptr_eq _ _ H).
- by move/Nat.eqb_eq: H => ->.
- move/andP: H => [/andP [/eqb_codeptrs_eq -> H] /Nat.eqb_eq ->]; congr Vinfix; apply: Hl H.
  by clear -eqb_val_eq; induction fs; constructor; auto.
- by rw (eqb_codeptrs_eq _ _ H).
- by move/Nat.eqb_eq: H => ->.
- by move/Nat.eqb_eq: H => ->.
Qed.

(** ** Tables of compiled constants as lists

    [ctab_get] reads such a list as a [ctable]. [ctab_of Σ] lists the
    table [ccode Σ], compiling each constant once ([ccode Σ] is a
    function, which compiles the body of a constant again at each
    lookup). The newest constant comes first; a name bound to [None]
    hides the older ones. *)

Definition ctab : Type := list (kername * option body_code).

Fixpoint ctab_get (tab : ctab) : ctable :=
  match tab with
  | [] => fun _ => None
  | (kn, o) :: tab => fun kn' => if eqb kn' kn then o else ctab_get tab kn'
  end.

Section CtabOf.
Context `{PT : prim_table}.

Fixpoint ctab_decls (Σ : global_env) (decls : global_declarations) : ctab :=
  match decls with
  | [] => []
  | (kn, ConstantDecl cb) :: decls =>
    let tab := ctab_decls Σ decls in
    (kn, Some (compile_constant_body Σ (ctab_get tab) cb)) :: tab
  | (kn, InductiveDecl _) :: decls => (kn, None) :: ctab_decls Σ decls
  end.

Definition ctab_of (Σ : global_env) : ctab := ctab_decls Σ (declarations Σ).

Lemma ctab_of_ccode Σ : ctab_get (ctab_of Σ) = ccode Σ.
Proof.
rw /ctab_of /ccode; elim: (declarations Σ) => [|[kn [cb|mib]] decls IH] //=.
- by rw IH.
- by rw IH.
Qed.

End CtabOf.

Lemma ctab_get_In tab kn o : ctab_get tab kn = Some o -> In kn (map fst tab).
Proof.
elim: tab => [|[k o'] tab IH] //=.
by case: (eqb_spec kn k) => [->|_]; [left|move=> /IH; right].
Qed.

(** The bodies to link, the oldest first, with the universe mode of
    their compilation. *)
Definition links (tab : ctab) : list (kername * uinstance * lambda) :=
  flat_map (fun '(kn, _) => match ctab_get tab kn with
                            | Some (BCdefined _ b) => [(kn, Global, b)]
                            | Some (BCdefined_poly nu _ b) => [(kn, Bound nu, b)]
                            | _ => []
                            end) (List.rev tab).

Lemma links_spec tab kn b :
  In (kn, Global, b) (links tab) <-> exists m, ctab_get tab kn = Some (BCdefined m b).
Proof.
rw /links in_flat_map; split.
- move=> [[k o] [_ H]]; move: H; case E: (ctab_get tab k) => [[m b'|k'||nu m b']|] //= [E'|//].
  all: inversion E'; subst; by exists m.
- move=> [m E]; have /in_map_iff [[k o] [/= Ek Hin]] := ctab_get_In _ _ _ E; subst k.
  by exists (kn, o); split; [apply/in_rev; rw rev_involutive|rw E; left].
Qed.

Lemma links_poly tab kn nu m b :
  ctab_get tab kn = Some (BCdefined_poly nu m b) -> In (kn, Bound nu, b) (links tab).
Proof.
move=> E; rw /links in_flat_map; have /in_map_iff [[k o] [/= Ek Hin]] := ctab_get_In _ _ _ E; subst k.
by exists (kn, o); split; [apply/in_rev; rw rev_involutive|rw E; left].
Qed.

Definition is_global (md : uinstance) : bool := if md is Global then true else false.

(** ** The linked environment

    [link_env ge0 tab vals] is [ge0] (the relocation tables, the names of
    the atoms and the number of MAKEACCU fragments) with the constants of
    [tab]: the accumulator of a constant without body, and the value of a
    defined one in [vals]. The slot of any other name holds the integer 0. *)

Fixpoint get_val (vals : list (kername * value)) (kn : kername) : value :=
  match vals with
  | [] => Vint 0
  | (k, v) :: vals => if eqb kn k then v else get_val vals kn
  end.

Definition link_env (ge0 : glob_env) (tab : ctab) (vals : list (kername * value)) : glob_env :=
  mk_glob_env (ge_rtbl ge0) (ge_sort_key ge0) (ge_ind_key ge0) (ge_const_key ge0)
    (fun kn => match ctab_get tab kn with
               | Some BCconstant => accu_of (atom_id (ge_const_key ge0 kn)) []
               | _ => get_val vals kn
               end)
    (links tab) (ge_makeaccu ge0) (ge_level_key ge0) Global.

(** ** Running a body *)

(** The positions in the image of the codes of the linked bodies, those of
    [Bytegen.link_segments] placed from [pos]. *)
Fixpoint link_starts (env : glob_env) (lbl : label) (pos : Z)
    (bs : list (kername * uinstance * lambda)) : list Z :=
  match bs with
  | [] => []
  | (_, md, b) :: bs =>
    let '(segs, lbl') := compile_link_at env lbl md b in
    pos :: link_starts env lbl' (pos + isize (concat (map emit_code segs))) bs
  end.

Definition image_starts (ge : glob_env) (lam : lambda) : list Z :=
  link_starts ge (next_label ge lam) (isize (term_items ge lam)) (ge_link ge).

(** The value that the code at [q] returns, from an empty stack and an
    empty store (the code of a closed term does not read [accu] nor
    [rocq_env]); [None] if it does not stop in [fuel] steps, or if it
    leaves cells in the store. *)
Definition body_state (q : Z) : state := mkState (Cpos q) [] (Vint 0) (Vint 0) 0 [].

Definition body_val (fuel : nat) (c : code) (gd : list value) (q : Z) : option value :=
  match run fuel c gd (body_state q) with
  | Some (Halt s) => if st_store s is [] then Some (st_accu s) else None
  | _ => None
  end.

(** ** The loader *)

(** [Vmsymtable.slot_for_getglobal] fills the slot of [kn], here in the
    global data [gd] of the relocations [relocs]. *)
Fixpoint set_global (kn : kername) (v : value) (relocs : list reloc_info) (gd : list value)
    : list value :=
  match relocs, gd with
  | r :: relocs, w :: gd =>
    (if r is Reloc_getglobal kn' then if eqb kn' kn then v else w else w)
      :: set_global kn v relocs gd
  | _, _ => gd
  end.

Fixpoint load_from (fuel : nat) (c : code) (relocs : list reloc_info) (gd : list value)
    (es : list (kername * Z)) (vals : list (kername * value)) : list (kername * value) :=
  match es with
  | [] => vals
  | (kn, q) :: es =>
    match body_val fuel c gd q with
    | Some v => load_from fuel c relocs (set_global kn v relocs gd) es ((kn, v) :: vals)
    | None => vals  (* [link_check] fails on these values *)
    end
  end.

(** The values of the defined constants of [tab], linked with the program
    [lam]. *)
Definition load_vals (fuel : nat) (ge0 : glob_env) (tab : ctab) (lam : lambda)
    : list (kername * value) :=
  let ge := link_env ge0 tab [] in
  let segs := image_segments ge lam in
  let '(code, relocs) := to_memory_fast segs in
  load_from fuel (code ++ static_code (max_saved segs) (ge_makeaccu ge)) relocs (globals ge relocs)
    (combine (map (fun kb => kb.1.1) (links tab)) (image_starts ge lam)) [].

(** ** The checks *)

(** The run of each body, with the global data of the image, returns the
    value in the slot of its constant. *)
Fixpoint runs_ok (fuel : nat) (ge : glob_env) (c : code) (gd : list value)
    (bs : list (kername * uinstance * lambda)) (qs : list Z) : bool :=
  match bs, qs with
  | [], [] => true
  | (kn, _, _) :: bs, q :: qs =>
    (if body_val fuel c gd q is Some w then eqb_val w (ge_const_val ge kn) else false) &&
    runs_ok fuel ge c gd bs qs
  | _, _ => false
  end.

Definition link_runs (fuel : nat) (ge : glob_env) (lam : lambda) : bool :=
  let P := compile_program ge lam in
  runs_ok fuel ge (pg_code P) (pg_globals P) (ge_link ge) (image_starts ge lam).

(** The table [G] without the defined constants that are not in [pre]. *)
Definition before (G : ctable) (pre : list kername) : ctable := fun kn =>
  match G kn with
  | Some (BCdefined m b) => if existsb (eqb kn) pre then Some (BCdefined m b) else None
  | o => o
  end.

(** Each body evaluates, using the constants of [pre] and those before
    it in the list only. *)
Fixpoint evals (G : ctable) (pre : list kername) (bs : list (kername * uinstance * lambda))
    : Prop :=
  match bs with
  | [] => True
  | (kn, _, b) :: bs => (exists v, eval_ok (before G pre) [] b v) /\ evals G (kn :: pre) bs
  end.

Fixpoint evals_fun (fuel : nat) (G : ctable) (pre : list kername)
    (bs : list (kername * uinstance * lambda)) : bool :=
  match bs with
  | [] => true
  | (kn, _, b) :: bs =>
    (if eval_ok_fun (before G pre) fuel [] b is Some _ then true else false) &&
    evals_fun fuel G (kn :: pre) bs
  end.

Lemma evals_fun_ok fuel G pre bs : evals_fun fuel G pre bs -> evals G pre bs.
Proof.
elim: bs pre => [|[[kn md] b] bs IH] pre //= /andP [+ /IH H].
by case E: eval_ok_fun => [v|] // _; split => //; exists v; apply: eval_ok_fun_sound E.
Qed.

(** The field 1 of a value is not OCaml data. *)
Definition no_foreign (v : value) : bool :=
  if field v 1 is Some (Vforeign _) then false else true.

(** All the checks, on the program [lam] (with [n] free variables), the
    table [tab] and the values [vals]. [efuel] bounds the depth of the L1
    evaluations, [fuel] the number of steps of the runs. *)
Definition link_check (efuel fuel : nat) (ge0 : glob_env) (tab : ctab)
    (vals : list (kername * value)) (n : nat) (lam : lambda) : bool :=
  let ge := link_env ge0 tab vals in
  let sts := image_bounds ge lam in
  wf_lam n lam &&
  forallb (fun kb => is_global kb.1.2 && wf_lam 0 kb.2 && wf_branches kb.2) (links tab) &&
  forallb (fun kv => no_foreign kv.2 && CodeBound.vb (fun q => existsb (Z.eqb q) sts) kv.2) vals &&
  evals_fun efuel (ctab_get tab) [] (links tab) &&
  link_runs fuel ge lam.

(** The same for a program [P] that is compiled already. *)
Definition link_check_on (P : program) (efuel fuel : nat) (ge0 : glob_env) (tab : ctab)
    (vals : list (kername * value)) (n : nat) (lam : lambda) : bool :=
  let ge := link_env ge0 tab vals in
  let sts := image_bounds ge lam in
  let bs := links tab in
  wf_lam n lam &&
  forallb (fun kb => is_global kb.1.2 && wf_lam 0 kb.2 && wf_branches kb.2) bs &&
  forallb (fun kv => no_foreign kv.2 && CodeBound.vb (fun q => existsb (Z.eqb q) sts) kv.2) vals &&
  evals_fun efuel (ctab_get tab) [] bs &&
  runs_ok fuel ge (pg_code P) (pg_globals P) bs (image_starts ge lam).

Lemma link_check_on_ok P efuel fuel ge0 tab vals n lam :
  P = compile_program (link_env ge0 tab vals) lam ->
  link_check_on P efuel fuel ge0 tab vals n lam = link_check efuel fuel ge0 tab vals n lam.
Proof. by move=> ->. Qed.

(** ** Correctness *)

Lemma before_sub G pre kn bc : before G pre kn = Some bc -> G kn = Some bc.
Proof. by rw /before; case: (G kn) => [[m b|k||nu m b]|] //; case: existsb. Qed.

Lemma star_halt_eq c gd s s1 s2 :
  star c gd s s1 -> step_rel c gd s1 (Halt s1) -> star c gd s s2 -> step_rel c gd s2 (Halt s2) ->
  s2 = s1.
Proof.
move=> H1 Hh1 H2 Hh2; move: (star_halt_det _ _ _ _ _ H1 H2 Hh2) Hh1.
by case=> [//|s0 s3 s4 Hst _] Hh1; have := step_rel_det _ _ _ _ _ Hst Hh1.
Qed.

(** The codes of the linked bodies are at [link_starts]. *)
Lemma link_starts_placed env c gd lpos bs : forall lbl pos,
  placed env c gd lpos pos (concat (map emit_code (link_segments env lbl bs))) ->
  Forall2 (fun kb q => exists lbl',
      placed env c gd lpos q (concat (map emit_code (compile_link_at env lbl' kb.1.2 kb.2).1)))
    bs (link_starts env lbl pos bs).
Proof.
elim: bs => [|[[kn md] b] bs IH] lbl pos /=; first by constructor.
case E: (compile_link_at env lbl md b) => [segs lbl'].
rw map_app concat_app => /placed_app [H1 H2]; constructor; last exact: IH H2.
by exists lbl; rw /= E.
Qed.

(** The simulation of the run of a closed body placed at [q]
    (as [SimProgram.compile_program_run_ext], for a program at 0). *)
Lemma body_run ge c gd lpos ak G q lbl b v :
  wf_lam 0 b -> eval_ok G [] b v ->
  const_slotsW ge c gd lpos ak noslot G [] ->
  placed ge c gd lpos q (concat (map emit_code (compile_at ge lbl b).1)) ->
  exists W' s', star c gd (body_state q) s' /\
    vrelW ge c gd lpos ak noslot W' v (st_accu s') /\
    store_invW ge c gd lpos ak noslot G W' (st_store s') /\ step_rel c gd s' (Halt s').
Proof.
move=> Hwf Hev Hcs; rw /compile_at.
case Ecl: (compile_lam ge empty_comp_env b 0 [Kstop] (mk_cstate empty_fv 0 [] lbl)) => [code0 st] /=.
move=> /placed_app [Hp0 Hpf].
have Hfuns : Sim.Funs ge c gd lpos (cs_funs st) by eexists; exact: Hpf.
set R := mkRegs [] (Vint 0) (Vint 0) 0 [].
have [s1 [Hs1 Hm1]] := ens_step (off:=0) ge c gd lpos _ _ _ R Hp0 (Nat.le_refl 0).
have Hscope := compile_lam_scope ge empty_comp_env b 0 [Kstop] _ code0 st 0 Hwf Ecl ltac:(by []).
have Henv : env_relW (off:=0) ge c gd lpos ak noslot [] [] empty_comp_env 0 (List.rev (fv_rev (cs_fv st))) R.
{ split; first by rw /=; lia.
  split; first by move=> i /= Hi; lia.
  split; first by rw /rec_relW /= => j Hj; lia.
  split.
    move=> q' j Hq; exfalso.
    have Hin : In (FVrel j) (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
    by move: Hscope => /Forall_forall /(_ _ Hin) /=; lia.
  split => // q' Hq.
  have Hin : In FVuniv (fv_rev (cs_fv st)) by apply/in_rev; apply: nth_error_In Hq.
  by move: Hscope => /Forall_forall /(_ _ Hin). }
have := (proj1 (sim ge c gd lpos ak G [] Hcs)) _ _ _ Hev Global empty_comp_env 0 [Kstop]
  code0 _ st _ 0 s1 R I Hwf Ecl erefl ltac:(by exists []; rw rev_eq app_nil_r) Hfuns
  ltac:(by split => // i pos; rw nth_error_nil) Hm1 Henv ltac:(by constructor) (le_n 0)
  (tail_ret_none [Kstop] 0 erefl).
rw /PostW /= => -[W' [w [s2 [HW [Hs2 [Hvw [Hσ2 Hm2]]]]]]].
have [q' [Eq [Hd _]]] := matchk_dec ge c gd lpos _ _ _ _ Istop Hm2 erefl erefl erefl.
exists W', s2; split; first by apply: Dyn.gstar_star; apply: Dyn.gstar_trans Hs1 Hs2.
split; first by rw Eq.
by split => //; apply: SR_stop; rw Eq; exact: Hd.
Qed.

(** If the run of the body returns a value and leaves no cell, this value
    is related to that of the body, in the empty world. *)
Lemma body_val_vrel fuel ge c gd lpos ak G q lbl b v w :
  wf_lam 0 b -> eval_ok G [] b v ->
  const_slotsW ge c gd lpos ak noslot G [] ->
  placed ge c gd lpos q (concat (map emit_code (compile_at ge lbl b).1)) ->
  body_val fuel c gd q = Some w ->
  vrelW ge c gd lpos ak noslot [] v w.
Proof.
move=> Hwf Hev Hcs Hp; rw /body_val.
case Er: run => [[s|s]|] //; case Es: (st_store s) => [|? ?] // [<-].
have [Hs Hh] := run_halt _ _ _ _ _ Er.
have [W' [s' [Hs' [Hvw [Hσ Hh']]]]] := body_run _ _ _ _ _ _ _ _ _ _ Hwf Hev Hcs Hp.
have E := star_halt_eq _ _ _ _ _ Hs Hh Hs' Hh'; subst s'.
by move: Hσ; rw Es => Hσ; inversion Hσ; subst W'.
Qed.

(** The slots of the constants, one after the other. *)
Lemma slots_from fuel ge c gd lpos ak G bs : forall pre qs,
  (forall kn m b, G kn = Some (BCdefined m b) -> In kn (map (fun kb => kb.1.1) bs) ->
     In (kn, Global, b) bs) ->
  (forall kn b, In (kn, Global, b) bs -> exists m, G kn = Some (BCdefined m b)) ->
  Forall link_ok bs ->
  Forall2 (fun kb q => exists lbl,
      placed ge c gd lpos q (concat (map emit_code (compile_link_at ge lbl kb.1.2 kb.2).1))) bs qs ->
  runs_ok fuel ge c gd bs qs -> evals G pre bs ->
  const_slotsW ge c gd lpos ak noslot (before G pre) [] ->
  const_slotsW ge c gd lpos ak noslot (before G (List.rev (map (fun kb => kb.1.1) bs) ++ pre)) [].
Proof.
elim: bs => [|[[kn md] b] bs IH] pre qs //= Hin1 Hin2 Hwf Hpl Hr [[v Hev] Hevs] Hcs.
inversion Hpl as [|? q ? qs' [lbl Hp] Hpl']; subst.
move/Forall_cons_iff: Hwf => [[/= Emd Hwb] Hwf]; subst md.
move: Hr => /andP [Hr Hrs].
have Hw : body_val fuel c gd q = Some (ge_const_val ge kn).
{ by move: Hr; case: body_val => [w|] // /eqb_val_eq ->. }
have Hvw := body_val_vrel _ _ _ _ _ _ _ _ _ _ _ _ Hwb Hev Hcs Hp Hw.
have [m0 Hg] := Hin2 kn b (or_introl erefl).
rw -app_assoc /=.
have Hstep : const_slotsW ge c gd lpos ak noslot (before G (kn :: pre)) [].
{ move=> kn'; have [H1 [H2 H3]] := Hcs kn'; split; last split.
  2: by move=> E; apply: H2; move: E; rw /before; case: (G kn') => [[? ?|?||? ? ?]|] //=; case: ifP.
  2: by move=> nu m' b' /before_sub E; apply: H3; rw /before E.
  move=> m b' E; have Eg := before_sub _ _ _ _ E.
  have Hmono : forall k bc, before G pre k = Some bc -> before G (kn :: pre) k = Some bc.
  { move=> k bc; rw /before; case: (G k) => [[? ?|?||? ? ?]|] //=.
    by case: existsb => //; rw orb_true_r. }
  case: (eqb_spec kn' kn) => [E'|Hne].
  - subst kn'; move: Eg; rw Hg => -[_ <-].
    by exists v; split => //; apply: eval_ok_table_mono Hmono Hev.
  - have [|v' [Hv' Hr']] := H1 m b'; first by move: E; rw /before Eg /=; case: (eqb_spec kn' kn).
    by exists v'; split => //; apply: eval_ok_table_mono Hmono Hv'. }
apply: (IH _ _ _ _ Hwf Hpl' Hrs Hevs Hstep).
- move=> k m b' Ek /in_map_iff [[[k' md2] b2] [/= Ekk Hk]]; subst k'.
  have Hm2 : md2 = Global by move: Hwf => /Forall_forall /(_ _ Hk) [].
  subst md2.
  by have [m' Ek'] := Hin2 _ _ (or_intror Hk); move: Ek'; rw Ek => -[_ ->].
- by move=> k b' Hk; apply: Hin2; right.
Qed.

(** The linking hypothesis of the simulation, for a global environment
    [ge] whose linked bodies are the defined constants of [G], oldest
    first. The premises [link_runs] and [evals] are checked by running
    the bodies, in the machine and in L1. *)
Theorem link_slots fuel (ge : glob_env) (lam : lambda) (ak : nat -> nat) (G : ctable) n :
  wf_lam n lam ->
  Forall link_ok (ge_link ge) ->
  (forall kn b, In (kn, Global, b) (ge_link ge) <-> exists m, G kn = Some (BCdefined m b)) ->
  (forall kn, G kn = Some BCconstant ->
     ge_const_val ge kn = accu_of (atom_id (ge_const_key ge kn)) []) ->
  (forall kn nu m b, G kn <> Some (BCdefined_poly nu m b)) ->
  evals G [] (ge_link ge) ->
  link_runs fuel ge lam ->
  let P := compile_program ge lam in
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot G [].
Proof.
move=> Hwf Hwfl Hlk Hax Hnp Hev Hr P.
have Hpl : placed ge (pg_code P) (pg_globals P) (prog_lpos ge lam) 0 (prog_items ge lam).
{ rw /P /compile_program; case Em: to_memory => [code relocs] /=.
  have := image_placed ge lam ak _ _ _ Hwf Hwfl Em.
  exact: placed_prefix (ex_intro _ (static_code _ _) erefl) (prefix_refl _). }
move: Hpl; rw prog_items_app => /placed_app [_]; rw Z.add_0_l => /link_starts_placed Hpl.
have H0 : const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (before G []) [].
{ move=> kn; split; first by move=> m b; rw /before; case: (G kn) => [[? ?|?||? ? ?]|].
  split; first by move=> /before_sub; exact: Hax.
  by move=> nu m b /before_sub /Hnp. }
have := slots_from _ _ _ _ _ ak G _ [] _ _ _ Hwfl Hpl Hr Hev H0.
move=> /(_ ltac:(by move=> kn m b E _; apply/Hlk; exists m) ltac:(by move=> kn b /Hlk)) H kn.
have [H1 _] := H kn; split; last split; [|by move=> /Hax|by move=> nu m b /Hnp].
move=> m b E; have [|v [Hv Hvw]] := H1 m b.
{ rw /before E app_nil_r; case Ex: existsb => //.
  have /existsb_exists : exists k, In k (List.rev (map (fun kb => kb.1.1) (ge_link ge))) /\ eqb kn k.
  { exists kn; split; last exact: eqb_refl.
    by apply/in_rev; rw rev_involutive; apply/in_map_iff; exists (kn, Global, b); split => //;
      apply/Hlk; exists m. }
  by rw Ex. }
by exists v; split => //; apply: eval_ok_table_mono Hv => k bc; exact: before_sub.
Qed.

(** ** The checked environment *)

Section Checked.
Variables (efuel fuel : nat) (ge0 : glob_env) (tab : ctab) (vals : list (kername * value)).
Variables (n : nat) (lam : lambda).
Hypothesis (Hck : link_check efuel fuel ge0 tab vals n lam).
Let ge := link_env ge0 tab vals.
Let P := compile_program ge lam.

Let Hck_split :
  [/\ wf_lam n lam,
      forallb (fun kb => is_global kb.1.2 && wf_lam 0 kb.2 && wf_branches kb.2) (links tab),
      forallb (fun kv => no_foreign kv.2 && CodeBound.vb (bset ge lam) kv.2) vals,
      evals_fun efuel (ctab_get tab) [] (links tab) & link_runs fuel ge lam].
Proof. by move: Hck => /andP [/andP [/andP [/andP [H1 H2] H3] H4] H5]. Qed.

Lemma link_check_wf : wf_lam n lam.
Proof. by case: Hck_split. Qed.

(** The slots of the constants of [tab] hold the values of their bodies:
    [ConvL3Read.so_const_slots]. *)
Theorem link_check_slots ak :
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ctab_get tab) [].
Proof.
case: Hck_split => H1 H2 _ H4 H5.
apply: (link_slots fuel ge lam ak (ctab_get tab) n H1 _ _ _ _ (evals_fun_ok _ _ _ _ H4) H5).
- apply/Forall_forall => kb Hkb; move/forallb_forall: H2 => /(_ _ Hkb) /andP [/andP [Hg Hw] _].
  by split => //; move: Hg; case: kb.1.2.
- by move=> kn b; exact: links_spec.
- by move=> kn E; rw /ge /= E.
- move=> kn nu m b /links_poly Hin.
  by move/forallb_forall: H2 => /(_ _ Hin) /andP [/andP [Hg _] _].
Qed.

(** The same for the table of a global environment [Σ]. *)
Corollary link_check_ccode `{PT : prim_table} (Σ : global_env) ak : ctab_of Σ = tab ->
  const_slotsW ge (pg_code P) (pg_globals P) (prog_lpos ge lam) ak noslot (ccode Σ) [].
Proof. by move=> E; rw -ctab_of_ccode E; exact: link_check_slots. Qed.

(** The side conditions on the linked bodies of [Static.compiled_lcheck]. *)
Theorem link_check_link_wf : link_wf ge.
Proof.
case: Hck_split => _ H2 _ _ _; apply/Forall_forall => kb Hkb.
move/forallb_forall: H2 => /(_ _ Hkb) /andP [/andP [Hg Hw] Hb].
by split => //; split => //; move: Hg; case: kb.1.2.
Qed.

Let const_val_cases kn : (exists k, ge_const_val ge kn = accu_of (atom_id k) []) \/
  ge_const_val ge kn = Vint 0 \/ In (kn, ge_const_val ge kn) vals.
Proof.
have H : get_val vals kn = Vint 0 \/ In (kn, get_val vals kn) vals.
{ elim: vals => [|[k v] l IH] /=; first by left.
  case: (eqb_spec kn k) => [->|_]; first by right; left.
  by case: IH; [left|right; right]. }
by rw /ge /=; case: (ctab_get tab kn) => [[? ?|?||? ? ?]|]; first [by right | by left; eexists].
Qed.

(** The field 1 of the value of a constant is not OCaml data:
    [Slice.const_gd_ok]. *)
Theorem link_check_gd_ok kn k : field (ge_const_val ge kn) 1 <> Some (Vforeign k).
Proof.
case: (const_val_cases kn) => [[k' ->]|[->|Hin]] //.
case: Hck_split => _ _ /forallb_forall /(_ _ Hin) /andP [H _] _ _ E.
by move: H; rw /no_foreign /= E.
Qed.

(** The code pointers in the values of the constants are starts of
    instructions of the image: the premise of [Static.globals_vb]. *)
Theorem link_check_vb kn : CodeBound.vb (bset ge lam) (ge_const_val ge kn).
Proof.
case: (const_val_cases kn) => [[k' ->]|[->|Hin]] //.
by case: Hck_split => _ _ /forallb_forall /(_ _ Hin) /andP [_ H] _ _.
Qed.

End Checked.
